//! Invokes the Rust `compact` CLI (`compact check` + `compact build --skip-zk`)
//! and runs compiled ZKIR circuits via `zkir_eval`.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use midnight_transient_crypto::curve::Fr;
use midnight_zkir::IrSource;
use serde::Deserialize;

use crate::input::{ParsedInput, RawVal, parse_input};
use crate::kfmt::format_cval;
use crate::protocol::Answer;
use crate::zkir_eval::run_zkir;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    OffCircuit,
    InCircuit,
    KLowerZkirKrs,
    KLowerOffCircuit,
    KLowerInCircuit,
}

#[derive(Debug, Clone)]
pub enum CVal {
    Field(Fr),
    Uint(String),
    Bool(bool),
    Bytes(Vec<u8>),
    Tuple(Vec<CVal>),
    Enum(usize),
    Struct(Vec<(String, CVal)>),
}

const FIELD_BYTES: usize = 31;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Result<Self, String> {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("compact_krs_cmp_{}_{}", std::process::id(), seq));
        fs::create_dir_all(&dir).map_err(|e| format!("failed to create temp dir: {e}"))?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn run(text: &str, mode: Mode) -> Answer {
    let parsed = match parse_input(text) {
        Ok(p) => p,
        Err(msg) => return Answer::parse_rejected(msg),
    };

    let compact_bin = match find_compact_bin() {
        Some(p) => p,
        None => {
            return Answer::refused(
                "could not locate `compact` binary (set COMPACT_BIN or put `compact` on PATH)",
            );
        }
    };

    let tmp = match TempDir::new() {
        Ok(t) => t,
        Err(msg) => return Answer::refused(msg),
    };

    match parsed {
        ParsedInput::ContractOnly(src) => {
            let src_path = tmp.path().join("contract.compact");
            if let Err(e) = fs::write(&src_path, &src) {
                return Answer::refused(format!("write temp contract failed: {e}"));
            }
            match run_compact_check(&compact_bin, &src_path) {
                Ok(()) => Answer::final_accepts(),
                Err((true, msg)) => Answer::parse_rejected(msg),
                Err((false, msg)) => Answer::refused(msg),
            }
        }
        ParsedInput::ExecTest {
            entry,
            args,
            witnesses,
            contract,
        } => match mode {
            Mode::OffCircuit | Mode::InCircuit => {
                run_exec(&compact_bin, tmp.path(), &entry, &args, &witnesses, &contract, mode)
            }
            Mode::KLowerZkirKrs | Mode::KLowerOffCircuit | Mode::KLowerInCircuit => {
                crate::klower::run_klower(
                    &compact_bin,
                    tmp.path(),
                    text,
                    &entry,
                    &args,
                    &witnesses,
                    &contract,
                    mode,
                )
            }
        },
    }
}

fn run_exec(
    compact_bin: &Path,
    tmp: &Path,
    entry: &str,
    args: &[RawVal],
    witnesses: &[crate::input::WitnessEvent],
    contract: &str,
    mode: Mode,
) -> Answer {
    let src_path = tmp.join("contract.compact");
    if let Err(e) = fs::write(&src_path, contract) {
        return Answer::refused(format!("write temp contract failed: {e}"));
    }

    // 1. Always check the unmodified contract first.
    if let Err((is_parse, msg)) = run_compact_check(compact_bin, &src_path) {
        return if is_parse {
            Answer::parse_rejected(msg)
        } else {
            Answer::refused(msg)
        };
    }

    // 2. Build unmodified contract to inspect contract-info.json and check if ZKIR exists directly.
    let out_dir = tmp.join("out");
    if let Err(msg) = run_compact_build(compact_bin, &src_path, &out_dir) {
        return Answer::refused(msg);
    }

    let info_path = out_dir.join("compiler").join("contract-info.json");
    let info_str = match fs::read_to_string(&info_path) {
        Ok(s) => s,
        Err(e) => return Answer::refused(format!("failed to read contract-info.json: {e}")),
    };
    let info: ContractInfo = match serde_json::from_str(&info_str) {
        Ok(i) => i,
        Err(e) => return Answer::refused(format!("failed to parse contract-info.json: {e}")),
    };

    let Some(circuit) = info.circuits.iter().find(|c| c.name == entry) else {
        return Answer::refused(format!("unknown exported circuit `{entry}`"));
    };

    if args.len() != circuit.arguments.len() {
        return Answer::refused(format!(
            "circuit `{entry}` expects {} arguments, got {}",
            circuit.arguments.len(),
            args.len()
        ));
    }

    let mut input_wires = Vec::new();
    for (arg_val, param) in args.iter().zip(&circuit.arguments) {
        if let Err(msg) = encode_raw_val(arg_val, &param.ty, &mut input_wires) {
            return Answer::refused(msg);
        }
    }

    let mut priv_wires = Vec::new();
    for ev in witnesses {
        let Some(w) = info.witnesses.iter().find(|w| w.name == ev.name) else {
            return Answer::refused(format!("unknown witness `{}`", ev.name));
        };
        if let Err(msg) = encode_raw_val(&ev.value, &w.result_type, &mut priv_wires) {
            return Answer::refused(msg);
        }
    }

    // 3. Locate `<entry>.zkir` or synthesize a ledger-anchored wrapper for pure/witness-only circuits.
    let direct_zkir = out_dir.join("zkir").join(format!("{entry}.zkir"));
    let zkir_path = if direct_zkir.exists() {
        direct_zkir
    } else {
        let wrapped_src = synthesize_wrapper(contract, circuit);
        let wrapped_path = tmp.join("wrapped.compact");
        if let Err(e) = fs::write(&wrapped_path, &wrapped_src) {
            return Answer::refused(format!("write wrapped contract failed: {e}"));
        }
        let wrapped_out = tmp.join("out_wrapped");
        if let Err(msg) = run_compact_build(compact_bin, &wrapped_path, &wrapped_out) {
            return Answer::refused(format!("wrapped build failed: {msg}"));
        }
        wrapped_out.join("zkir").join("__krs_run.zkir")
    };

    let zkir_bytes = match fs::read(&zkir_path) {
        Ok(b) => b,
        Err(e) => return Answer::refused(format!("failed to read {}: {e}", zkir_path.display())),
    };
    let ir = match IrSource::load(zkir_bytes.as_slice()) {
        Ok(ir) => ir,
        Err(e) => return Answer::refused(format!("failed to load ZKIR: {e}")),
    };

    let output_wires = match run_zkir(&ir, &input_wires, &priv_wires, mode) {
        Ok(ws) => ws,
        Err(msg) => return Answer::refused(msg),
    };

    let mut cursor = 0usize;
    let result_val = match decode_cval(&output_wires, &mut cursor, &circuit.result_type) {
        Ok(v) => v,
        Err(msg) => return Answer::refused(msg),
    };
    if cursor != output_wires.len() {
        return Answer::refused(format!(
            "output wire count mismatch: decoded {cursor}, got {}",
            output_wires.len()
        ));
    }

    let mut cells = BTreeMap::new();
    cells.insert("result".to_owned(), format_cval(&result_val));
    Answer::final_cells(cells)
}

fn synthesize_wrapper(contract: &str, circuit: &CircuitInfo) -> String {
    let params_decl: Vec<String> = circuit
        .arguments
        .iter()
        .enumerate()
        .map(|(i, a)| format!("__p{i}: {}", render_compact_type(&a.ty)))
        .collect();
    let params_call: Vec<String> = (0..circuit.arguments.len())
        .map(|i| format!("__p{i}"))
        .collect();
    let ret_ty = render_compact_type(&circuit.result_type);
    if ret_ty == "[]" {
        format!(
            "{contract}\n\nledger __krs_anchor: Counter;\nexport circuit __krs_run({}): [] {{\n  __krs_anchor.increment(0);\n  {}({});\n}}\n",
            params_decl.join(", "),
            circuit.name,
            params_call.join(", ")
        )
    } else {
        format!(
            "{contract}\n\nledger __krs_anchor: Counter;\nexport circuit __krs_run({}): {} {{\n  __krs_anchor.increment(0);\n  return {}({});\n}}\n",
            params_decl.join(", "),
            ret_ty,
            circuit.name,
            params_call.join(", ")
        )
    }
}

fn render_compact_type(ty: &InfoType) -> String {
    match ty.type_name.as_str() {
        "Field" => "Field".to_owned(),
        "Boolean" => "Boolean".to_owned(),
        "Uint" => {
            let maxval = ty.maxval.as_deref().unwrap_or("0");
            let bits = decimal_bit_width(maxval);
            format!("Uint<{bits}>")
        }
        "Bytes" => format!("Bytes<{}>", ty.length.unwrap_or(0)),
        "Tuple" => {
            let elems: Vec<String> = ty
                .types
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .map(render_compact_type)
                .collect();
            format!("[{}]", elems.join(", "))
        }
        "Vector" => {
            let len = ty.length.unwrap_or(0);
            let inner = ty
                .elem_type
                .as_deref()
                .map(render_compact_type)
                .unwrap_or_else(|| "Field".to_owned());
            format!("Vector<{len}, {inner}>")
        }
        "Enum" => ty.name.clone().unwrap_or_else(|| "Field".to_owned()),
        "Struct" => {
            let name = ty.name.as_deref().unwrap_or("Field");
            let elems = parse_struct_elements(ty).unwrap_or_default();
            if name == "Maybe"
                && let Some((_, val_ty)) = elems.iter().find(|(n, _)| n == "value")
            {
                return format!("Maybe<{}>", render_compact_type(val_ty));
            }
            if name == "Either"
                && let Some((_, l_ty)) = elems.iter().find(|(n, _)| n == "left")
                && let Some((_, r_ty)) = elems.iter().find(|(n, _)| n == "right")
            {
                return format!(
                    "Either<{}, {}>",
                    render_compact_type(l_ty),
                    render_compact_type(r_ty)
                );
            }
            name.to_owned()
        }
        other => other.to_owned(),
    }
}

fn decimal_bit_width(s: &str) -> u32 {
    let mut bytes = [0u8; 32];
    for ch in s.chars() {
        let Some(d) = ch.to_digit(10) else {
            return 0;
        };
        let mut carry = d;
        for b in bytes.iter_mut() {
            let v = (*b as u32) * 10 + carry;
            *b = (v & 0xff) as u8;
            carry = v >> 8;
        }
    }
    for i in (0..32).rev() {
        if bytes[i] != 0 {
            return (i as u32) * 8 + (8 - bytes[i].leading_zeros());
        }
    }
    0
}

pub(crate) fn run_compact_check(compact_bin: &Path, src: &Path) -> Result<(), (bool, String)> {
    let out = Command::new(compact_bin)
        .arg("check")
        .arg(src)
        .output()
        .map_err(|e| (false, format!("failed to invoke compact check: {e}")))?;
    if out.status.success() {
        return Ok(());
    }
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let combined = format!("{stderr}\n{stdout}");
    let is_parse = is_parse_error(&combined);
    Err((is_parse, combined.trim().to_owned()))
}

pub(crate) fn run_compact_build(compact_bin: &Path, src: &Path, out_dir: &Path) -> Result<(), String> {
    let out = Command::new(compact_bin)
        .arg("build")
        .arg("--skip-zk")
        .arg(src)
        .arg(out_dir)
        .output()
        .map_err(|e| format!("failed to invoke compact build: {e}"))?;
    if out.status.success() {
        return Ok(());
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    Err(format!("compact build failed: {}", stderr.trim()))
}

fn is_parse_error(msg: &str) -> bool {
    let markers = [
        "unexpected character",
        "unterminated",
        "nested block comment",
        "attempt to nest block comment",
        "unexpected token ",
        "× expected `",
        "expected type,",
        "expected expression,",
        "expected pattern,",
        "expected declaration ",
        "expected module name ",
        "`const` declaration is only allowed inside a block",
        "spread in struct literal must be the first element",
        "leading zero",
        "invalid binary literal",
        "invalid octal literal",
        "invalid hex literal",
    ];
    markers.iter().any(|m| msg.contains(m))
}

fn find_compact_bin() -> Option<PathBuf> {
    if let Ok(p) = env::var("COMPACT_BIN") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    // Check sibling `compact` repository builds relative to cwd or executable, picking the newest.
    let mut candidates = Vec::new();
    let rels = [
        "../compact/target/debug/compact",
        "../compact/target/release/compact",
        "../../compact/target/debug/compact",
        "../../compact/target/release/compact",
        "../../../compact/target/debug/compact",
        "../../../compact/target/release/compact",
    ];
    for r in rels {
        let p = PathBuf::from(r);
        if p.is_file() {
            candidates.push(p);
        }
    }
    if let Ok(exe) = env::current_exe()
        && let Some(target_dir) = exe.parent().and_then(|p| p.parent())
        && let Some(repo_root) = target_dir.parent()
        && let Some(parent) = repo_root.parent()
    {
        for sub in [
            "compact/target/debug/compact",
            "compact/target/release/compact",
        ] {
            let p = parent.join(sub);
            if p.is_file() {
                candidates.push(p);
            }
        }
    }
    if let Some(best) = candidates.into_iter().max_by_key(|p| {
        fs::metadata(p)
            .and_then(|m| m.modified())
            .ok()
    }) {
        return Some(best);
    }
    // Fallback to `compact` on PATH.
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let p = dir.join("compact");
            if p.is_file() {
                return Some(p);
            }
        }
    }
    None
}

// ============================================================================
// contract-info.json schema & Compact value <-> ZKIR Fr wire encoding/decoding
// ============================================================================

#[derive(Debug, Deserialize)]
pub(crate) struct ContractInfo {
    pub(crate) circuits: Vec<CircuitInfo>,
    pub(crate) witnesses: Vec<WitnessInfo>,
}

#[derive(Debug, Deserialize)]
pub(crate) struct CircuitInfo {
    pub(crate) name: String,
    pub(crate) arguments: Vec<ArgInfo>,
    #[serde(rename = "result-type")]
    pub(crate) result_type: InfoType,
}

#[derive(Debug, Deserialize)]
pub(crate) struct WitnessInfo {
    pub(crate) name: String,
    #[serde(rename = "result type")]
    pub(crate) result_type: InfoType,
}

#[derive(Debug, Deserialize)]
pub(crate) struct ArgInfo {
    #[serde(rename = "type")]
    pub(crate) ty: InfoType,
}

#[derive(Debug, Deserialize)]
pub(crate) struct InfoType {
    #[serde(rename = "type-name")]
    type_name: String,
    name: Option<String>,
    maxval: Option<String>,
    length: Option<usize>,
    types: Option<Vec<InfoType>>,
    #[serde(rename = "type")]
    elem_type: Option<Box<InfoType>>,
    elements: Option<serde_json::Value>,
}

#[derive(Debug, Deserialize)]
struct StructElemInfo {
    name: String,
    #[serde(rename = "type")]
    ty: InfoType,
}

fn parse_enum_elements(ty: &InfoType) -> Result<Vec<String>, String> {
    let Some(val) = &ty.elements else {
        return Err("missing Enum elements in contract-info.json".to_owned());
    };
    serde_json::from_value(val.clone()).map_err(|e| format!("invalid Enum elements: {e}"))
}

fn parse_struct_elements(ty: &InfoType) -> Result<Vec<(String, InfoType)>, String> {
    let Some(val) = &ty.elements else {
        return Err("missing Struct elements in contract-info.json".to_owned());
    };
    let elems: Vec<StructElemInfo> =
        serde_json::from_value(val.clone()).map_err(|e| format!("invalid Struct elements: {e}"))?;
    Ok(elems.into_iter().map(|e| (e.name, e.ty)).collect())
}

pub(crate) fn encode_raw_val_opts(
    val: &RawVal,
    ty: &InfoType,
    out: &mut Vec<Fr>,
    check_uint_bounds: bool,
) -> Result<(), String> {
    match ty.type_name.as_str() {
        "Field" => match val {
            RawVal::Nat(s) => {
                out.push(decimal_to_fr_strict(s)?);
                Ok(())
            }
            RawVal::NegNat(s) => {
                let f = decimal_to_fr_strict(s)?;
                out.push(-f);
                Ok(())
            }
            _ => Err(format!("expected Field integer, got {val:?}")),
        },
        "Boolean" => match val {
            RawVal::Bool(b) => {
                out.push(Fr::from(u64::from(*b)));
                Ok(())
            }
            _ => Err(format!("expected Boolean, got {val:?}")),
        },
        "Uint" => match val {
            RawVal::Nat(s) => {
                if check_uint_bounds {
                    let maxval = ty.maxval.as_deref().unwrap_or("0");
                    if cmp_decimal(s, maxval).is_gt() {
                        return Err(format!("Uint value {s} exceeds max {maxval}"));
                    }
                }
                out.push(decimal_to_fr_strict(s)?);
                Ok(())
            }
            _ => Err(format!("expected non-negative Uint integer, got {val:?}")),
        },
        "Bytes" => {
            let expected_len = ty.length.unwrap_or(0);
            let bs = match val {
                RawVal::Bytes(b) => b,
                _ => return Err(format!("expected Bytes<{expected_len}>, got {val:?}")),
            };
            if bs.len() != expected_len {
                return Err(format!(
                    "expected Bytes<{expected_len}>, got {} bytes",
                    bs.len()
                ));
            }
            for chunk in bs.chunks(FIELD_BYTES).rev() {
                let mut le = [0u8; 32];
                le[..chunk.len()].copy_from_slice(chunk);
                let f = Fr::from_le_bytes(&le).ok_or_else(|| "byte chunk overflow".to_owned())?;
                out.push(f);
            }
            Ok(())
        }
        "Tuple" => {
            let expected = ty.types.as_deref().unwrap_or(&[]);
            let elems = match val {
                RawVal::Tuple(e) => e,
                _ => return Err(format!("expected tuple, got {val:?}")),
            };
            if elems.len() != expected.len() {
                return Err(format!(
                    "tuple arity mismatch: expected {}, got {}",
                    expected.len(),
                    elems.len()
                ));
            }
            for (e, t) in elems.iter().zip(expected) {
                encode_raw_val_opts(e, t, out, check_uint_bounds)?;
            }
            Ok(())
        }
        "Vector" => {
            let len = ty.length.unwrap_or(0);
            let elem_ty = ty
                .elem_type
                .as_deref()
                .ok_or_else(|| "missing Vector element type".to_owned())?;
            let elems = match val {
                RawVal::Tuple(e) => e,
                _ => return Err(format!("expected vector, got {val:?}")),
            };
            if elems.len() != len {
                return Err(format!(
                    "vector length mismatch: expected {len}, got {}",
                    elems.len()
                ));
            }
            for e in elems {
                encode_raw_val_opts(e, elem_ty, out, check_uint_bounds)?;
            }
            Ok(())
        }
        "Enum" => {
            let variants = parse_enum_elements(ty)?;
            let expected_name = ty.name.as_deref().unwrap_or("");
            let (ename, variant) = match val {
                RawVal::Enum { enum_name, variant } => (enum_name, variant),
                _ => return Err(format!("expected Enum `{expected_name}`, got {val:?}")),
            };
            if !expected_name.is_empty() && ename != expected_name {
                return Err(format!("enum type mismatch: expected `{expected_name}`, got `{ename}`"));
            }
            let Some(idx) = variants.iter().position(|v| v == variant) else {
                return Err(format!("unknown variant `{variant}` for enum `{expected_name}`"));
            };
            out.push(Fr::from(idx as u64));
            Ok(())
        }
        "Struct" => {
            let expected_fields = parse_struct_elements(ty)?;
            let expected_name = ty.name.as_deref().unwrap_or("");
            let (sname, provided) = match val {
                RawVal::Struct { name, fields } => (name, fields),
                _ => return Err(format!("expected Struct `{expected_name}`, got {val:?}")),
            };
            if !expected_name.is_empty() && sname != expected_name {
                return Err(format!(
                    "struct type mismatch: expected `{expected_name}`, got `{sname}`"
                ));
            }
            if provided.len() != expected_fields.len() {
                return Err(format!(
                    "struct `{expected_name}` field count mismatch: expected {}, got {}",
                    expected_fields.len(),
                    provided.len()
                ));
            }
            for (fname, fty) in &expected_fields {
                let Some((_, fval)) = provided.iter().find(|(n, _)| n == fname) else {
                    return Err(format!("missing field `{fname}` in struct `{expected_name}`"));
                };
                encode_raw_val_opts(fval, fty, out, check_uint_bounds)?;
            }
            Ok(())
        }
        other => Err(format!("unsupported type `{other}` in oracle")),
    }
}

fn encode_raw_val(val: &RawVal, ty: &InfoType, out: &mut Vec<Fr>) -> Result<(), String> {
    encode_raw_val_opts(val, ty, out, true)
}

pub(crate) fn decode_cval(wires: &[Fr], cursor: &mut usize, ty: &InfoType) -> Result<CVal, String> {
    match ty.type_name.as_str() {
        "Field" => {
            let f = *wires
                .get(*cursor)
                .ok_or_else(|| "not enough output wires for Field".to_owned())?;
            *cursor += 1;
            Ok(CVal::Field(f))
        }
        "Boolean" => {
            let f = *wires
                .get(*cursor)
                .ok_or_else(|| "not enough output wires for Boolean".to_owned())?;
            *cursor += 1;
            if f == Fr::from(0u64) {
                Ok(CVal::Bool(false))
            } else if f == Fr::from(1u64) {
                Ok(CVal::Bool(true))
            } else {
                Err("non-boolean wire value".to_owned())
            }
        }
        "Uint" => {
            let f = *wires
                .get(*cursor)
                .ok_or_else(|| "not enough output wires for Uint".to_owned())?;
            *cursor += 1;
            Ok(CVal::Uint(crate::kfmt::fr_to_decimal(f)))
        }
        "Bytes" => {
            let len = ty.length.unwrap_or(0);
            if len == 0 {
                return Ok(CVal::Bytes(Vec::new()));
            }
            let num_wires = len.div_ceil(FIELD_BYTES);
            if *cursor + num_wires > wires.len() {
                return Err("not enough output wires for Bytes".to_owned());
            }
            let slice = &wires[*cursor..*cursor + num_wires];
            *cursor += num_wires;
            let full = len / FIELD_BYTES;
            let rem = len % FIELD_BYTES;
            let mut chunk_sizes = vec![FIELD_BYTES; full];
            if rem > 0 {
                chunk_sizes.push(rem);
            }
            let mut bytes = Vec::with_capacity(len);
            for (wire, k) in slice.iter().rev().zip(chunk_sizes) {
                let le = wire.as_le_bytes();
                bytes.extend_from_slice(&le[..k]);
            }
            Ok(CVal::Bytes(bytes))
        }
        "Tuple" => {
            let elem_tys = ty.types.as_deref().unwrap_or(&[]);
            let mut elems = Vec::with_capacity(elem_tys.len());
            for t in elem_tys {
                elems.push(decode_cval(wires, cursor, t)?);
            }
            Ok(CVal::Tuple(elems))
        }
        "Vector" => {
            let len = ty.length.unwrap_or(0);
            let elem_ty = ty
                .elem_type
                .as_deref()
                .ok_or_else(|| "missing Vector element type".to_owned())?;
            let mut elems = Vec::with_capacity(len);
            for _ in 0..len {
                elems.push(decode_cval(wires, cursor, elem_ty)?);
            }
            Ok(CVal::Tuple(elems))
        }
        "Enum" => {
            let variants = parse_enum_elements(ty)?;
            let f = *wires
                .get(*cursor)
                .ok_or_else(|| "not enough output wires for Enum".to_owned())?;
            *cursor += 1;
            let dec = crate::kfmt::fr_to_decimal(f);
            let idx: usize = dec
                .parse()
                .map_err(|_| format!("invalid enum discriminant `{dec}`"))?;
            if idx >= variants.len() {
                return Err(format!("enum discriminant {idx} out of bounds"));
            }
            Ok(CVal::Enum(idx))
        }
        "Struct" => {
            let expected_fields = parse_struct_elements(ty)?;
            let mut fields = Vec::with_capacity(expected_fields.len());
            for (fname, fty) in expected_fields {
                fields.push((fname, decode_cval(wires, cursor, &fty)?));
            }
            Ok(CVal::Struct(fields))
        }
        other => Err(format!("unsupported return type `{other}`")),
    }
}

fn cmp_decimal(a: &str, b: &str) -> std::cmp::Ordering {
    let a = a.trim_start_matches('0');
    let b = b.trim_start_matches('0');
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

pub(crate) fn decimal_to_fr_strict(s: &str) -> Result<Fr, String> {
    // Convert decimal string to 32-byte little-endian and check < BLS12-381 Fr modulus.
    let mut bytes = [0u8; 32];
    for ch in s.chars() {
        let Some(d) = ch.to_digit(10) else {
            return Err(format!("invalid decimal `{s}`"));
        };
        let mut carry = d;
        for b in bytes.iter_mut() {
            let v = (*b as u32) * 10 + carry;
            *b = (v & 0xff) as u8;
            carry = v >> 8;
        }
        if carry > 0 {
            return Err(format!("integer `{s}` exceeds 256 bits / Field modulus"));
        }
    }
    Fr::from_le_bytes(&bytes).ok_or_else(|| format!("integer `{s}` exceeds BLS12-381 Fr modulus"))
}
