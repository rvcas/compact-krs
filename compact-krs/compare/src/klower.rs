//! Cross-layer oracle modes for `compact-zkir-krs` (M2.3):
//!
//! Extracts the ZKIR v3.1 JSON lowered by our K specification (`compact-zkir-krs`)
//! and independently executes/verifies it across three engines:
//! - `Mode::KLowerZkirKrs`:    `zkir-krs` K operational semantics (`ZkirMachine`)
//! - `Mode::KLowerOffCircuit`: `midnight-zkir` preprocessing VM (`IrSource::load` + `IrSource::check`)
//! - `Mode::KLowerInCircuit`:  Halo2 `MockProver` (`MidnightCircuit` + `MockProver::run`)

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use midnight_transient_crypto::curve::Fr;
use midnight_zkir::IrSource;

use crate::input::{RawVal, WitnessEvent};
use crate::kfmt::format_cval;
use crate::protocol::Answer;
use crate::runner::{
    ContractInfo, Mode, decimal_to_fr_strict, decode_cval, encode_raw_val_opts, run_compact_build,
    run_compact_check,
};
use crate::zkir_eval::run_zkir;

#[allow(clippy::too_many_arguments)]
pub fn run_klower(
    compact_bin: &Path,
    tmp: &Path,
    full_test_text: &str,
    entry: &str,
    args: &[RawVal],
    witnesses: &[WitnessEvent],
    contract: &str,
    mode: Mode,
) -> Answer {
    let krust_bin = match find_krust_bin() {
        Some(p) => p,
        None => {
            return Answer::refused(
                "could not locate `krust` binary (set KRUST_BIN or put `krust` on PATH)",
            );
        }
    };

    // 1. Static check unmodified contract via `compact check` so parse/type errors align.
    let src_path = tmp.join("contract.compact");
    if let Err(e) = fs::write(&src_path, contract) {
        return Answer::refused(format!("write temp contract failed: {e}"));
    }
    if let Err((is_parse, msg)) = run_compact_check(compact_bin, &src_path) {
        return if is_parse {
            Answer::parse_rejected(msg)
        } else {
            Answer::refused(msg)
        };
    }

    // 2. Run `compact-zkir-krs` to extract the lowered ZKIR v3.1 JSON from `<zkir>`.
    let test_path = tmp.join("input.compact-test");
    if let Err(e) = fs::write(&test_path, full_test_text) {
        return Answer::refused(format!("write temp .compact-test failed: {e}"));
    }
    let kore = match run_krust_compact_zkir(&krust_bin, &test_path) {
        Ok(out) => out,
        Err(msg) => return Answer::refused(msg),
    };
    let zkir_json = match extract_zkir_cell(&kore) {
        Ok(s) => s,
        Err(msg) => return Answer::refused(msg),
    };
    if zkir_json.is_empty() {
        return Answer::refused("compact-zkir-krs refused before emitting ZKIR");
    }

    // 3. Build contract-info.json via `compact build --skip-zk` to get ABI types for
    //    wire encoding inputs/witnesses and decoding outputs.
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

    // Encode inputs WITHOUT host-side Uint range checking so our lowered ZKIR
    // circuit's own entry `constrain_bits`/`less_than` constraints are exercised!
    let mut input_wires = Vec::new();
    for (arg_val, param) in args.iter().zip(&circuit.arguments) {
        if let Err(msg) = encode_raw_val_opts(arg_val, &param.ty, &mut input_wires, false) {
            return Answer::refused(msg);
        }
    }

    let mut priv_wires = Vec::new();
    for ev in witnesses {
        let Some(w) = info.witnesses.iter().find(|w| w.name == ev.name) else {
            return Answer::refused(format!("unknown witness `{}`", ev.name));
        };
        if let Err(msg) = encode_raw_val_opts(&ev.value, &w.result_type, &mut priv_wires, false) {
            return Answer::refused(msg);
        }
    }

    // 4. Execute the K-lowered ZKIR JSON in the requested cross-layer engine!
    let output_wires = match mode {
        Mode::KLowerOffCircuit => {
            let ir = match IrSource::load(zkir_json.as_bytes()) {
                Ok(ir) => ir,
                Err(e) => return Answer::refused(format!("IrSource::load(klower) failed: {e}")),
            };
            match run_zkir(&ir, &input_wires, &priv_wires, Mode::OffCircuit) {
                Ok(ws) => ws,
                Err(msg) => return Answer::refused(msg),
            }
        }
        Mode::KLowerInCircuit => {
            let ir = match IrSource::load(zkir_json.as_bytes()) {
                Ok(ir) => ir,
                Err(e) => return Answer::refused(format!("IrSource::load(klower) failed: {e}")),
            };
            match run_zkir(&ir, &input_wires, &priv_wires, Mode::InCircuit) {
                Ok(ws) => ws,
                Err(msg) => return Answer::refused(msg),
            }
        }
        Mode::KLowerZkirKrs => {
            match run_via_zkir_krs(&krust_bin, tmp, &zkir_json, &input_wires, &priv_wires) {
                Ok(ws) => ws,
                Err(msg) => return Answer::refused(msg),
            }
        }
        Mode::OffCircuit | Mode::InCircuit => unreachable!(),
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

fn run_via_zkir_krs(
    krust_bin: &Path,
    tmp: &Path,
    zkir_json: &str,
    inputs: &[Fr],
    priv_tx: &[Fr],
) -> Result<Vec<Fr>, String> {
    let inputs_hex: Vec<String> = inputs.iter().map(|f| format!("\"{}\"", format_fr_le_hex(*f))).collect();
    let priv_hex: Vec<String> = priv_tx.iter().map(|f| format!("\"{}\"", format_fr_le_hex(*f))).collect();
    let zkir_test_json = format!(
        "{{\"circuit\":{zkir_json},\"preimage\":{{\"inputs\":[{}],\"private_transcript\":[{}],\"public_transcript_inputs\":[],\"public_transcript_outputs\":[],\"binding_input\":\"0x00\"}}}}",
        inputs_hex.join(","),
        priv_hex.join(",")
    );
    let zkir_test_path = tmp.join("lowered.zkir-test");
    fs::write(&zkir_test_path, &zkir_test_json)
        .map_err(|e| format!("write temp .zkir-test failed: {e}"))?;

    let kore = run_krust_zkir(krust_bin, &zkir_test_path)?;

    if !kore.contains("LblexecStatusCtorDone{}()") {
        return Err("zkir-krs refused lowered ZKIR circuit".to_owned());
    }

    extract_zkir_outputs(&kore)
}

fn format_fr_le_hex(f: Fr) -> String {
    let le = f.as_le_bytes();
    // Trim trailing zero bytes, keeping at least 1 byte ("0x00").
    let mut end = le.len();
    while end > 1 && le[end - 1] == 0 {
        end -= 1;
    }
    format!("0x{}", hex::encode(&le[..end]))
}

fn run_krust_compact_zkir(krust_bin: &Path, test_path: &Path) -> Result<String, String> {
    let mut cmd = Command::new(krust_bin);
    cmd.arg("krun").arg("--warnings").arg("none");
    if let Some(dir) = find_compiled_dir("COMPACT_ZKIR_COMPILED", "target/krust/compact-zkir") {
        cmd.arg("--definition").arg(dir);
    } else {
        let def = find_repo_path("compact-zkir-krs/kink/ends.k")
            .ok_or_else(|| "could not locate compact-zkir-krs/kink/ends.k".to_owned())?;
        cmd.arg(def)
            .arg("--main-module")
            .arg("COMPACT-ZKIR-KINK")
            .arg("--syntax-module")
            .arg("COMPACT-SYNTAX");
    }
    cmd.arg("--sort").arg("CompactDocument").arg(test_path);
    let out = cmd
        .output()
        .map_err(|e| format!("failed to run krust on compact-zkir-krs: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("krust compact-zkir-krs failed: {}", stderr.trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn run_krust_zkir(krust_bin: &Path, zkir_test_path: &Path) -> Result<String, String> {
    let mut cmd = Command::new(krust_bin);
    cmd.arg("krun").arg("--warnings").arg("none");
    if let Some(dir) = find_compiled_dir("ZKIR_COMPILED", "target/krust/zkir") {
        cmd.arg("--definition").arg(dir);
    } else {
        let def = find_repo_path("zkir-krs/kink/ends.k")
            .ok_or_else(|| "could not locate zkir-krs/kink/ends.k".to_owned())?;
        cmd.arg(def)
            .arg("--main-module")
            .arg("ZKIR-KINK")
            .arg("--syntax-module")
            .arg("ZKIR-SYNTAX");
    }
    cmd.arg("--sort").arg("ZkirDocument").arg(zkir_test_path);
    let out = cmd
        .output()
        .map_err(|e| format!("failed to run krust on zkir-krs: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("krust zkir-krs failed: {}", stderr.trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn extract_zkir_cell(kore: &str) -> Result<String, String> {
    let marker = "Lbl'-LT-'zkir'-GT-'{}(\\dv{SortString{}}(\"";
    let start = kore
        .find(marker)
        .or_else(|| {
            // Handle pretty-printed multiline KORE where newline/indent separates `(` and `\dv`.
            let cell_idx = kore.find("Lbl'-LT-'zkir'-GT-'{}(")?;
            let sub = &kore[cell_idx..];
            let dv_rel = sub.find("\\dv{SortString{}}(\"")?;
            Some(cell_idx + dv_rel)
        })
        .ok_or_else(|| "missing <zkir> cell in compact-zkir-krs output".to_owned())?;
    let payload_start = if kore[start..].starts_with(marker) {
        start + marker.len()
    } else {
        start + "\\dv{SortString{}}(\"".len()
    };
    unescape_kore_string(&kore[payload_start..])
}

fn unescape_kore_string(s: &str) -> Result<String, String> {
    let mut out = String::new();
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '"' => return Ok(out),
            '\\' => match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('x') => {
                    let h1 = chars.next().ok_or_else(|| "truncated \\x escape".to_owned())?;
                    let h2 = chars.next().ok_or_else(|| "truncated \\x escape".to_owned())?;
                    let hex_pair = format!("{h1}{h2}");
                    let byte = u8::from_str_radix(&hex_pair, 16)
                        .map_err(|e| format!("invalid \\x escape: {e}"))?;
                    out.push(byte as char);
                }
                Some(other) => out.push(other),
                None => return Err("unterminated KORE string escape".to_owned()),
            },
            other => out.push(other),
        }
    }
    Err("unterminated KORE string literal".to_owned())
}

fn extract_zkir_outputs(kore: &str) -> Result<Vec<Fr>, String> {
    let cell_start = kore
        .find("Lbl'-LT-'outputs'-GT-'{}(")
        .ok_or_else(|| "missing <outputs> cell in zkir-krs output".to_owned())?;
    let rest = &kore[cell_start..];
    // Find the matching end of `<outputs>` cell by scanning up to the next sibling cell `<pis>` or `<status>`.
    let cell_end = rest
        .find("Lbl'-LT-'pis'-GT-'")
        .or_else(|| rest.find("Lbl'-LT-'status'-GT-'"))
        .unwrap_or(rest.len());
    let slice = &rest[..cell_end];

    let mut out = Vec::new();
    let mut pos = 0usize;
    let needle = "LblzkirValCtorVNative{}(";
    let dv_prefix = "\\dv{SortInt{}}(\"";
    while let Some(rel) = slice[pos..].find(needle) {
        let after_ctor = pos + rel + needle.len();
        let Some(dv_rel) = slice[after_ctor..].find(dv_prefix) else {
            return Err("missing SortInt domain value in <outputs>".to_owned());
        };
        let start = after_ctor + dv_rel + dv_prefix.len();
        let end_rel = slice[start..]
            .find('"')
            .ok_or_else(|| "unterminated Int domain value in <outputs>".to_owned())?;
        let dec = &slice[start..start + end_rel];
        out.push(decimal_to_fr_strict(dec)?);
        pos = start + end_rel + 1;
    }
    Ok(out)
}

fn find_repo_root() -> Option<PathBuf> {
    if let Ok(exe) = env::current_exe()
        && let Some(target_dir) = exe.parent().and_then(|p| p.parent())
        && let Some(root) = target_dir.parent()
        && root.join("Cargo.toml").is_file()
    {
        return Some(root.to_path_buf());
    }
    let mut cur = env::current_dir().ok()?;
    loop {
        if cur.join("compact-zkir-krs").is_dir() && cur.join("zkir-krs").is_dir() {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

fn find_repo_path(rel: &str) -> Option<PathBuf> {
    let p = PathBuf::from(rel);
    if p.exists() {
        return Some(p);
    }
    find_repo_root().map(|r| r.join(rel)).filter(|p| p.exists())
}

fn find_compiled_dir(env_key: &str, rel: &str) -> Option<PathBuf> {
    if let Ok(p) = env::var(env_key) {
        let pb = PathBuf::from(p);
        if pb.is_dir() {
            return Some(pb);
        }
    }
    find_repo_path(rel).filter(|p| p.is_dir())
}

fn find_krust_bin() -> Option<PathBuf> {
    if let Ok(p) = env::var("KRUST_BIN") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    if let Some(root) = find_repo_root()
        && let Some(parent) = root.parent()
    {
        for sub in ["k-rust/target/release/krust", "k-rust/target/debug/krust"] {
            let p = parent.join(sub);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let p = dir.join("krust");
            if p.is_file() {
                return Some(p);
            }
        }
    }
    None
}
