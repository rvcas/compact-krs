//! Off-circuit and in-circuit Halo2 (`MockProver`) execution of compiled ZKIR v3.1 circuits.
//!
//! Computes the circuit outputs and `Impact` transcript off-circuit, constructs the
//! canonical `communications_commitment`, and verifies the circuit using `midnight-zkir`:
//! - `Mode::OffCircuit`: `IrSource::check(&preimage)`
//! - `Mode::InCircuit`: Halo2 `MockProver::run(&MidnightCircuit::new(...))`

use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use midnight_proofs::circuit::Value;
use midnight_proofs::dev::MockProver;
use midnight_transient_crypto::curve::{FR_BYTES_STORED, Fr, outer};
use midnight_transient_crypto::hash::transient_commit;
use midnight_transient_crypto::proofs::{KeyLocation, ProofPreimage, Zkir};
use midnight_zk_stdlib::{MidnightCircuit, Relation};
use midnight_zkir::ir::Operand;
use midnight_zkir::ir_instructions::add::add_offcircuit;
use midnight_zkir::ir_instructions::encode::{decode_offcircuit, encode_offcircuit};
use midnight_zkir::ir_instructions::eq::test_eq_offcircuit;
use midnight_zkir::ir_instructions::mul::mul_offcircuit;
use midnight_zkir::ir_instructions::neg::neg_offcircuit;
use midnight_zkir::ir_instructions::select::select_offcircuit;
use midnight_zkir::ir_types::{IrType, IrValue};
use midnight_zkir::{Identifier, Instruction, IrSource, Preprocessed};

use crate::runner::Mode;

/// Execute `ir` on `(inputs, private_transcript)` and verify it in `mode`.
/// Returns the verified encoded `Output` field elements.
pub fn run_zkir(
    ir: &IrSource,
    inputs: &[Fr],
    private_transcript: &[Fr],
    mode: Mode,
) -> Result<Vec<Fr>, String> {
    let eval = eval_offcircuit(ir, inputs, private_transcript)?;

    let comm_rand = Fr::from(42u64);
    let comm_comm = if ir.do_communications_commitment {
        let mut comm_inputs = Vec::with_capacity(inputs.len() + eval.outputs.len());
        comm_inputs.extend_from_slice(inputs);
        comm_inputs.extend_from_slice(&eval.outputs);
        let c = transient_commit(&comm_inputs, comm_rand);
        Some((c, comm_rand))
    } else {
        None
    };

    let preimage = ProofPreimage {
        inputs: inputs.to_vec(),
        private_transcript: private_transcript.to_vec(),
        public_transcript_inputs: eval.public_transcript_inputs,
        public_transcript_outputs: Vec::new(),
        binding_input: Fr::from(0u64),
        communications_commitment: comm_comm,
        key_location: KeyLocation(std::borrow::Cow::Borrowed("compact-krs")),
    };

    // Always check off-circuit first via midnight-zkir's authoritative `IrSource::check`.
    let pi_skips = match catch_unwind(AssertUnwindSafe(|| ir.check(&preimage))) {
        Ok(Ok(skips)) => skips,
        Ok(Err(err)) => return Err(format!("midnight-zkir off-circuit check failed: {err}")),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("unknown panic");
            return Err(format!("midnight-zkir off-circuit panic: {msg}"));
        }
    };

    if matches!(mode, Mode::InCircuit) {
        let pis_fr = reconstruct_pis(ir, &preimage, &pi_skips);
        let pis_scalar: Vec<outer::Scalar> = pis_fr.iter().map(|f| f.0).collect();

        // Build minimal Preprocessed (inputs + PrivateInput/PublicInput slots only) so
        // Halo2 Relation::circuit computes and constrains every intermediate wire itself.
        let preproc = Preprocessed {
            memory: eval.minimal_memory,
            pis: pis_scalar.clone(),
            pi_skips,
            binding_input: preimage.binding_input.0,
            comm_comm: preimage.communications_commitment.map(|(c, r)| (c.0, r.0)),
        };

        let synth = catch_unwind(AssertUnwindSafe(|| {
            let k = (ir.k() as u32).max(10);
            let pi_formatted = IrSource::format_instance(&pis_scalar)
                .map_err(|e| format!("format_instance failed: {e:?}"))?;
            let com_inst = IrSource::format_committed_instances(&preproc);
            let circuit = MidnightCircuit::new(
                ir,
                Value::known(pis_scalar),
                Value::known(preproc),
                Some(k),
            );
            let prover = MockProver::run(&circuit, vec![com_inst, pi_formatted])
                .map_err(|e| format!("MockProver synthesis error: {e:?}"))?;
            if let Some(err) = circuit.take_error() {
                return Err(format!("circuit error: {err:?}"));
            }
            prover
                .verify()
                .map_err(|errs| format!("MockProver verification failed: {} errors", errs.len()))?;
            Ok::<(), String>(())
        }));

        match synth {
            Ok(Ok(())) => {}
            Ok(Err(msg)) => return Err(msg),
            Err(payload) => {
                let msg = payload
                    .downcast_ref::<&str>()
                    .copied()
                    .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                    .unwrap_or("unknown panic");
                return Err(format!("in-circuit panic: {msg}"));
            }
        }
    }

    Ok(eval.outputs)
}

struct EvalOutput {
    outputs: Vec<Fr>,
    public_transcript_inputs: Vec<Fr>,
    minimal_memory: HashMap<Identifier, IrValue>,
}

fn eval_offcircuit(
    ir: &IrSource,
    inputs: &[Fr],
    private_transcript: &[Fr],
) -> Result<EvalOutput, String> {
    let mut mem: HashMap<Identifier, IrValue> = HashMap::new();
    let mut minimal_mem: HashMap<Identifier, IrValue> = HashMap::new();

    let inputs_json = serde_json::to_value(&ir.inputs).map_err(|e| e.to_string())?;
    let inputs_arr = inputs_json
        .as_array()
        .ok_or_else(|| "ir.inputs is not an array".to_owned())?;
    let mut idx = 0usize;
    for entry in inputs_arr {
        let name = Identifier(
            entry
                .get("name")
                .and_then(|v| v.as_str())
                .ok_or_else(|| "missing input name".to_owned())?
                .to_owned(),
        );
        let val_t: IrType = serde_json::from_value(
            entry
                .get("type")
                .ok_or_else(|| "missing input type".to_owned())?
                .clone(),
        )
        .map_err(|e| e.to_string())?;
        let w = val_t.encoded_len();
        if idx + w > inputs.len() {
            return Err("not enough ZKIR inputs".to_owned());
        }
        let val = decode_offcircuit(&inputs[idx..idx + w], &val_t)
            .map_err(|e| format!("failed to decode input: {e}"))?;
        mem.insert(name.clone(), val.clone());
        minimal_mem.insert(name, val);
        idx += w;
    }
    if idx != inputs.len() {
        return Err(format!(
            "input length mismatch: expected {idx}, got {}",
            inputs.len()
        ));
    }

    let mut priv_idx = 0usize;
    let mut public_transcript_inputs = Vec::new();
    let mut outputs = Vec::new();

    for ins in ir.instructions.iter() {
        match ins {
            Instruction::PrivateInput {
                guard,
                val_t,
                output,
            } => {
                let active = match guard {
                    None => true,
                    Some(g) => resolve_bool(&mem, g)?,
                };
                let val = if !active {
                    default_ir_value(val_t)?
                } else {
                    let w = val_t.encoded_len();
                    if priv_idx + w > private_transcript.len() {
                        return Err("private transcript underflow".to_owned());
                    }
                    let v = decode_offcircuit(&private_transcript[priv_idx..priv_idx + w], val_t)
                        .map_err(|e| format!("private input decode failed: {e}"))?;
                    priv_idx += w;
                    v
                };
                mem.insert(output.clone(), val.clone());
                minimal_mem.insert(output.clone(), val);
            }
            Instruction::PublicInput {
                guard,
                val_t,
                output,
            } => {
                let active = match guard {
                    None => true,
                    Some(g) => resolve_bool(&mem, g)?,
                };
                if active {
                    return Err("unexpected active PublicInput in M2.1 circuit".to_owned());
                }
                let val = default_ir_value(val_t)?;
                mem.insert(output.clone(), val.clone());
                minimal_mem.insert(output.clone(), val);
            }
            Instruction::Add { a, b, output } => {
                let va = resolve_op(&mem, a)?;
                let vb = resolve_op(&mem, b)?;
                let res = add_offcircuit(&va, &vb).map_err(|e| e.to_string())?;
                mem.insert(output.clone(), res);
            }
            Instruction::Mul { a, b, output } => {
                let va = resolve_op(&mem, a)?;
                let vb = resolve_op(&mem, b)?;
                let res = mul_offcircuit(&va, &vb).map_err(|e| e.to_string())?;
                mem.insert(output.clone(), res);
            }
            Instruction::Neg { a, output } => {
                let va = resolve_op(&mem, a)?;
                let res = neg_offcircuit(&va).map_err(|e| e.to_string())?;
                mem.insert(output.clone(), res);
            }
            Instruction::Not { a, output } => {
                let b = resolve_bool(&mem, a)?;
                mem.insert(output.clone(), IrValue::Native(Fr::from(u64::from(!b))));
            }
            Instruction::And { inputs, output } => {
                let mut acc = true;
                for op in inputs {
                    acc = acc && resolve_bool(&mem, op)?;
                }
                mem.insert(output.clone(), IrValue::Native(Fr::from(u64::from(acc))));
            }
            Instruction::Or { inputs, output } => {
                let mut acc = false;
                for op in inputs {
                    acc = acc || resolve_bool(&mem, op)?;
                }
                mem.insert(output.clone(), IrValue::Native(Fr::from(u64::from(acc))));
            }
            Instruction::Xor { inputs, output } => {
                let mut acc = false;
                for op in inputs {
                    acc ^= resolve_bool(&mem, op)?;
                }
                mem.insert(output.clone(), IrValue::Native(Fr::from(u64::from(acc))));
            }
            Instruction::Copy { val, output } => {
                let v = resolve_op(&mem, val)?;
                mem.insert(output.clone(), v);
            }
            Instruction::TestEq { a, b, output } => {
                let va = resolve_op(&mem, a)?;
                let vb = resolve_op(&mem, b)?;
                let eq = test_eq_offcircuit(&va, &vb).map_err(|e| e.to_string())?;
                mem.insert(output.clone(), IrValue::Native(Fr::from(u64::from(eq))));
            }
            Instruction::CondSelect { bit, a, b, output } => {
                let cond = resolve_bool(&mem, bit)?;
                let va = resolve_op(&mem, a)?;
                let vb = resolve_op(&mem, b)?;
                let res = select_offcircuit(cond, &va, &vb).map_err(|e| e.to_string())?;
                mem.insert(output.clone(), res);
            }
            Instruction::LessThan { a, b, bits, output } => {
                let fa = resolve_fr(&mem, a)?;
                let fb = resolve_fr(&mem, b)?;
                if !fits_in_bits(fa, *bits) || !fits_in_bits(fb, *bits) {
                    return Err(format!("LessThan operand exceeds {bits} bits"));
                }
                let lt = cmp_fr_unsigned(fa, fb).is_lt();
                mem.insert(output.clone(), IrValue::Native(Fr::from(u64::from(lt))));
            }
            Instruction::DivModPowerOfTwo { val, bits, outputs } => {
                let fv = resolve_fr(&mem, val)?;
                let (q, r) = div_mod_pow2_fr(fv, *bits)?;
                mem.insert(outputs[0].clone(), IrValue::Native(q));
                mem.insert(outputs[1].clone(), IrValue::Native(r));
            }
            Instruction::Assert { cond } => {
                if !resolve_bool(&mem, cond)? {
                    return Err("assert failed".to_owned());
                }
            }
            Instruction::ConstrainBits { val, bits } => {
                let fv = resolve_fr(&mem, val)?;
                if !fits_in_bits(fv, *bits) {
                    return Err(format!("constrain_bits({bits}) failed"));
                }
            }
            Instruction::ConstrainToBoolean { val } => {
                let _ = resolve_bool(&mem, val)?;
            }
            Instruction::ConstrainEq { a, b } => {
                let va = resolve_op(&mem, a)?;
                let vb = resolve_op(&mem, b)?;
                let eq = test_eq_offcircuit(&va, &vb).map_err(|e| e.to_string())?;
                if !eq {
                    return Err("constrain_eq failed".to_owned());
                }
            }
            Instruction::Impact { guard, inputs } => {
                if resolve_bool(&mem, guard)? {
                    for op in inputs {
                        public_transcript_inputs.push(resolve_fr(&mem, op)?);
                    }
                }
            }
            Instruction::Output { vals } => {
                for val in vals {
                    let v = resolve_op(&mem, val)?;
                    for enc in encode_offcircuit(&v) {
                        let f: Fr = enc.try_into().map_err(|e: anyhow::Error| e.to_string())?;
                        outputs.push(f);
                    }
                }
            }
            Instruction::Encode { input, outputs } => {
                let v = resolve_op(&mem, input)?;
                let encs = encode_offcircuit(&v);
                if encs.len() != outputs.len() {
                    return Err("Encode arity mismatch".to_owned());
                }
                for (id, ev) in outputs.iter().zip(encs) {
                    mem.insert(id.clone(), ev);
                }
            }
            other => {
                return Err(format!(
                    "unsupported ZKIR instruction in M2.1 evaluator: {other:?}"
                ));
            }
        }
    }

    if priv_idx != private_transcript.len() {
        return Err(format!(
            "unconsumed private transcript entries: used {priv_idx} of {}",
            private_transcript.len()
        ));
    }

    Ok(EvalOutput {
        outputs,
        public_transcript_inputs,
        minimal_memory: minimal_mem,
    })
}

fn resolve_op(mem: &HashMap<Identifier, IrValue>, op: &Operand) -> Result<IrValue, String> {
    match op {
        Operand::Variable(id) => mem
            .get(id)
            .cloned()
            .ok_or_else(|| format!("unbound ZKIR variable {id:?}")),
        Operand::Immediate(imm) => Ok(IrValue::Native(*imm)),
    }
}

fn resolve_fr(mem: &HashMap<Identifier, IrValue>, op: &Operand) -> Result<Fr, String> {
    let v = resolve_op(mem, op)?;
    Fr::try_from(v).map_err(|e| e.to_string())
}

fn resolve_bool(mem: &HashMap<Identifier, IrValue>, op: &Operand) -> Result<bool, String> {
    match resolve_op(mem, op)? {
        IrValue::Bool(b) => Ok(b),
        IrValue::Native(f) => {
            if f == Fr::from(0u64) {
                Ok(false)
            } else if f == Fr::from(1u64) {
                Ok(true)
            } else {
                Err("expected boolean (0 or 1)".to_owned())
            }
        }
        other => Err(format!("expected boolean, found {other:?}")),
    }
}

fn default_ir_value(val_t: &IrType) -> Result<IrValue, String> {
    match val_t {
        IrType::Native => Ok(IrValue::Native(Fr::from(0u64))),
        IrType::Bool => Ok(IrValue::Bool(false)),
        IrType::Byte => Ok(IrValue::Byte(0)),
        IrType::Bytes(n) => Ok(IrValue::Bytes(vec![0u8; *n as usize])),
        other => Err(format!("unsupported default IrType {other:?}")),
    }
}

fn fits_in_bits(f: Fr, bits: u32) -> bool {
    let bytes = f.as_le_bytes();
    let total_bits = bytes.len() * 8;
    for bit_idx in (bits as usize)..total_bits {
        if (bytes[bit_idx / 8] >> (bit_idx % 8)) & 1 != 0 {
            return false;
        }
    }
    true
}

fn cmp_fr_unsigned(a: Fr, b: Fr) -> std::cmp::Ordering {
    let ab = a.as_le_bytes();
    let bb = b.as_le_bytes();
    for (&x, &y) in ab.iter().rev().zip(bb.iter().rev()) {
        match x.cmp(&y) {
            std::cmp::Ordering::Equal => continue,
            ord => return ord,
        }
    }
    std::cmp::Ordering::Equal
}

fn div_mod_pow2_fr(val: Fr, bits: u32) -> Result<(Fr, Fr), String> {
    let bytes = val.as_le_bytes();
    let mut rem_bytes = [0u8; 32];
    let mut quo_bytes = [0u8; 32];
    let b = bits as usize;
    for bit_idx in 0..(FR_BYTES_STORED * 8) {
        let bit = (bytes[bit_idx / 8] >> (bit_idx % 8)) & 1;
        if bit == 0 {
            continue;
        }
        if bit_idx < b {
            rem_bytes[bit_idx / 8] |= 1 << (bit_idx % 8);
        } else {
            let qidx = bit_idx - b;
            quo_bytes[qidx / 8] |= 1 << (qidx % 8);
        }
    }
    let q = Fr::from_le_bytes(&quo_bytes).ok_or_else(|| "invalid quotient Fr".to_owned())?;
    let r = Fr::from_le_bytes(&rem_bytes).ok_or_else(|| "invalid remainder Fr".to_owned())?;
    Ok((q, r))
}

fn reconstruct_pis(ir: &IrSource, preimage: &ProofPreimage, pi_skips: &[Option<usize>]) -> Vec<Fr> {
    let mut pis = vec![preimage.binding_input];
    if ir.do_communications_commitment
        && let Some((comm, _)) = preimage.communications_commitment
    {
        pis.push(comm);
    }
    let impact_counts: Vec<usize> = ir
        .instructions
        .iter()
        .filter_map(|ins| match ins {
            Instruction::Impact { inputs, .. } => Some(inputs.len()),
            _ => None,
        })
        .collect();
    let mut tx_idx = 0usize;
    for (skip, count) in pi_skips.iter().zip(impact_counts) {
        match skip {
            Some(n) => {
                for _ in 0..*n {
                    pis.push(Fr::from(0u64));
                }
            }
            None => {
                for _ in 0..count {
                    pis.push(preimage.public_transcript_inputs[tx_idx]);
                    tx_idx += 1;
                }
            }
        }
    }
    pis
}
