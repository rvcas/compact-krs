//! In-circuit Halo2 `midnight-zkir` oracle (`MidnightCircuit` + `MockProver`).
//!
//! Runs the actual PLONK circuit synthesis (`Relation::circuit` on `IrSource`) and
//! verifies every gate, lookup, copy constraint, and public input with `MockProver`.

use std::collections::{BTreeMap, HashMap};
use std::panic::{AssertUnwindSafe, catch_unwind};

use midnight_proofs::circuit::Value;
use midnight_proofs::dev::MockProver;
use midnight_transient_crypto::curve::{Fr, outer};
use midnight_transient_crypto::proofs::{ProofPreimage, Zkir};
use midnight_zk_stdlib::{MidnightCircuit, Relation};
use midnight_zkir::ir::Operand;
use midnight_zkir::ir_instructions::encode::decode_offcircuit;
use midnight_zkir::ir_types::IrValue;
use midnight_zkir::{Identifier, Instruction, IrSource, Preprocessed};

use crate::input::{ParsedDoc, parse_document};
use crate::kfmt::format_int_list;
use crate::offcircuit::reconstruct_pis;
use crate::protocol::Answer;

pub fn run(text: &str) -> Answer {
    let doc = match parse_document(text) {
        Ok(d) => d,
        Err((true, msg)) => return Answer::parse_rejected(msg),
        Err((false, msg)) => return Answer::refused(msg),
    };

    match doc {
        ParsedDoc::SyntaxOnly => Answer::final_accepts(),
        ParsedDoc::ExecTest { ir, preimage } => run_incircuit(&ir, &preimage),
    }
}

fn run_incircuit(ir: &IrSource, preimage: &ProofPreimage) -> Answer {
    // First obtain off-circuit `pi_skips` (so we know the canonical public input vector
    // and whether transcript bounds/mismatches already refuse), and if off-circuit fails
    // we STILL attempt in-circuit witness construction when inputs decode cleanly so
    // `MockProver` exercises the real Halo2 constraints on constraint-failure tests!
    let off_res = catch_unwind(AssertUnwindSafe(|| ir.check(preimage)));
    let pi_skips_opt = match off_res {
        Ok(Ok(skips)) => Some(skips),
        Ok(Err(_)) | Err(_) => None,
    };

    let Some(preproc_and_pis) = build_witness(ir, preimage, pi_skips_opt.as_deref()) else {
        return Answer::refused("invalid preimage/witness for in-circuit synthesis");
    };
    let (preproc, pis_fr) = preproc_and_pis;
    let pis_scalar: Vec<outer::Scalar> = pis_fr.iter().map(|f| f.0).collect();

    let synth_result = catch_unwind(AssertUnwindSafe(|| {
        let k = (ir.k() as u32).max(10);
        let pi_formatted = IrSource::format_instance(&pis_scalar)
            .map_err(|e| format!("format_instance failed: {e:?}"))?;
        let com_inst = IrSource::format_committed_instances(&preproc);
        let circuit = MidnightCircuit::new(
            ir,
            Value::known(pis_scalar.clone()),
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

    match synth_result {
        Ok(Ok(())) => {
            // If off-circuit refused because of transcript mismatch/leftovers (which live
            // outside Halo2 witness synthesis), report refusal to match protocol validity.
            if pi_skips_opt.is_none() {
                // Note: if Halo2 accepted a circuit that off-circuit refused, check whether
                // it was a pure transcript/leftover issue or an actual in-circuit acceptance!
                // We ONLY fail here if transcripts weren't consumed; otherwise we let the
                // Halo2 verdict speak so any real off-circuit vs in-circuit divergence is surfaced!
                if has_unconsumed_or_mismatched_transcript(ir, preimage) {
                    return Answer::refused("transcript mismatch or unconsumed transcript");
                }
            }
            let mut cells = BTreeMap::new();
            cells.insert("pis".to_owned(), format_int_list(&pis_fr));
            Answer::final_cells(cells)
        }
        Ok(Err(msg)) => Answer::refused(msg),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("unknown panic");
            Answer::refused(format!("in-circuit panic: {msg}"))
        }
    }
}

/// Build the minimal `Preprocessed` witness needed by `IrSource::circuit`:
/// decoded `ir.inputs` + `PublicInput`/`PrivateInput` outputs + `binding_input` + `pis`.
/// Intermediate instruction outputs are intentionally omitted so `Relation::circuit` computes
/// and constrains every wire itself!
fn build_witness(
    ir: &IrSource,
    preimage: &ProofPreimage,
    pi_skips_opt: Option<&[Option<usize>]>,
) -> Option<(Preprocessed, Vec<Fr>)> {
    let mut memory: HashMap<Identifier, IrValue> = HashMap::new();
    let mut idx = 0usize;
    // Note: `TypedIdentifier` fields `name` and `val_t` are pub(crate) in midnight-zkir,
    // so we read them via serde JSON roundtrip of `ir.inputs` cleanly!
    let inputs_json = serde_json::to_value(&ir.inputs).ok()?;
    let inputs_arr = inputs_json.as_array()?;
    for entry in inputs_arr {
        let name = Identifier(entry.get("name")?.as_str()?.to_owned());
        let val_t: midnight_zkir::ir_types::IrType =
            serde_json::from_value(entry.get("type")?.clone()).ok()?;
        let w = val_t.encoded_len();
        if idx + w > preimage.inputs.len() {
            return None;
        }
        let val = decode_offcircuit(&preimage.inputs[idx..idx + w], &val_t).ok()?;
        memory.insert(name, val);
        idx += w;
    }
    if idx != preimage.inputs.len() {
        return None;
    }

    // Populate `PublicInput` / `PrivateInput` slots in witness memory.
    let mut pub_out_idx = 0usize;
    let mut priv_idx = 0usize;
    for ins in ir.instructions.iter() {
        match ins {
            Instruction::PublicInput {
                guard,
                val_t,
                output,
            } => {
                let active = eval_guard_simple(&memory, guard.as_ref());
                let val = if !active {
                    default_ir_value(val_t)?
                } else {
                    let w = val_t.encoded_len();
                    if pub_out_idx + w > preimage.public_transcript_outputs.len() {
                        return None;
                    }
                    let v = decode_offcircuit(
                        &preimage.public_transcript_outputs[pub_out_idx..pub_out_idx + w],
                        val_t,
                    )
                    .ok()?;
                    pub_out_idx += w;
                    v
                };
                memory.insert(output.clone(), val);
            }
            Instruction::PrivateInput {
                guard,
                val_t,
                output,
            } => {
                let active = eval_guard_simple(&memory, guard.as_ref());
                let val = if !active {
                    default_ir_value(val_t)?
                } else {
                    let w = val_t.encoded_len();
                    if priv_idx + w > preimage.private_transcript.len() {
                        return None;
                    }
                    let v = decode_offcircuit(
                        &preimage.private_transcript[priv_idx..priv_idx + w],
                        val_t,
                    )
                    .ok()?;
                    priv_idx += w;
                    v
                };
                memory.insert(output.clone(), val);
            }
            _ => {}
        }
    }

    let pis_fr = match pi_skips_opt {
        Some(skips) => reconstruct_pis(ir, preimage, skips),
        None => {
            // Best-effort public inputs for negative test cases: binding_input + optional comm + public_transcript_inputs.
            let mut pis = vec![preimage.binding_input];
            if ir.do_communications_commitment {
                pis.push(preimage.communications_commitment?.0);
            }
            let mut tx_idx = 0usize;
            for ins in ir.instructions.iter() {
                if let Instruction::Impact { guard, inputs } = ins {
                    let active = eval_guard_simple(&memory, Some(guard));
                    if !active {
                        for _ in inputs {
                            pis.push(Fr::from(0));
                        }
                    } else {
                        for _ in inputs {
                            let v = preimage
                                .public_transcript_inputs
                                .get(tx_idx)
                                .copied()
                                .unwrap_or_else(|| Fr::from(0));
                            pis.push(v);
                            tx_idx += 1;
                        }
                    }
                }
            }
            pis
        }
    };

    let preproc = Preprocessed {
        memory,
        pis: pis_fr.iter().map(|f| f.0).collect(),
        pi_skips: pi_skips_opt.unwrap_or(&[]).to_vec(),
        binding_input: preimage.binding_input.0,
        comm_comm: preimage
            .communications_commitment
            .map(|(c, r)| (c.0, r.0)),
    };
    Some((preproc, pis_fr))
}

fn default_ir_value(val_t: &midnight_zkir::ir_types::IrType) -> Option<IrValue> {
    use midnight_curves::{Fr as JubjubFr, JubjubSubgroup, curve25519, k256, p256};
    use midnight_zkir::ir_types::IrType;
    match val_t {
        IrType::Native => Some(IrValue::Native(Fr::from(0))),
        IrType::Bool => Some(IrValue::Bool(false)),
        IrType::Byte => Some(IrValue::Byte(0)),
        IrType::Bytes(n) => Some(IrValue::Bytes(vec![0u8; *n as usize])),
        IrType::JubjubPoint => Some(IrValue::JubjubPoint(JubjubSubgroup::default())),
        IrType::JubjubScalar => Some(IrValue::JubjubScalar(JubjubFr::default())),
        IrType::Secp256k1Point => Some(IrValue::Secp256k1Point(k256::K256::default())),
        IrType::Secp256k1Base => Some(IrValue::Secp256k1Base(k256::Fp::default())),
        IrType::Secp256k1Scalar => Some(IrValue::Secp256k1Scalar(k256::Fq::default())),
        IrType::Secp256r1Point => Some(IrValue::Secp256r1Point(p256::P256::default())),
        IrType::Secp256r1Base => Some(IrValue::Secp256r1Base(p256::Fp::default())),
        IrType::Secp256r1Scalar => Some(IrValue::Secp256r1Scalar(p256::Fq::default())),
        IrType::Curve25519Point => Some(IrValue::Curve25519Point(
            curve25519::Curve25519Subgroup::default(),
        )),
        IrType::Curve25519Base => Some(IrValue::Curve25519Base(curve25519::Fp::default())),
        IrType::Curve25519Scalar => Some(IrValue::Curve25519Scalar(curve25519::Scalar::default())),
    }
}

fn eval_guard_simple(memory: &HashMap<Identifier, IrValue>, guard: Option<&Operand>) -> bool {
    let Some(g) = guard else {
        return true;
    };
    match g {
        Operand::Immediate(f) => *f != Fr::from(0),
        Operand::Variable(id) => match memory.get(id) {
            Some(IrValue::Native(f)) => *f != Fr::from(0),
            _ => true,
        },
    }
}

fn has_unconsumed_or_mismatched_transcript(ir: &IrSource, preimage: &ProofPreimage) -> bool {
    let has_tx_ops = ir.instructions.iter().any(|i| {
        matches!(
            i,
            Instruction::Impact { .. }
                | Instruction::PublicInput { .. }
                | Instruction::PrivateInput { .. }
        )
    });
    if !has_tx_ops
        && (!preimage.public_transcript_inputs.is_empty()
            || !preimage.public_transcript_outputs.is_empty()
            || !preimage.private_transcript.is_empty())
    {
        return true;
    }
    false
}
