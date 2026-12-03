//! Off-circuit `midnight-zkir` oracle (`IrSource::check` / `preprocess`).

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::proofs::{ProofPreimage, Zkir};
use midnight_zkir::{Instruction, IrSource};

use crate::input::{ParsedDoc, parse_document};
use crate::kfmt::{format_int_list, format_skip_list};
use crate::protocol::Answer;

pub fn run(text: &str) -> Answer {
    let doc = match parse_document(text) {
        Ok(d) => d,
        Err((true, msg)) => return Answer::parse_rejected(msg),
        Err((false, msg)) => return Answer::refused(msg),
    };

    match doc {
        ParsedDoc::SyntaxOnly => Answer::final_accepts(),
        ParsedDoc::ExecTest { ir, preimage } => run_exec(&ir, &preimage),
    }
}

fn run_exec(ir: &IrSource, preimage: &ProofPreimage) -> Answer {
    // Catch panics (e.g. out-of-bounds transcript slice inside midnight-zkir) so
    // the comparator reports a clean refusal instead of crashing kink-flow.
    let checked = catch_unwind(AssertUnwindSafe(|| ir.check(preimage)));
    let pi_skips = match checked {
        Ok(Ok(skips)) => skips,
        Ok(Err(err)) => return Answer::refused(format!("off-circuit check failed: {err}")),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("unknown panic");
            return Answer::refused(format!("off-circuit panic in midnight-zkir: {msg}"));
        }
    };

    let pis = reconstruct_pis(ir, preimage, &pi_skips);
    let mut cells = BTreeMap::new();
    cells.insert("pis".to_owned(), format_int_list(&pis));
    cells.insert("piskips".to_owned(), format_skip_list(&pi_skips));
    Answer::final_cells(cells)
}

/// Reconstruct the exact `pis` vector produced by a passing `IrSource::check(preimage)`:
/// `binding_input`, optional `comm_comm.0`, then for each `Impact` instruction either
/// `count` zeros (when `pi_skips[i] == Some(count)`) or the next `count` elements from
/// `preimage.public_transcript_inputs` (verified equal during `check`).
pub fn reconstruct_pis(
    ir: &IrSource,
    preimage: &ProofPreimage,
    pi_skips: &[Option<usize>],
) -> Vec<Fr> {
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
                    pis.push(Fr::from(0));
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
