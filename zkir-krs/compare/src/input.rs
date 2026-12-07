//! Parsing of ZKIR `.zkir` documents and `.zkir-test` execution envelopes.

use std::borrow::Cow;

use anyhow::{Result, bail};
use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::proofs::{KeyLocation, ProofPreimage};
use midnight_zkir::IrSource;
use serde_json::Value;

pub enum ParsedDoc {
    SyntaxOnly,
    ExecTest {
        ir: IrSource,
        preimage: ProofPreimage,
    },
}

/// Decode a ZKIR little-endian hex immediate string (`"0x..."` / `"-0x..."`) matching
/// `midnight_zkir::ir::Operand::deserialize`.
pub fn parse_hex_fr(s: &str) -> Result<Fr> {
    let mut repr = s.as_bytes();
    let negate = if !repr.is_empty() && repr[0] == b'-' {
        repr = &repr[1..];
        true
    } else {
        false
    };
    if !repr.starts_with(b"0x") && !repr.starts_with(b"0X") {
        bail!("expected hex immediate starting with '0x', got '{s}'");
    }
    let hex_str = &repr[2..];
    if hex_str.is_empty() {
        bail!("hex immediate must have at least one digit after '0x'");
    }
    let bytes = hex::decode(hex_str)?;
    let field = Fr::from_le_bytes(&bytes)
        .ok_or_else(|| anyhow::anyhow!("out of range for field element: '{s}'"))?;
    Ok(if negate { -field } else { field })
}

fn parse_hex_fr_vec(val: Option<&Value>, field_name: &str) -> Result<Vec<Fr>> {
    let Some(v) = val else {
        return Ok(Vec::new());
    };
    let arr = v
        .as_array()
        .ok_or_else(|| anyhow::anyhow!("expected array for preimage.{field_name}"))?;
    arr.iter()
        .map(|elem| {
            let s = elem
                .as_str()
                .ok_or_else(|| anyhow::anyhow!("expected hex string in preimage.{field_name}"))?;
            parse_hex_fr(s)
        })
        .collect()
}

/// Parse either a bare `.zkir` circuit JSON or a `.zkir-test` envelope `{ "circuit": ..., "preimage": ... }`.
/// Returns `Ok(ParsedDoc)` or `Err((is_parse_error, message))`.
pub fn parse_document(text: &str) -> std::result::Result<ParsedDoc, (bool, String)> {
    let root: Value =
        serde_json::from_str(text).map_err(|e| (true, format!("JSON parse error: {e}")))?;
    let obj = root
        .as_object()
        .ok_or_else(|| (true, "expected top-level JSON object".to_owned()))?;

    if obj.contains_key("circuit") && obj.contains_key("preimage") {
        let circuit_val = &obj["circuit"];
        let circuit_bytes =
            serde_json::to_vec(circuit_val).map_err(|e| (true, format!("encode circuit: {e}")))?;
        let ir = IrSource::load(&circuit_bytes[..]).map_err(|e| {
            // Version or field-range errors inside circuit JSON are refused at runtime in zkir-krs.
            (false, format!("IrSource::load failed: {e}"))
        })?;

        let pre_obj = obj["preimage"]
            .as_object()
            .ok_or_else(|| (true, "expected JSON object for preimage".to_owned()))?;

        let binding_input = match pre_obj.get("binding_input") {
            Some(v) => {
                let s = v
                    .as_str()
                    .ok_or_else(|| (true, "expected hex string for binding_input".to_owned()))?;
                parse_hex_fr(s).map_err(|e| (false, e.to_string()))?
            }
            None => Fr::from(0),
        };
        let inputs = parse_hex_fr_vec(pre_obj.get("inputs"), "inputs")
            .map_err(|e| (false, e.to_string()))?;
        let private_transcript =
            parse_hex_fr_vec(pre_obj.get("private_transcript"), "private_transcript")
                .map_err(|e| (false, e.to_string()))?;
        let public_transcript_inputs = parse_hex_fr_vec(
            pre_obj.get("public_transcript_inputs"),
            "public_transcript_inputs",
        )
        .map_err(|e| (false, e.to_string()))?;
        let public_transcript_outputs = parse_hex_fr_vec(
            pre_obj.get("public_transcript_outputs"),
            "public_transcript_outputs",
        )
        .map_err(|e| (false, e.to_string()))?;
        let communications_commitment = match pre_obj.get("communications_commitment") {
            None | Some(Value::Null) => None,
            Some(v) => {
                let arr = v.as_array().ok_or_else(|| {
                    (
                        true,
                        "expected 2-element array or null for communications_commitment".to_owned(),
                    )
                })?;
                if arr.len() != 2 {
                    return Err((
                        true,
                        "expected 2-element array for communications_commitment".to_owned(),
                    ));
                }
                let comm_s = arr[0].as_str().ok_or_else(|| {
                    (
                        true,
                        "expected hex string for communications_commitment[0]".to_owned(),
                    )
                })?;
                let rand_s = arr[1].as_str().ok_or_else(|| {
                    (
                        true,
                        "expected hex string for communications_commitment[1]".to_owned(),
                    )
                })?;
                let comm = parse_hex_fr(comm_s).map_err(|e| (false, e.to_string()))?;
                let rand = parse_hex_fr(rand_s).map_err(|e| (false, e.to_string()))?;
                Some((comm, rand))
            }
        };

        let preimage = ProofPreimage {
            inputs,
            private_transcript,
            public_transcript_inputs,
            public_transcript_outputs,
            binding_input,
            communications_commitment,
            key_location: KeyLocation(Cow::Borrowed("zkir-krs-compare")),
        };

        Ok(ParsedDoc::ExecTest { ir, preimage })
    } else {
        let _ir = IrSource::load(text.as_bytes()).map_err(|e| (true, format!("IrSource::load: {e}")))?;
        Ok(ParsedDoc::SyntaxOnly)
    }
}
