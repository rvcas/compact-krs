//! `kink-implementation/6` dual comparator driver for `zkir-krs`.
//!
//! Subcommands:
//! - `zkir-krs-compare offcircuit` — runs `midnight-zkir`'s off-circuit preprocessing VM (`IrSource::check`).
//! - `zkir-krs-compare incircuit`  — runs `midnight-zkir`'s in-circuit Halo2 synthesizer (`MockProver`).

mod incircuit;
mod input;
mod kfmt;
mod offcircuit;
mod protocol;

use std::env;
use std::io::{self, Read};
use std::process::ExitCode;

use protocol::{Answer, PROTOCOL, Request};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let engine = match args.first().map(String::as_str) {
        Some("offcircuit") => "offcircuit",
        Some("incircuit") => "incircuit",
        other => {
            eprintln!("usage: zkir-krs-compare <offcircuit|incircuit> (got {other:?})");
            return ExitCode::from(2);
        }
    };

    let mut raw = String::new();
    if let Err(e) = io::stdin().read_to_string(&mut raw) {
        eprintln!("failed to read kink request from stdin: {e}");
        return ExitCode::from(2);
    }

    let req: Request = match serde_json::from_str(&raw) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("failed to decode kink request JSON: {e}");
            return ExitCode::from(2);
        }
    };

    if req.protocol != PROTOCOL {
        eprintln!(
            "unsupported kink protocol `{}` (expected `{PROTOCOL}`)",
            req.protocol
        );
        return ExitCode::from(2);
    }

    let Some(pgm) = req.inputs.get("PGM") else {
        eprintln!("missing required input `PGM` in kink request");
        return ExitCode::from(2);
    };

    let answer: Answer = match engine {
        "offcircuit" => offcircuit::run(&pgm.text),
        "incircuit" => incircuit::run(&pgm.text),
        _ => unreachable!(),
    };

    match serde_json::to_string(&answer) {
        Ok(json) => {
            println!("{json}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("failed to serialize kink answer JSON: {e}");
            ExitCode::from(2)
        }
    }
}
