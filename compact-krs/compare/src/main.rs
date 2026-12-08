//! `compact-krs-compare` — `kink-implementation/6` differential oracle for `compact-krs`.
//!
//! Modes:
//! - `offcircuit`: checks `.compact` with `compact check` and executes `.compact-test`
//!   via `compact build --skip-zk` -> `midnight-zkir::IrSource::check`.
//! - `incircuit`: checks `.compact` with `compact check` and verifies `.compact-test`
//!   via `compact build --skip-zk` -> Halo2 `MockProver` (`MidnightCircuit`).

mod input;
mod kfmt;
mod klower;
mod protocol;
mod runner;
mod zkir_eval;

use std::env;
use std::io::{self, Read};
use std::process::ExitCode;

use protocol::{Answer, PROTOCOL, Request};

fn main() -> ExitCode {
    let mode = match env::args().nth(1).as_deref() {
        Some("offcircuit") => runner::Mode::OffCircuit,
        Some("incircuit") => runner::Mode::InCircuit,
        Some("klower-zkir-krs") => runner::Mode::KLowerZkirKrs,
        Some("klower-offcircuit") => runner::Mode::KLowerOffCircuit,
        Some("klower-incircuit") => runner::Mode::KLowerInCircuit,
        other => {
            eprintln!(
                "usage: compact-krs-compare <offcircuit|incircuit|klower-zkir-krs|klower-offcircuit|klower-incircuit> (got {other:?})"
            );
            return ExitCode::from(2);
        }
    };

    let mut raw = String::new();
    if let Err(err) = io::stdin().read_to_string(&mut raw) {
        eprintln!("failed to read stdin: {err}");
        return ExitCode::from(2);
    }

    let req: Request = match serde_json::from_str(&raw) {
        Ok(r) => r,
        Err(err) => {
            eprintln!("invalid kink-implementation request JSON: {err}");
            return ExitCode::from(2);
        }
    };

    if req.protocol != PROTOCOL {
        eprintln!(
            "unsupported kink-implementation protocol {:?}, expected {PROTOCOL:?}",
            req.protocol
        );
        return ExitCode::from(2);
    }

    let text = match req.inputs.get("PGM") {
        Some(v) => v.text.as_str(),
        None => {
            let ans = Answer::parse_rejected("missing PGM input");
            println!("{}", serde_json::to_string(&ans).unwrap());
            return ExitCode::SUCCESS;
        }
    };

    let ans = runner::run(text, mode);
    println!("{}", serde_json::to_string(&ans).unwrap());
    ExitCode::SUCCESS
}
