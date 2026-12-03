//! Modular KRS (`k`) concrete syntax and operational semantics for Midnight ZKIR v3.0–3.2.
//!
//! - `main` facet: concrete JSON syntax for ZKIR circuits & execution test envelopes plus
//!   operational semantics (`ZkirMachine`) over BLS12-381 `Fr`.
//! - `syntax` facet (`cfg(zkir_mode = "syntax")`): concrete ZKIR syntax only, reusable by
//!   downstream specifications such as `compact-krs`.

pub mod lexical;
pub mod syntax;

#[cfg(not(zkir_mode = "syntax"))]
pub mod semantics;

k::sorts! {
    // Top-level document: either a standalone ZKIR circuit JSON object (`ZkirCircuit`)
    // or an execution test envelope (`ZkirTest` = `{ "circuit": ..., "preimage": ... }`).
    ZkirDocument;
}

#[cfg(test)]
mod tests {
    #[test]
    fn host_descriptors_register_without_error() {
        let count = k::host_descriptors().count();
        assert!(count > 0, "expected registered KRS syntax descriptors");
    }
}
