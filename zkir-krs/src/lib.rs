//! Modular KRS (`k`) concrete syntax and operational semantics for Midnight ZKIR v3.0–3.2.
//!
//! - `main` facet: concrete JSON syntax for ZKIR circuits & execution test envelopes plus
//!   operational semantics (`ZkirMachine`) over BLS12-381 `Fr`.
//! - `syntax` facet (`cfg(zkir_mode = "syntax")`): concrete ZKIR syntax only.
//! - `ir` facet (`cfg(zkir_mode = "ir")`): lexical-free internal ZKIR v3.1 IR, canonical JSON
//!   serializer, and in-K BLS12-381 `Fr` evaluator reusable by downstream compilers such as
//!   `compact-zkir-krs`.

#[cfg(not(zkir_mode = "ir"))]
pub mod lexical;
#[cfg(not(zkir_mode = "ir"))]
pub mod syntax;

#[cfg(all(not(zkir_mode = "syntax"), not(zkir_mode = "ir")))]
pub mod semantics;

#[cfg(any(
    zkir_mode = "ir",
    all(feature = "ir", not(zkir_mode = "main"), not(zkir_mode = "syntax"))
))]
pub mod ir;

#[cfg(not(zkir_mode = "ir"))]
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
