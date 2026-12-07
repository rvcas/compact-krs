//! Modular KRS (`k`) concrete syntax, static analysis (typechecker + Witness Protection Pass),
//! and operational semantics for Midnight Compact (M2.1 core slice).

pub mod lexical;
pub mod syntax;

#[cfg(not(compact_mode = "syntax"))]
pub mod semantics;

k::sorts! {
    // Top-level document: either a standalone `.compact` contract (`CompactProgram`)
    // or a `.compact-test` execution envelope (`CompactTest`).
    CompactDocument;
}

#[cfg(test)]
mod tests {
    #[test]
    fn host_descriptors_register_without_error() {
        let count = k::host_descriptors().count();
        assert!(count > 0, "expected registered KRS syntax descriptors");
    }
}
