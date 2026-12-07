//! Modular concrete syntax for Midnight Compact (M2.1 core slice) and `.compact-test` envelopes.

pub mod decls;
pub mod envelope;
pub mod exprs;
pub mod stmts;
pub mod types;

use crate::syntax::decls::CompactProgram;
use crate::syntax::envelope::CompactTest;
use crate::{CompactDocument, CompactDocumentSort};

k::sorts! {
    impl CompactDocument for CompactProgram, CompactTest;
}
