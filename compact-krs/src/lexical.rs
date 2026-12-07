//! Compact lexical grammar: whitespace, line comments, non-nested block comments,
//! identifiers, numeric literals (`dec`, `0x`, `0b`, `0o`), and string literals.

use k::{KItem, KResult};

k::layout! {
    r"([\ \t\r\n])",
    r"//[^\r\n]*",
    r"/\*([^*/]|\*+[^*/]|/+[^*/])*\*+/",
}

k::sorts! {
    impl KItem for CompactId, CompactNat, CompactStr, AtRun, AtContract, AtWitnesses, AtBytes;
    impl KResult for CompactId, CompactNat, CompactStr, AtRun, AtContract, AtWitnesses, AtBytes;
}

/// Compact identifier (`[A-Za-z_$][A-Za-z0-9_$]*`).
#[k::token(regex = r"[A-Za-z_$][A-Za-z0-9_$]*")]
pub struct CompactId(pub String);

/// Unsigned integer literal: `0`, non-zero decimal, hex (`0x`), binary (`0b`), or octal (`0o`).
#[k::token(regex = r"0|[1-9][0-9]*|0[xX][0-9a-fA-F]+|0[bB][01]+|0[oO][0-7]+")]
pub struct CompactNat(pub String);

/// Double-quoted or single-quoted Compact string literal (single line, backslash escapes).
#[k::token(regex = r#"\"([^\"\\\r\n]|\\.)*\"|'([^'\\\r\n]|\\.)*'"#)]
pub struct CompactStr(pub String);

/// Execution test harness directive tokens (`@run`, `@contract`, `@witnesses`, `@bytes`).
/// Kept as single lexical tokens so `run`, `contract`, `witnesses`, and `bytes` remain
/// ordinary Compact identifiers (e.g., `ContractAddress.bytes`).
#[k::token(regex = r"@run")]
pub struct AtRun(pub String);

#[k::token(regex = r"@contract")]
pub struct AtContract(pub String);

#[k::token(regex = r"@witnesses")]
pub struct AtWitnesses(pub String);

#[k::token(regex = r"@bytes")]
pub struct AtBytes(pub String);
