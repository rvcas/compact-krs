//! BLS12-381 scalar field (`Fr`) arithmetic and ZKIR lexical token decoding.
//!
//! `Fr` is the scalar field of BLS12-381 (also the base field of Jubjub):
//! `r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001` (255 bits).

use k::Term;
use k::builtin::{Bool, Int, int, string};

use crate::lexical::{HexImmStr, NatLit, TyBytes, VarStr};

// ---------------------------------------------------------------------------
// Builtin hooks for token decoding and modular exponentiation
// ---------------------------------------------------------------------------

#[k::function(total, internal, hook = "STRING.token2string")]
pub fn VarToRawStr(tok: Term<VarStr>) -> Term<string::String>;

#[k::function(total, internal, hook = "STRING.token2string")]
pub fn HexImmToRawStr(tok: Term<HexImmStr>) -> Term<string::String>;

#[k::function(total, internal, hook = "STRING.token2string")]
pub fn NatToRawStr(tok: Term<NatLit>) -> Term<string::String>;

#[k::function(total, internal, hook = "STRING.token2string")]
pub fn TyBytesToRawStr(tok: Term<TyBytes>) -> Term<string::String>;

#[k::function(total, internal, hook = "STRING.string2base")]
pub fn StrToBase(text: Term<string::String>, base: Term<Int>) -> Term<Int>;

#[k::function(total, internal, hook = "INT.powmod")]
pub fn PowMod(base: Term<Int>, exp: Term<Int>, modulus: Term<Int>) -> Term<Int>;

// ---------------------------------------------------------------------------
// Constants & token decoders
// ---------------------------------------------------------------------------

/// Number of bits in BLS12-381 `Fr` (`FR_BITS = 255`).
#[k::constant]
pub const FR_BITS: Int = 255;

/// Maximum byte length of a canonical `Fr` encoding (`FR_BYTES = 32`).
#[k::constant]
pub const FR_BYTES: Int = 32;

/// Number of whole bytes stored in one `Fr` (`BYTES_PER_FIELD_ELEMENT = 31`).
#[k::constant]
pub const BYTES_PER_FIELD_ELEMENT: Int = 31;

/// Number of whole bits stored in one `Fr` (`FR_BYTES_STORED * 8 = 248`).
#[k::constant]
pub const FR_STORED_BITS: Int = 248;

/// Maximum length `n` allowed for a `Bytes<n>` type (`2^24 = 16777216`).
#[k::constant]
pub const MAX_BYTES_LEN: Int = 16777216;

/// BLS12-381 scalar field prime modulus `r`.
#[k::function(total, internal)]
pub fn FrModulus() -> Term<Int> {
    StrToBase(
        "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001",
        16,
    )
}

/// Strip surrounding quotes from a `VarStr` token (`"%v_0"` -> `"%v_0"`).
#[k::function(
    total,
    assumed = "VarStr always begins and ends with a double quote",
    internal
)]
pub fn DecodeVar(tok: Term<VarStr>) -> Term<string::String> {
    StripQuotes(VarToRawStr(tok))
}

#[k::function(
    total,
    assumed = "input string has length >= 2 with surrounding quotes",
    internal
)]
pub fn StripQuotes(raw: Term<string::String>) -> Term<string::String> {
    string::substr(raw, 1, string::length(raw) - 1)
}

/// Decode a `NatLit` token into a non-negative `Int`.
#[k::function(total, assumed = "NatLit matches canonical unsigned int", internal)]
pub fn DecodeNat(tok: Term<NatLit>) -> Term<Int> {
    string::to_int(NatToRawStr(tok))
}

/// Extract length `n` from a `TyBytes` token (`"Bytes<32>"` -> `32`).
#[k::function(
    total,
    assumed = "TyBytes always matches \"Bytes<[1-9][0-9]*>\"",
    internal
)]
pub fn DecodeBytesTypeLen(tok: Term<TyBytes>) -> Term<Int> {
    DecodeBytesTypeLenStr(TyBytesToRawStr(tok))
}

#[k::function(
    total,
    assumed = "raw always has prefix \"Bytes< (len 7) and suffix >\" (len 2)",
    internal
)]
pub fn DecodeBytesTypeLenStr(raw: Term<string::String>) -> Term<Int> {
    string::to_int(string::substr(raw, 7, string::length(raw) - 2))
}

/// Decode a `HexImmStr` token (`"0x..."`, `"-0x..."`, `"0X..."`, `"-0X..."`)
/// as little-endian bytes into canonical `0 <= v < r`, or `-1` if out of range
/// (more than 32 bytes or integer value `>= r`).
#[k::function(
    total,
    assumed = "HexImmStr matches \"-?0[xX]([0-9a-fA-F]{2})+\"",
    internal
)]
pub fn DecodeHexImm(tok: Term<HexImmStr>) -> Term<Int> {
    DecodeHexImmInner(StripQuotes(HexImmToRawStr(tok)))
}

#[k::function(total, assumed = "inner matches -?0[xX]([0-9a-fA-F]{2})+", internal)]
pub fn DecodeHexImmInner(inner: Term<string::String>) -> Term<Int> {
    if string::substr(inner, 0, 1) == "-" {
        DecodeHexPayload(string::substr(inner, 3, string::length(inner)), true)
    } else {
        DecodeHexPayload(string::substr(inner, 2, string::length(inner)), false)
    }
}

#[k::function(
    total,
    assumed = "hex has even non-zero length of hex digits",
    internal
)]
pub fn DecodeHexPayload(hex: Term<string::String>, negate: Term<Bool>) -> Term<Int> {
    if string::length(hex) > FR_BYTES * 2 {
        -1
    } else {
        FinalizeHexFr(DecodeLeHexLoop(hex, 0, 1, 0), negate)
    }
}

#[k::function(
    total,
    assumed = "terminates because idx increases by 2 toward string::length(hex)",
    internal
)]
pub fn DecodeLeHexLoop(
    hex: Term<string::String>,
    idx: Term<Int>,
    mult: Term<Int>,
    acc: Term<Int>,
) -> Term<Int> {
    if idx >= string::length(hex) {
        acc
    } else {
        DecodeLeHexLoop(
            hex,
            idx + 2,
            mult * 256,
            acc + StrToBase(string::substr(hex, idx, idx + 2), 16) * mult,
        )
    }
}

#[k::function(total, internal)]
pub fn FinalizeHexFr(val: Term<Int>, negate: Term<Bool>) -> Term<Int> {
    if val >= FrModulus() {
        -1
    } else if negate {
        FrNeg(val)
    } else {
        val
    }
}

// ---------------------------------------------------------------------------
// BLS12-381 Fr field operations
// ---------------------------------------------------------------------------

#[k::function(total, assumed = "FrModulus() is the non-zero BLS12-381 scalar prime", internal)]
pub fn FrAdd(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    int::rem_euclid(a + b, FrModulus())
}

#[k::function(total, assumed = "FrModulus() is the non-zero BLS12-381 scalar prime", internal)]
pub fn FrMul(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    int::rem_euclid(a * b, FrModulus())
}

#[k::function(total, internal)]
pub fn FrNeg(a: Term<Int>) -> Term<Int> {
    if a == 0 {
        0
    } else {
        FrModulus() - a
    }
}

/// Multiplicative inverse in `Fr` (`a^(r-2) mod r`), valid for `0 < a < r`.
#[k::function(total, assumed = "only called with 0 < a < FrModulus()", internal)]
pub fn FrInv(a: Term<Int>) -> Term<Int> {
    PowMod(a, FrModulus() - 2, FrModulus())
}

/// Compute `2^n` for `n >= 0`.
#[k::function(total, assumed = "n >= 0", internal)]
pub fn Pow2(n: Term<Int>) -> Term<Int> {
    int::pow(2, n)
}
