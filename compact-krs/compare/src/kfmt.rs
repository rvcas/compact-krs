//! Canonical K-term formatters for `compact-krs` `<result>` cells.

use midnight_transient_crypto::curve::Fr;

use crate::runner::CVal;

/// Format a BLS12-381 `Fr` as its canonical non-negative decimal integer in `[0, p)`.
pub fn fr_to_decimal(f: Fr) -> String {
    let bytes = f.as_le_bytes();
    let mut digits = vec![0u8];
    for &byte in bytes.iter().rev() {
        let mut carry = byte as u32;
        for d in digits.iter_mut() {
            let val = (*d as u32) * 256 + carry;
            *d = (val % 10) as u8;
            carry = val / 10;
        }
        while carry > 0 {
            digits.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    digits
        .into_iter()
        .rev()
        .map(|d| (b'0' + d) as char)
        .collect()
}

/// Format an `IntList` matching KRS `CIntList` (`# intNil` / `# intCons ( x , xs )`).
pub fn format_int_list(bytes: &[u8]) -> String {
    let mut out = "# intNil".to_owned();
    for &b in bytes.iter().rev() {
        out = format!("# intCons ( {b} , {out} )");
    }
    out
}

/// Format a `CValList` matching KRS `CValList` (`# valNil` / `# valCons ( v , vs )`).
pub fn format_val_list(vals: &[CVal]) -> String {
    let mut out = "# valNil".to_owned();
    for v in vals.iter().rev() {
        out = format!("# valCons ( {} , {out} )", format_cval(v));
    }
    out
}

/// Format a `CVal` matching KRS `CVal`:
/// - `# vField ( Int )`
/// - `# vUint ( Int )`
/// - `# vBool ( Bool )`
/// - `# vBytes ( CIntList )`
/// - `# vTuple ( CValList )`
pub fn format_cval(val: &CVal) -> String {
    match val {
        CVal::Field(f) => format!("# vField ( {} )", fr_to_decimal(*f)),
        CVal::Uint(n) => format!("# vUint ( {n} )"),
        CVal::Bool(b) => format!("# vBool ( {b} )"),
        CVal::Bytes(bs) => format!("# vBytes ( {} )", format_int_list(bs)),
        CVal::Tuple(elems) => format!("# vTuple ( {} )", format_val_list(elems)),
    }
}
