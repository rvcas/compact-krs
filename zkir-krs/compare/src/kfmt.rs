//! Formats `midnight-zkir` outputs in the exact K concrete syntax of `zkir-krs`
//! cells (`<pis>` as `IntList`, `<piskips>` as `SkipList`).

use midnight_transient_crypto::curve::Fr;

/// Convert a BLS12-381 `Fr` element into its canonical decimal integer string (`0 <= x < r`).
pub fn fr_to_decimal(f: &Fr) -> String {
    let le = f.as_le_bytes();
    // Convert little-endian bytes to decimal via repeated multiply-add in base 10^9.
    let mut limbs: Vec<u32> = vec![0];
    for &byte in le.iter().rev() {
        let mut carry = byte as u64;
        for limb in limbs.iter_mut() {
            let cur = (*limb as u64) * 256 + carry;
            *limb = (cur % 1_000_000_000) as u32;
            carry = cur / 1_000_000_000;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
    }
    while limbs.len() > 1 && *limbs.last().unwrap() == 0 {
        limbs.pop();
    }
    let mut out = limbs.last().unwrap().to_string();
    for limb in limbs.iter().rev().skip(1) {
        out.push_str(&format!("{limb:09}"));
    }
    out
}

pub fn format_int_list(vals: &[Fr]) -> String {
    let mut out = ". IntList".to_owned();
    for v in vals.iter().rev() {
        out = format!("# icons ( {} , {} )", fr_to_decimal(v), out);
    }
    out
}

pub fn format_skip_list(skips: &[Option<usize>]) -> String {
    let mut out = ". SkipList".to_owned();
    for s in skips.iter().rev() {
        let item = match s {
            None => "# skipNone".to_owned(),
            Some(n) => format!("# skipSome ( {n} )"),
        };
        out = format!("# scons ( {item} , {out} )");
    }
    out
}
