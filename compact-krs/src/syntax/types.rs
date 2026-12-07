//! Compact type syntax (M2.1 core slice):
//! `Field`, `Boolean`, `Uint<n>`, `Uint<m..n>`, `Bytes<n>`, `[]`, `[T1, ...]`, `Vector<n, T>`, `Counter`.

use k::KResult;

use crate::lexical::CompactNat;

k::sorts! {
    CompactTypeElems: KResult;
    CompactType: CompactTypeElems;
}

#[k::constructors(sort = CompactType, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactTypeSyntax {
    #[k::syntax("Field")]
    TyField(),
    #[k::syntax("Boolean")]
    TyBool(),
    #[k::syntax("Uint < {bits} >")]
    TyUintBits { bits: CompactNat },
    #[k::syntax("Uint < {lo} .. {hi} >")]
    TyUintRange { lo: CompactNat, hi: CompactNat },
    #[k::syntax("Bytes < {len} >")]
    TyBytes { len: CompactNat },
    #[k::syntax("Vector < {len} , {elem} >")]
    TyVector { len: CompactNat, elem: CompactType },
    #[k::syntax("[ ]")]
    TyUnit(),
    #[k::syntax("[ {elems} ]")]
    TyTuple { elems: CompactTypeElems },
    #[k::syntax("Counter")]
    TyCounter(),
}

#[k::constructors(sort = CompactTypeElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum CompactTypeElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: CompactType, tail: CompactTypeElems },
}
