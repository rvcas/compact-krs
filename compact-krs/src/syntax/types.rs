//! Compact type & generic syntax (M2.2):
//! `Field`, `Boolean`, `Uint<n>`, `Uint<m..n>`, `Bytes<n>`, `Opaque<"str">`,
//! `Vector<n, T>`, `[]`, `[T1, ...]`, named & generic type references (`Point`,
//! `Pair<Field, Uint<8>>`, `Maybe<T>`, `Either<A, B>`, `Counter`, `Set<T>`,
//! `List<T>`, `Map<K, V>`, `MerkleTree<n, T>`, `HistoricMerkleTree<n, T>`),
//! plus `<#N, T>` generic parameter lists and `<3, Field>` generic argument lists.

use k::KResult;

use crate::lexical::{CompactId, CompactNat, CompactStr};

k::sorts! {
    TSize: KResult;

    GenericParamElems: KResult;
    GenericParam: GenericParamElems;
    GenericParamList: KResult;

    GenericArgElems: KResult;
    GenericArg: GenericArgElems;
    GenericArgList: KResult;

    CompactTypeElems: KResult;
    CompactType: CompactTypeElems;
}

#[k::constructors(sort = TSize, result = k::KResult)]
#[rustfmt::skip]
pub enum TSizeSyntax {
    #[k::syntax("{lit}")]
    SzNat { lit: CompactNat },
    #[k::syntax("{name}")]
    SzId { name: CompactId },
}

#[k::constructors(sort = GenericParam, result = k::KResult)]
#[rustfmt::skip]
pub enum GenericParamSyntax {
    #[k::syntax("# {name}")]
    GpNat { name: CompactId },
    #[k::syntax("{name}")]
    GpType { name: CompactId },
}

#[k::constructors(sort = GenericParamElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum GenericParamElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: GenericParam, tail: GenericParamElems },
}

#[k::constructors(sort = GenericParamList, result = k::KResult)]
#[rustfmt::skip]
pub enum GenericParamListSyntax {
    #[k::syntax("< {elems} >")]
    GParams { elems: GenericParamElems },
}

#[k::constructors(sort = GenericArg, result = k::KResult)]
#[rustfmt::skip]
pub enum GenericArgSyntax {
    #[k::syntax("{lit}")]
    GaNat { lit: CompactNat },
    #[k::syntax("{ty}")]
    GaType { ty: CompactType },
}

#[k::constructors(sort = GenericArgElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum GenericArgElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: GenericArg, tail: GenericArgElems },
}

#[k::constructors(sort = GenericArgList, result = k::KResult)]
#[rustfmt::skip]
pub enum GenericArgListSyntax {
    #[k::syntax("< {elems} >")]
    GArgs { elems: GenericArgElems },
}

#[k::constructors(sort = CompactType, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactTypeSyntax {
    #[k::syntax("Field")]
    TyField(),
    #[k::syntax("Boolean")]
    TyBool(),
    #[k::syntax("Uint < {bits} >")]
    TyUintBits { bits: TSize },
    #[k::syntax("Uint < {lo} .. {hi} >")]
    TyUintRange { lo: TSize, hi: TSize },
    #[k::syntax("Bytes < {len} >")]
    TyBytes { len: TSize },
    #[k::syntax("Opaque < {ts_type} >")]
    TyOpaque { ts_type: CompactStr },
    #[k::syntax("Vector < {len} , {elem} >")]
    TyVector { len: TSize, elem: CompactType },
    #[k::syntax("[ ]")]
    TyUnit(),
    #[k::syntax("[ {elems} ]")]
    TyTuple { elems: CompactTypeElems },
    #[k::syntax("{name}")]
    TyNamed { name: CompactId },
    #[k::syntax("{name} {args}")]
    TyApp { name: CompactId, args: GenericArgList },
}

#[k::constructors(sort = CompactTypeElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum CompactTypeElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: CompactType, tail: CompactTypeElems },
}
