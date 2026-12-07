//! Compact expression syntax with exact Compact operator precedence (M2.2).
//!
//! Covers literals, tuples/vectors/Bytes with spread (`...`), struct literals
//! (named, positional, spread), field & enum access (`.field`), generic calls
//! (`f<T>(...)`), `pad(n, "...")`, `slice<k>(base, idx)`, `map(f, ...)`,
//! `fold(f, init, ...)` (with named circuits or inline arrow functions),
//! `assert`, `disclose`, `default<T>`, and all Compact operators.

use k::KResult;
use k::builtin::Bool;

use crate::lexical::{CompactId, CompactNat, CompactStr};
use crate::syntax::stmts::CompactBlock;
use crate::syntax::types::{CompactType, GenericArgList, TSize};

k::sorts! {
    StructArgElems: KResult;
    StructArg: StructArgElems;
    TupleArg: StructArg;

    #[k::bracket("(", ")")]
    CompactExpr: TupleArg;
    impl CompactExpr for Bool;

    ExprPairList: KResult;
    TupleArgPairList: KResult;
    ArgGroup: KResult;

    ArrowParamElems: KResult;
    ArrowParam: ArrowParamElems;
    ArrowParamGroup: KResult;
    FunExpr: KResult;
}

#[k::constructors(sort = TupleArg, result = k::KResult)]
#[rustfmt::skip]
pub enum TupleArgSyntax {
    #[k::syntax("... {expr}")]
    SpreadArg { expr: CompactExpr },
}

#[k::constructors(sort = TupleArgPairList, result = k::KResult)]
#[k::precedence((TapPair, TapCons))]
#[rustfmt::skip]
pub enum TupleArgPairListSyntax {
    #[k::syntax("{head} , {last}")]
    TapPair { head: TupleArg, last: TupleArg },
    #[k::syntax("{head} , {tail}")]
    TapCons { head: TupleArg, tail: TupleArgPairList },
}

#[k::constructors(sort = StructArg, result = k::KResult)]
#[rustfmt::skip]
pub enum StructArgSyntax {
    #[k::syntax("{name} : {val}")]
    SaNamed { name: CompactId, val: CompactExpr },
}

#[k::constructors(sort = StructArgElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum StructArgElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: StructArg, tail: StructArgElems },
}

#[k::constructors(sort = ArrowParam, result = k::KResult)]
#[rustfmt::skip]
pub enum ArrowParamSyntax {
    #[k::syntax("{name}")]
    ApUntyped { name: CompactId },
    #[k::syntax("{name} : {ty}")]
    ApTyped { name: CompactId, ty: CompactType },
}

#[k::constructors(sort = ArrowParamElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum ArrowParamElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: ArrowParam, tail: ArrowParamElems },
}

#[k::constructors(sort = ArrowParamGroup, result = k::KResult)]
#[rustfmt::skip]
pub enum ArrowParamGroupSyntax {
    #[k::syntax("( )")]
    EmptyArrowParams(),
    #[k::syntax("( {elems} )")]
    ArrowParams { elems: ArrowParamElems },
}

#[k::constructors(sort = FunExpr, result = k::KResult)]
#[rustfmt::skip]
pub enum FunExprSyntax {
    #[k::syntax("{name}")]
    FnRef { name: CompactId },
    #[k::syntax("{name} {gargs}")]
    FnGenericRef { name: CompactId, gargs: GenericArgList },
    #[k::syntax("{params} => {body}")]
    FnArrowExpr { params: ArrowParamGroup, body: CompactExpr },
    #[k::syntax("{params} : {ret} => {body}")]
    FnArrowTypedExpr { params: ArrowParamGroup, ret: CompactType, body: CompactExpr },
    #[k::syntax("{params} => {body}")]
    FnArrowBlock { params: ArrowParamGroup, body: CompactBlock },
    #[k::syntax("{params} : {ret} => {body}")]
    FnArrowTypedBlock { params: ArrowParamGroup, ret: CompactType, body: CompactBlock },
}

#[k::constructors(sort = CompactExpr, result = k::KResult)]
#[k::precedence(
    (
        NatLit, StrLit, VarRef,
        TupleEmpty, TupleOne, TupleMany,
        BytesEmpty, BytesOne, BytesMany,
        StructLitEmpty, StructLit,
        GenericStructLitEmpty, GenericStructLit,
        AssertExpr, DiscloseExpr, DefaultExpr,
        PadExpr, SliceExpr, MapOne, MapMany, FoldOne, FoldMany
    )
    > left (Index, FieldAccess, MethodCall, Call, GenericCall)
    > right (Not, Neg)
    > left (Mul)
    > left (Add, Sub)
    > left (Cast)
    > non_assoc (Lt, Le, Gt, Ge)
    > left (Eq, Neq)
    > left (And)
    > left (Or)
    > right (Ternary)
)]
#[rustfmt::skip]
pub enum CompactExprSyntax {
    // Primary
    #[k::syntax("{lit}")]
    NatLit { lit: CompactNat },
    #[k::syntax("{lit}")]
    StrLit { lit: CompactStr },
    #[k::syntax("{name}")]
    VarRef { name: CompactId },
    #[k::syntax("[ ]")]
    TupleEmpty(),
    #[k::syntax("[ {only} ]")]
    TupleOne { only: TupleArg },
    #[k::syntax("[ {elems} ]")]
    TupleMany { elems: TupleArgPairList },
    #[k::syntax("Bytes [ ]")]
    BytesEmpty(),
    #[k::syntax("Bytes [ {only} ]")]
    BytesOne { only: TupleArg },
    #[k::syntax("Bytes [ {elems} ]")]
    BytesMany { elems: TupleArgPairList },
    #[k::syntax("{name} {{ }}")]
    StructLitEmpty { name: CompactId },
    #[k::syntax("{name} {{ {fields} }}")]
    StructLit { name: CompactId, fields: StructArgElems },
    #[k::syntax("{name} {gargs} {{ }}")]
    GenericStructLitEmpty { name: CompactId, gargs: GenericArgList },
    #[k::syntax("{name} {gargs} {{ {fields} }}")]
    GenericStructLit { name: CompactId, gargs: GenericArgList, fields: StructArgElems },
    #[k::syntax("assert ( {cond} , {msg} )")]
    AssertExpr { cond: CompactExpr, msg: CompactExpr },
    #[k::syntax("disclose ( {inner} )")]
    DiscloseExpr { inner: CompactExpr },
    #[k::syntax("default < {ty} >")]
    DefaultExpr { ty: CompactType },
    #[k::syntax("pad ( {len} , {str_lit} )")]
    PadExpr { len: TSize, str_lit: CompactStr },
    #[k::syntax("slice < {len} > ( {base} , {start} )")]
    SliceExpr { len: TSize, base: CompactExpr, start: CompactExpr },
    #[k::syntax("map ( {func} , {vec} )")]
    MapOne { func: FunExpr, vec: CompactExpr },
    #[k::syntax("map ( {func} , {vecs} )")]
    MapMany { func: FunExpr, vecs: ExprPairList },
    #[k::syntax("fold ( {func} , {init} , {vec} )")]
    FoldOne { func: FunExpr, init: CompactExpr, vec: CompactExpr },
    #[k::syntax("fold ( {func} , {init} , {vecs} )")]
    FoldMany { func: FunExpr, init: CompactExpr, vecs: ExprPairList },

    // Postfix
    #[k::syntax("{base} [ {index} ]")]
    Index { base: CompactExpr, index: CompactExpr },
    #[k::syntax("{base} . {field}")]
    FieldAccess { base: CompactExpr, field: CompactId },
    #[k::syntax("{base} . {method} {args}")]
    MethodCall { base: CompactExpr, method: CompactId, args: ArgGroup },
    #[k::syntax("{callee} {args}")]
    Call { callee: CompactId, args: ArgGroup },
    #[k::syntax("{callee} {gargs} {args}")]
    GenericCall { callee: CompactId, gargs: GenericArgList, args: ArgGroup },

    // Unary
    #[k::syntax("! {operand}")]
    Not { operand: CompactExpr },
    #[k::syntax("- {operand}")]
    Neg { operand: CompactExpr },

    // Multiplicative & additive
    #[k::syntax("{lhs} * {rhs}")]
    Mul { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} + {rhs}")]
    Add { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} - {rhs}")]
    Sub { lhs: CompactExpr, rhs: CompactExpr },

    // Cast (tighter than `<`, looser than `+` — matching `compact-parser`)
    #[k::syntax("{expr} as {ty}")]
    Cast { expr: CompactExpr, ty: CompactType },

    // Relational & equality
    #[k::syntax("{lhs} < {rhs}")]
    Lt { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} <= {rhs}")]
    Le { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} > {rhs}")]
    Gt { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} >= {rhs}")]
    Ge { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} == {rhs}")]
    Eq { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} != {rhs}")]
    Neq { lhs: CompactExpr, rhs: CompactExpr },

    // Logical & ternary
    #[k::syntax("{lhs} && {rhs}")]
    And { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{lhs} || {rhs}")]
    Or { lhs: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{cond} ? {then_e} : {else_e}")]
    Ternary { cond: CompactExpr, then_e: CompactExpr, else_e: CompactExpr },
}

#[k::constructors(sort = ArgGroup, result = k::KResult)]
#[rustfmt::skip]
pub enum ArgGroupSyntax {
    #[k::syntax("( )")]
    EmptyArgs(),
    #[k::syntax("( {only} )")]
    OneArg { only: CompactExpr },
    #[k::syntax("( {elems} )")]
    ManyArgs { elems: ExprPairList },
}

#[k::constructors(sort = ExprPairList, result = k::KResult)]
#[k::precedence((EpPair, EpCons))]
#[rustfmt::skip]
pub enum ExprPairListSyntax {
    #[k::syntax("{head} , {last}")]
    EpPair { head: CompactExpr, last: CompactExpr },
    #[k::syntax("{head} , {tail}")]
    EpCons { head: CompactExpr, tail: ExprPairList },
}
