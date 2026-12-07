//! Compact expression syntax with exact Compact operator precedence (from `compact-parser`).
//!
//! Uses a single `CompactExpr` sort with `#[k::bracket("(", ")")]` and an explicit
//! `#[k::precedence(...)]` hierarchy matching Compact's parser (lowest to highest):
//! ternary `?:` < `||` < `&&` < `==`/`!=` < `<`/`<=`/`>`/`>=` < `as Type` < `+`/`-` < `*` < `!`/`-` < postfix < primary.

use k::KResult;
use k::builtin::Bool;

use crate::lexical::{CompactId, CompactNat, CompactStr};
use crate::syntax::types::CompactType;

k::sorts! {
    ExprElems: KResult;
    #[k::bracket("(", ")")]
    CompactExpr: ExprElems;
    impl CompactExpr for Bool;
    ArgGroup: KResult;
}

#[k::constructors(sort = CompactExpr, result = k::KResult)]
#[k::precedence(
    (NatLit, StrLit, VarRef, TupleEmpty, TupleLit, AssertExpr, DiscloseExpr, DefaultExpr)
    > left (Index, MethodCall, Call)
    > right (Not, Neg)
    > left (Mul)
    > left (Add, Sub)
    > left (Cast)
    > left (Lt, Le, Gt, Ge)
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
    #[k::syntax("[ {elems} ]")]
    TupleLit { elems: ExprElems },
    #[k::syntax("assert ( {cond} , {msg} )")]
    AssertExpr { cond: CompactExpr, msg: CompactExpr },
    #[k::syntax("disclose ( {inner} )")]
    DiscloseExpr { inner: CompactExpr },
    #[k::syntax("default < {ty} >")]
    DefaultExpr { ty: CompactType },

    // Postfix
    #[k::syntax("{base} [ {index} ]")]
    Index { base: CompactExpr, index: CompactExpr },
    #[k::syntax("{base} . {method} {args}")]
    MethodCall { base: CompactExpr, method: CompactId, args: ArgGroup },
    #[k::syntax("{callee} {args}")]
    Call { callee: CompactId, args: ArgGroup },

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
    #[k::syntax("( {elems} )")]
    Args { elems: ExprElems },
}

#[k::constructors(sort = ExprElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum ExprElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: CompactExpr, tail: ExprElems },
}
