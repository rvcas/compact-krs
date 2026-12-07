//! Compact statement syntax (M2.2):
//! `const` (with identifier, tuple, and struct destructuring patterns),
//! `return`, `if`/`else`, `for (const x of lo..hi)` & `for (const x of vec)`,
//! blocks, ledger assignments (`=`, `+=`, `-=`), and expression statements.

use k::KResult;

use crate::lexical::CompactId;
use crate::syntax::exprs::CompactExpr;
use crate::syntax::types::{CompactType, TSize};

k::sorts! {
    CompactBlock: KResult;
    StmtSeq: KResult;
    CompactStmt: StmtSeq;
    NonIfStmt: CompactStmt;
    IfStmt: CompactStmt;

    PatElems: KResult;
    CompactPat: PatElems;

    StructPatElems: KResult;
    StructPatField: StructPatElems;
}

#[k::constructors(sort = CompactPat, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactPatSyntax {
    #[k::syntax("{name}")]
    PatId { name: CompactId },
    #[k::syntax("[ {elems} ]")]
    PatTuple { elems: PatElems },
    #[k::syntax("{{ {fields} }}")]
    PatStruct { fields: StructPatElems },
}

#[k::constructors(sort = PatElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum PatElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: CompactPat, tail: PatElems },
}

#[k::constructors(sort = StructPatField, result = k::KResult)]
#[rustfmt::skip]
pub enum StructPatFieldSyntax {
    #[k::syntax("{name}")]
    SpShort { name: CompactId },
    #[k::syntax("{name} : {pat}")]
    SpBind { name: CompactId, pat: CompactPat },
}

#[k::constructors(sort = StructPatElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum StructPatElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: StructPatField, tail: StructPatElems },
}

#[k::constructors(sort = CompactBlock, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactBlockSyntax {
    #[k::syntax("{{ }}")]
    EmptyBlock(),
    #[k::syntax("{{ {stmts} }}")]
    Block { stmts: StmtSeq },
}

#[k::constructors(sort = StmtSeq, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum StmtSeqSyntax {
    #[k::syntax("{head} {tail}")]
    Cons { head: CompactStmt, tail: StmtSeq },
}

#[k::constructors(sort = NonIfStmt, result = k::KResult)]
#[k::precedence((
    ConstInfer, ConstTyped, ReturnUnit, ReturnVal,
    AssignStmt, AddAssignStmt, SubAssignStmt,
    ForRangeStmt, ForEachStmt, ExprStmt, BlockStmt
))]
#[rustfmt::skip]
pub enum NonIfStmtSyntax {
    #[k::syntax("const {pat} = {init} ;")]
    ConstInfer { pat: CompactPat, init: CompactExpr },
    #[k::syntax("const {pat} : {ty} = {init} ;")]
    ConstTyped { pat: CompactPat, ty: CompactType, init: CompactExpr },
    #[k::syntax("return ;")]
    ReturnUnit(),
    #[k::syntax("return {val} ;")]
    ReturnVal { val: CompactExpr },
    #[k::syntax("{target} = {rhs} ;")]
    AssignStmt { target: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{target} += {rhs} ;")]
    AddAssignStmt { target: CompactExpr, rhs: CompactExpr },
    #[k::syntax("{target} -= {rhs} ;")]
    SubAssignStmt { target: CompactExpr, rhs: CompactExpr },
    #[k::syntax("for ( const {name} of {lo} .. {hi} ) {body}")]
    ForRangeStmt { name: CompactId, lo: TSize, hi: TSize, body: NonIfStmt },
    #[k::syntax("for ( const {name} of {iter} ) {body}")]
    ForEachStmt { name: CompactId, iter: CompactExpr, body: NonIfStmt },
    #[k::syntax("{expr} ;")]
    ExprStmt { expr: CompactExpr },
    #[k::syntax("{block}")]
    BlockStmt { block: CompactBlock },
}

#[k::constructors(sort = IfStmt, result = k::KResult)]
#[k::precedence((IfOnly, IfElse))]
#[rustfmt::skip]
pub enum IfStmtSyntax {
    #[k::syntax("if ( {cond} ) {then_s}")]
    IfOnly { cond: CompactExpr, then_s: NonIfStmt },
    #[k::syntax("if ( {cond} ) {then_s} else {else_s}")]
    IfElse { cond: CompactExpr, then_s: NonIfStmt, else_s: CompactStmt },
}
