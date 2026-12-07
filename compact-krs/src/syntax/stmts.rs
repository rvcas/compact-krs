//! Compact statement syntax (`const`, `return`, `if`/`else`, blocks, assignments, expr stmts).

use k::KResult;

use crate::lexical::CompactId;
use crate::syntax::exprs::CompactExpr;
use crate::syntax::types::CompactType;

k::sorts! {
    CompactBlock: KResult;
    StmtSeq: KResult;
    CompactStmt: StmtSeq;
    NonIfStmt: CompactStmt;
    IfStmt: CompactStmt;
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
#[rustfmt::skip]
pub enum NonIfStmtSyntax {
    #[k::syntax("const {name} = {init} ;")]
    ConstInfer { name: CompactId, init: CompactExpr },
    #[k::syntax("const {name} : {ty} = {init} ;")]
    ConstTyped { name: CompactId, ty: CompactType, init: CompactExpr },
    #[k::syntax("return ;")]
    ReturnUnit(),
    #[k::syntax("return {val} ;")]
    ReturnVal { val: CompactExpr },
    #[k::syntax("{target} = {rhs} ;")]
    AssignStmt { target: CompactId, rhs: CompactExpr },
    #[k::syntax("{target} += {rhs} ;")]
    AddAssignStmt { target: CompactId, rhs: CompactExpr },
    #[k::syntax("{target} -= {rhs} ;")]
    SubAssignStmt { target: CompactId, rhs: CompactExpr },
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
