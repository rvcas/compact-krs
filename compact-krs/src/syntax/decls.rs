//! Compact top-level declarations: `pragma`, `import`, `ledger`, `witness`, `circuit`.

use k::KResult;

use crate::lexical::{CompactId, CompactNat};
use crate::syntax::stmts::CompactBlock;
use crate::syntax::types::CompactType;

k::sorts! {
    CompactProgram: KResult;
    DeclSeq: CompactProgram;
    CompactDecl: DeclSeq;

    ParamElems: KResult;
    Param: ParamElems;
    ParamGroup: KResult;

    #[k::bracket("(", ")")]
    VerExpr: KResult;
    VerAtom: VerExpr;
}

#[k::constructors(sort = DeclSeq, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum DeclSeqSyntax {
    #[k::syntax("{head} {tail}")]
    Cons { head: CompactDecl, tail: DeclSeq },
}

#[k::constructors(sort = CompactDecl, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactDeclSyntax {
    #[k::syntax("pragma {name} {ver} ;")]
    PragmaDecl { name: CompactId, ver: VerExpr },
    #[k::syntax("import {name} ;")]
    ImportDecl { name: CompactId },

    #[k::syntax("ledger {name} : {ty} ;")]
    LedgerDecl { name: CompactId, ty: CompactType },
    #[k::syntax("export ledger {name} : {ty} ;")]
    ExportLedgerDecl { name: CompactId, ty: CompactType },

    #[k::syntax("witness {name} {params} : {ret} ;")]
    WitnessDecl { name: CompactId, params: ParamGroup, ret: CompactType },
    #[k::syntax("export witness {name} {params} : {ret} ;")]
    ExportWitnessDecl { name: CompactId, params: ParamGroup, ret: CompactType },

    #[k::syntax("circuit {name} {params} : {ret} {body}")]
    CircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
    #[k::syntax("pure circuit {name} {params} : {ret} {body}")]
    PureCircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
    #[k::syntax("export circuit {name} {params} : {ret} {body}")]
    ExportCircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
    #[k::syntax("export pure circuit {name} {params} : {ret} {body}")]
    ExportPureCircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
}

#[k::constructors(sort = Param, result = k::KResult)]
#[rustfmt::skip]
pub enum ParamSyntax {
    #[k::syntax("{name} : {ty}")]
    ParamDecl { name: CompactId, ty: CompactType },
}

#[k::constructors(sort = ParamGroup, result = k::KResult)]
#[rustfmt::skip]
pub enum ParamGroupSyntax {
    #[k::syntax("( )")]
    EmptyParams(),
    #[k::syntax("( {elems} )")]
    Params { elems: ParamElems },
}

#[k::constructors(sort = ParamElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum ParamElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: Param, tail: ParamElems },
}

#[k::constructors(sort = VerExpr, result = k::KResult)]
#[k::precedence(
    (VerNot, VerLt, VerLe, VerGt, VerGe)
    > left (VerAnd)
    > left (VerOr)
)]
#[rustfmt::skip]
pub enum VerExprSyntax {
    #[k::syntax("! {atom}")]
    VerNot { atom: VerAtom },
    #[k::syntax("< {atom}")]
    VerLt { atom: VerAtom },
    #[k::syntax("<= {atom}")]
    VerLe { atom: VerAtom },
    #[k::syntax("> {atom}")]
    VerGt { atom: VerAtom },
    #[k::syntax(">= {atom}")]
    VerGe { atom: VerAtom },
    #[k::syntax("{lhs} && {rhs}")]
    VerAnd { lhs: VerExpr, rhs: VerExpr },
    #[k::syntax("{lhs} || {rhs}")]
    VerOr { lhs: VerExpr, rhs: VerExpr },
}

#[k::constructors(sort = VerAtom, result = k::KResult)]
#[rustfmt::skip]
pub enum VerAtomSyntax {
    #[k::syntax("{major}")]
    Ver1 { major: CompactNat },
    #[k::syntax("{major} . {minor}")]
    Ver2 { major: CompactNat, minor: CompactNat },
    #[k::syntax("{major} . {minor} . {patch}")]
    Ver3 { major: CompactNat, minor: CompactNat, patch: CompactNat },
}
