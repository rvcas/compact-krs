//! Compact top-level declarations (M2.2):
//! `pragma`, `import` (with generic args, `prefix`, and `{ a, b as c } from`),
//! `export { ... }`, `module`, `struct`, `enum`, `type`, `new type`,
//! `ledger` (`export`, `sealed`), `constructor`, `witness`, and `circuit` (generic & plain).

use k::KResult;

use crate::lexical::{CompactId, CompactNat};
use crate::syntax::stmts::CompactBlock;
use crate::syntax::types::{CompactType, GenericArgList, GenericParamList};

k::sorts! {
    CompactProgram: KResult;
    DeclSeq: KResult;
    CompactDecl: DeclSeq;

    ParamElems: KResult;
    Param: ParamElems;
    ParamGroup: KResult;

    StructFieldDecl: KResult;
    StructFieldSemiList: KResult;
    StructFieldCommaList: KResult;
    StructBody: KResult;

    EnumVariantElems: KResult;
    IdListElems: KResult;
    impl IdListElems for CompactId;

    ImportItemElems: KResult;
    ImportItem: ImportItemElems;

    ModuleBody: KResult;

    #[k::bracket("(", ")")]
    VerExpr: KResult;
    VerAtom: VerExpr;
}

#[k::constructors(sort = CompactProgram, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactProgramSyntax {
    #[k::syntax("{decls}")]
    Program { decls: DeclSeq },
}

#[k::constructors(sort = DeclSeq, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum DeclSeqSyntax {
    #[k::syntax("{head} {tail}")]
    Cons { head: CompactDecl, tail: DeclSeq },
}

#[k::constructors(sort = StructFieldDecl, result = k::KResult)]
#[rustfmt::skip]
pub enum StructFieldDeclSyntax {
    #[k::syntax("{name} : {ty}")]
    SField { name: CompactId, ty: CompactType },
}

#[k::constructors(sort = StructFieldSemiList, result = k::KResult)]
#[k::precedence((SfSemiEnd, SfSemiPair, SfSemiCons))]
#[rustfmt::skip]
pub enum StructFieldSemiListSyntax {
    #[k::syntax("{head} ;")]
    SfSemiEnd { head: StructFieldDecl },
    #[k::syntax("{head} ; {tail}")]
    SfSemiCons { head: StructFieldDecl, tail: StructFieldSemiList },
    #[k::syntax("{head} ; {last}")]
    SfSemiPair { head: StructFieldDecl, last: StructFieldDecl },
}

#[k::constructors(sort = StructFieldCommaList, result = k::KResult)]
#[k::precedence((SfCommaEnd, SfCommaPair, SfCommaCons))]
#[rustfmt::skip]
pub enum StructFieldCommaListSyntax {
    #[k::syntax("{head} ,")]
    SfCommaEnd { head: StructFieldDecl },
    #[k::syntax("{head} , {tail}")]
    SfCommaCons { head: StructFieldDecl, tail: StructFieldCommaList },
    #[k::syntax("{head} , {last}")]
    SfCommaPair { head: StructFieldDecl, last: StructFieldDecl },
}

#[k::constructors(sort = StructBody, result = k::KResult)]
#[rustfmt::skip]
pub enum StructBodySyntax {
    #[k::syntax("{{ }}")]
    SbEmpty(),
    #[k::syntax("{{ {only} }}")]
    SbSingle { only: StructFieldDecl },
    #[k::syntax("{{ {fields} }}")]
    SbSemi { fields: StructFieldSemiList },
    #[k::syntax("{{ {fields} }}")]
    SbComma { fields: StructFieldCommaList },
}

#[k::constructors(sort = EnumVariantElems, result = k::KResult)]
#[k::precedence((EvSingle, EvTrailing, EvCons))]
#[rustfmt::skip]
pub enum EnumVariantElemsSyntax {
    #[k::syntax("{head}")]
    EvSingle { head: CompactId },
    #[k::syntax("{head} ,")]
    EvTrailing { head: CompactId },
    #[k::syntax("{head} , {tail}")]
    EvCons { head: CompactId, tail: EnumVariantElems },
}

#[k::constructors(sort = IdListElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum IdListElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: CompactId, tail: IdListElems },
}

#[k::constructors(sort = ImportItem, result = k::KResult)]
#[rustfmt::skip]
pub enum ImportItemSyntax {
    #[k::syntax("{name}")]
    ImpName { name: CompactId },
    #[k::syntax("{name} as {alias}")]
    ImpRename { name: CompactId, alias: CompactId },
}

#[k::constructors(sort = ImportItemElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum ImportItemElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: ImportItem, tail: ImportItemElems },
}

#[k::constructors(sort = ModuleBody, result = k::KResult)]
#[rustfmt::skip]
pub enum ModuleBodySyntax {
    #[k::syntax("{{ }}")]
    ModEmpty(),
    #[k::syntax("{{ {decls} }}")]
    ModDecls { decls: DeclSeq },
}

#[k::constructors(sort = CompactDecl, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactDeclSyntax {
    // Pragma
    #[k::syntax("pragma {name} {ver} ;")]
    PragmaDecl { name: CompactId, ver: VerExpr },

    // Imports
    #[k::syntax("import {name} ;")]
    ImportDecl { name: CompactId },
    #[k::syntax("import {name} {gargs} ;")]
    ImportGenericDecl { name: CompactId, gargs: GenericArgList },
    #[k::syntax("import {name} prefix {pfx} ;")]
    ImportPrefixDecl { name: CompactId, pfx: CompactId },
    #[k::syntax("import {name} {gargs} prefix {pfx} ;")]
    ImportGenericPrefixDecl { name: CompactId, gargs: GenericArgList, pfx: CompactId },
    #[k::syntax("import {{ {items} }} from {name} ;")]
    ImportSelectDecl { items: ImportItemElems, name: CompactId },
    #[k::syntax("import {{ {items} }} from {name} {gargs} ;")]
    ImportSelectGenericDecl { items: ImportItemElems, name: CompactId, gargs: GenericArgList },
    #[k::syntax("import {{ {items} }} from {name} prefix {pfx} ;")]
    ImportSelectPrefixDecl { items: ImportItemElems, name: CompactId, pfx: CompactId },
    #[k::syntax("import {{ {items} }} from {name} {gargs} prefix {pfx} ;")]
    ImportSelectGenericPrefixDecl {
        items: ImportItemElems,
        name: CompactId,
        gargs: GenericArgList,
        pfx: CompactId,
    },

    // Export list
    #[k::syntax("export {{ {names} }} ;")]
    ExportListDecl { names: IdListElems },
    #[k::syntax("export {{ {names} }}")]
    ExportListNoSemiDecl { names: IdListElems },

    // Modules
    #[k::syntax("module {name} {body}")]
    ModuleDecl { name: CompactId, body: ModuleBody },
    #[k::syntax("export module {name} {body}")]
    ExportModuleDecl { name: CompactId, body: ModuleBody },
    #[k::syntax("module {name} {gparams} {body}")]
    GenericModuleDecl { name: CompactId, gparams: GenericParamList, body: ModuleBody },
    #[k::syntax("export module {name} {gparams} {body}")]
    ExportGenericModuleDecl { name: CompactId, gparams: GenericParamList, body: ModuleBody },

    // Structs
    #[k::syntax("struct {name} {body}")]
    StructDecl { name: CompactId, body: StructBody },
    #[k::syntax("export struct {name} {body}")]
    ExportStructDecl { name: CompactId, body: StructBody },
    #[k::syntax("struct {name} {gparams} {body}")]
    GenericStructDecl { name: CompactId, gparams: GenericParamList, body: StructBody },
    #[k::syntax("export struct {name} {gparams} {body}")]
    ExportGenericStructDecl { name: CompactId, gparams: GenericParamList, body: StructBody },

    // Enums
    #[k::syntax("enum {name} {{ {variants} }}")]
    EnumDecl { name: CompactId, variants: EnumVariantElems },
    #[k::syntax("export enum {name} {{ {variants} }}")]
    ExportEnumDecl { name: CompactId, variants: EnumVariantElems },

    // Type aliases & nominal newtypes
    #[k::syntax("type {name} = {ty} ;")]
    TypeAliasDecl { name: CompactId, ty: CompactType },
    #[k::syntax("export type {name} = {ty} ;")]
    ExportTypeAliasDecl { name: CompactId, ty: CompactType },
    #[k::syntax("type {name} {gparams} = {ty} ;")]
    GenericTypeAliasDecl { name: CompactId, gparams: GenericParamList, ty: CompactType },
    #[k::syntax("export type {name} {gparams} = {ty} ;")]
    ExportGenericTypeAliasDecl { name: CompactId, gparams: GenericParamList, ty: CompactType },
    #[k::syntax("new type {name} = {ty} ;")]
    NewTypeDecl { name: CompactId, ty: CompactType },
    #[k::syntax("export new type {name} = {ty} ;")]
    ExportNewTypeDecl { name: CompactId, ty: CompactType },
    #[k::syntax("new type {name} {gparams} = {ty} ;")]
    GenericNewTypeDecl { name: CompactId, gparams: GenericParamList, ty: CompactType },
    #[k::syntax("export new type {name} {gparams} = {ty} ;")]
    ExportGenericNewTypeDecl { name: CompactId, gparams: GenericParamList, ty: CompactType },

    // Ledger fields
    #[k::syntax("ledger {name} : {ty} ;")]
    LedgerDecl { name: CompactId, ty: CompactType },
    #[k::syntax("export ledger {name} : {ty} ;")]
    ExportLedgerDecl { name: CompactId, ty: CompactType },
    #[k::syntax("sealed ledger {name} : {ty} ;")]
    SealedLedgerDecl { name: CompactId, ty: CompactType },
    #[k::syntax("export sealed ledger {name} : {ty} ;")]
    ExportSealedLedgerDecl { name: CompactId, ty: CompactType },

    // Constructor
    #[k::syntax("constructor {params} {body}")]
    ConstructorDecl { params: ParamGroup, body: CompactBlock },

    // Witnesses
    #[k::syntax("witness {name} {params} : {ret} ;")]
    WitnessDecl { name: CompactId, params: ParamGroup, ret: CompactType },
    #[k::syntax("export witness {name} {params} : {ret} ;")]
    ExportWitnessDecl { name: CompactId, params: ParamGroup, ret: CompactType },
    #[k::syntax("witness {name} {gparams} {params} : {ret} ;")]
    GenericWitnessDecl { name: CompactId, gparams: GenericParamList, params: ParamGroup, ret: CompactType },
    #[k::syntax("export witness {name} {gparams} {params} : {ret} ;")]
    ExportGenericWitnessDecl { name: CompactId, gparams: GenericParamList, params: ParamGroup, ret: CompactType },

    // Circuits
    #[k::syntax("circuit {name} {params} : {ret} {body}")]
    CircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
    #[k::syntax("pure circuit {name} {params} : {ret} {body}")]
    PureCircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
    #[k::syntax("export circuit {name} {params} : {ret} {body}")]
    ExportCircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
    #[k::syntax("export pure circuit {name} {params} : {ret} {body}")]
    ExportPureCircuitDecl { name: CompactId, params: ParamGroup, ret: CompactType, body: CompactBlock },
    #[k::syntax("circuit {name} {gparams} {params} : {ret} {body}")]
    GenericCircuitDecl {
        name: CompactId,
        gparams: GenericParamList,
        params: ParamGroup,
        ret: CompactType,
        body: CompactBlock,
    },
    #[k::syntax("pure circuit {name} {gparams} {params} : {ret} {body}")]
    PureGenericCircuitDecl {
        name: CompactId,
        gparams: GenericParamList,
        params: ParamGroup,
        ret: CompactType,
        body: CompactBlock,
    },
    #[k::syntax("export circuit {name} {gparams} {params} : {ret} {body}")]
    ExportGenericCircuitDecl {
        name: CompactId,
        gparams: GenericParamList,
        params: ParamGroup,
        ret: CompactType,
        body: CompactBlock,
    },
    #[k::syntax("export pure circuit {name} {gparams} {params} : {ret} {body}")]
    ExportPureGenericCircuitDecl {
        name: CompactId,
        gparams: GenericParamList,
        params: ParamGroup,
        ret: CompactType,
        body: CompactBlock,
    },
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
