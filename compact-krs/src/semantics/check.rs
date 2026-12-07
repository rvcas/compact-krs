//! Declaration collection, static typechecking, recursion rejection, and purity analysis
//! for Midnight Compact (M2.1 core slice).

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::values::{
    CType, CTypeCtor, CTypeListCtor, CanCast, CheckPragma, ErrOrOk, ErrOrOkCtor,
    FrPrime, IdToStr, IntListLen, IsSubType, JoinTypes, MaxUintVal, ParseNat, ParseStrBytes,
    ResolveType, ResolveValueType, TypeListGet, TypeOrErr, TypeOrErrCtor,
};
use crate::syntax::decls::{
    CompactDecl, CompactProgram, DeclSeq, Param, ParamElems, ParamGroup,
};
use crate::syntax::exprs::{ArgGroup, CompactExpr, ExprElems};
use crate::syntax::stmts::{CompactBlock, CompactStmt, StmtSeq};

k::sorts! {
    // Parameter list `(name, type)` pairs.
    ParamSigList: KResult;
    ParamSigListOrErr: KResult;

    // Strongly-typed declaration environments (zero `assumed` map casts, easy iteration).
    LedgerEnv: KResult;
    WitnessEnv: KResult;
    CircuitEnv: KResult;
    DeclTable: KResult;
    DeclTableOrErr: KResult;

    // Lookup results.
    OptType: KResult;
    OptWitness: KResult;
    OptCircuit: KResult;

    // Scoped typing environment + current-block duplicate tracking.
    TyEnv: KResult;
    NameList: KResult;
    StmtCheckRes: KResult;
    ExprCheckRes: KResult;
    TypeListCheckRes: KResult;

    // Purity & recursion check state.
    EffectPair: KResult;
}

#[k::constructors(sort = ParamSigList, result = k::KResult, internal)]
pub enum ParamSigListCtor {
    #[k::syntax("#psNil")]
    PsNil(),
    #[k::syntax("#psCons ( {name} , {ty} , {tail} )")]
    PsCons { name: String, ty: CType, tail: ParamSigList },
}

#[k::constructors(sort = ParamSigListOrErr, result = k::KResult, internal)]
pub enum ParamSigListOrErrCtor {
    #[k::syntax("#okPs ( {ps} )")]
    OkPs { ps: ParamSigList },
    #[k::syntax("#errPs ( {msg} )")]
    ErrPs { msg: String },
}

#[k::constructors(sort = LedgerEnv, result = k::KResult, internal)]
pub enum LedgerEnvCtor {
    #[k::syntax("#ledNil")]
    LedNil(),
    #[k::syntax("#ledCons ( {name} , {ty} , {tail} )")]
    LedCons { name: String, ty: CType, tail: LedgerEnv },
}

#[k::constructors(sort = WitnessEnv, result = k::KResult, internal)]
pub enum WitnessEnvCtor {
    #[k::syntax("#witNil")]
    WitNil(),
    #[k::syntax("#witCons ( {name} , {params} , {ret} , {tail} )")]
    WitCons { name: String, params: ParamSigList, ret: CType, tail: WitnessEnv },
}

#[k::constructors(sort = CircuitEnv, result = k::KResult, internal)]
pub enum CircuitEnvCtor {
    #[k::syntax("#cirNil")]
    CirNil(),
    #[k::syntax("#cirCons ( {name} , {exported} , {pure} , {params} , {ret} , {body} , {tail} )")]
    CirCons {
        name: String,
        exported: Bool,
        pure: Bool,
        params: ParamSigList,
        ret: CType,
        body: CompactBlock,
        tail: CircuitEnv,
    },
}

#[k::constructors(sort = DeclTable, result = k::KResult, internal)]
pub enum DeclTableCtor {
    #[k::syntax("#decls ( {ledgers} , {witnesses} , {circuits} )")]
    Decls { ledgers: LedgerEnv, witnesses: WitnessEnv, circuits: CircuitEnv },
}

#[k::constructors(sort = DeclTableOrErr, result = k::KResult, internal)]
pub enum DeclTableOrErrCtor {
    #[k::syntax("#okDecls ( {tbl} )")]
    OkDecls { tbl: DeclTable },
    #[k::syntax("#errDecls ( {msg} )")]
    ErrDecls { msg: String },
}

#[k::constructors(sort = OptType, result = k::KResult, internal)]
pub enum OptTypeCtor {
    #[k::syntax("#noTy")]
    NoTy(),
    #[k::syntax("#someTy ( {ty} )")]
    SomeTy { ty: CType },
}

#[k::constructors(sort = OptWitness, result = k::KResult, internal)]
pub enum OptWitnessCtor {
    #[k::syntax("#noWit")]
    NoWit(),
    #[k::syntax("#someWit ( {params} , {ret} )")]
    SomeWit { params: ParamSigList, ret: CType },
}

#[k::constructors(sort = OptCircuit, result = k::KResult, internal)]
pub enum OptCircuitCtor {
    #[k::syntax("#noCir")]
    NoCir(),
    #[k::syntax("#someCir ( {exported} , {pure} , {params} , {ret} , {body} )")]
    SomeCir { exported: Bool, pure: Bool, params: ParamSigList, ret: CType, body: CompactBlock },
}

#[k::constructors(sort = TyEnv, result = k::KResult, internal)]
pub enum TyEnvCtor {
    #[k::syntax("#tenvNil")]
    TEnvNil(),
    #[k::syntax("#tenvCons ( {name} , {ty} , {tail} )")]
    TEnvCons { name: String, ty: CType, tail: TyEnv },
}

#[k::constructors(sort = NameList, result = k::KResult, internal)]
pub enum NameListCtor {
    #[k::syntax("#nmNil")]
    NmNil(),
    #[k::syntax("#nmCons ( {head} , {tail} )")]
    NmCons { head: String, tail: NameList },
}

/// Statement checking result: updated `(TyEnv, block-local NameList, returns: Bool)` or error.
#[k::constructors(sort = StmtCheckRes, result = k::KResult, internal)]
pub enum StmtCheckResCtor {
    #[k::syntax("#scOk ( {env} , {locals} , {returned} )")]
    ScOk { env: TyEnv, locals: NameList, returned: Bool },
    #[k::syntax("#scErr ( {msg} )")]
    ScErr { msg: String },
}

/// Expression checking result: `(CType, isIntLit: Bool, intLitVal: Int)` or error.
#[k::constructors(sort = ExprCheckRes, result = k::KResult, internal)]
pub enum ExprCheckResCtor {
    #[k::syntax("#ecOk ( {ty} , {is_lit} , {lit_val} )")]
    EcOk { ty: CType, is_lit: Bool, lit_val: Int },
    #[k::syntax("#ecErr ( {msg} )")]
    EcErr { msg: String },
}

#[k::constructors(sort = EffectPair, result = k::KResult, internal)]
pub enum EffectPairCtor {
    #[k::syntax("#eff ( {touches_ledger} , {calls_witness} )")]
    Eff { touches_ledger: Bool, calls_witness: Bool },
}

// ============================================================================
// Environment lookups
// ============================================================================

#[k::function(total, internal)]
pub fn NameInList(name: Term<String>, xs: Term<NameList>) -> Term<Bool>;

k::equations! {
    for NameInList;
    use NameListCtor::*;
    nil_empty: (_, NmNil()) => false;
    nil_cons: (n, NmCons(h, t)) => NameInListStep(n, h, t);
}

#[k::function(total, internal)]
pub fn NameInListStep(n: Term<String>, h: Term<String>, t: Term<NameList>) -> Term<Bool> {
    if n.eq::<String>(h) {
        true
    } else {
        NameInList(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupLedger(name: Term<String>, env: Term<LedgerEnv>) -> Term<OptType>;

k::equations! {
    for LookupLedger;
    use LedgerEnvCtor::*;
    use OptTypeCtor::*;
    ll_nil: (_, LedNil()) => NoTy();
    ll_cons: (n, LedCons(k, ty, t)) => LookupLedgerStep(n, k, ty, t);
}

#[k::function(total, internal)]
pub fn LookupLedgerStep(
    n: Term<String>,
    k: Term<String>,
    ty: Term<CType>,
    t: Term<LedgerEnv>,
) -> Term<OptType> {
    if n.eq::<String>(k) {
        OptTypeCtor::SomeTy(ty)
    } else {
        LookupLedger(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupWitness(name: Term<String>, env: Term<WitnessEnv>) -> Term<OptWitness>;

k::equations! {
    for LookupWitness;
    use WitnessEnvCtor::*;
    use OptWitnessCtor::*;
    lw_nil: (_, WitNil()) => NoWit();
    lw_cons: (n, WitCons(k, ps, r, t)) => LookupWitnessStep(n, k, ps, r, t);
}

#[k::function(total, internal)]
pub fn LookupWitnessStep(
    n: Term<String>,
    k: Term<String>,
    ps: Term<ParamSigList>,
    r: Term<CType>,
    t: Term<WitnessEnv>,
) -> Term<OptWitness> {
    if n.eq::<String>(k) {
        OptWitnessCtor::SomeWit(ps, r)
    } else {
        LookupWitness(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupCircuit(name: Term<String>, env: Term<CircuitEnv>) -> Term<OptCircuit>;

k::equations! {
    for LookupCircuit;
    use CircuitEnvCtor::*;
    use OptCircuitCtor::*;
    lc_nil: (_, CirNil()) => NoCir();
    lc_cons: (n, CirCons(k, e, p, ps, r, b, t)) => LookupCircuitStep(n, k, e, p, ps, r, b, t);
}

#[k::function(total, internal)]
pub fn LookupCircuitStep(
    n: Term<String>,
    k: Term<String>,
    e: Term<Bool>,
    p: Term<Bool>,
    ps: Term<ParamSigList>,
    r: Term<CType>,
    b: Term<CompactBlock>,
    t: Term<CircuitEnv>,
) -> Term<OptCircuit> {
    if n.eq::<String>(k) {
        OptCircuitCtor::SomeCir(e, p, ps, r, b)
    } else {
        LookupCircuit(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupTyEnv(name: Term<String>, env: Term<TyEnv>) -> Term<OptType>;

k::equations! {
    for LookupTyEnv;
    use TyEnvCtor::*;
    use OptTypeCtor::*;
    lte_nil: (_, TEnvNil()) => NoTy();
    lte_cons: (n, TEnvCons(k, ty, t)) => LookupTyEnvStep(n, k, ty, t);
}

#[k::function(total, internal)]
pub fn LookupTyEnvStep(
    n: Term<String>,
    k: Term<String>,
    ty: Term<CType>,
    t: Term<TyEnv>,
) -> Term<OptType> {
    if n.eq::<String>(k) {
        OptTypeCtor::SomeTy(ty)
    } else {
        LookupTyEnv(n, t)
    }
}

#[k::function(total, internal)]
pub fn IsOptTypeSome(o: Term<OptType>) -> Term<Bool>;

k::equations! {
    for IsOptTypeSome;
    use OptTypeCtor::*;
    iots_no: NoTy() => false;
    iots_some: SomeTy(_) => true;
}

#[k::function(total, internal)]
pub fn IsOptWitSome(o: Term<OptWitness>) -> Term<Bool>;

k::equations! {
    for IsOptWitSome;
    use OptWitnessCtor::*;
    iows_no: NoWit() => false;
    iows_some: SomeWit(_, _) => true;
}

#[k::function(total, internal)]
pub fn IsOptCirSome(o: Term<OptCircuit>) -> Term<Bool>;

k::equations! {
    for IsOptCirSome;
    use OptCircuitCtor::*;
    iocs_no: NoCir() => false;
    iocs_some: SomeCir(_, _, _, _, _) => true;
}

#[k::function(total, internal)]
pub fn ParamSigLen(ps: Term<ParamSigList>) -> Term<Int>;

k::equations! {
    for ParamSigLen;
    use ParamSigListCtor::*;
    psl_nil: PsNil() => 0;
    psl_cons: PsCons(_, _, t) => 1 + ParamSigLen(t);
}

#[k::function(total, internal)]
pub fn ParamSigHasName(name: Term<String>, ps: Term<ParamSigList>) -> Term<Bool>;

k::equations! {
    for ParamSigHasName;
    use ParamSigListCtor::*;
    pshn_nil: (_, PsNil()) => false;
    pshn_cons: (n, PsCons(k, _, t)) => ParamSigHasNameStep(n, k, t);
}

#[k::function(total, internal)]
pub fn ParamSigHasNameStep(
    n: Term<String>,
    k: Term<String>,
    t: Term<ParamSigList>,
) -> Term<Bool> {
    if n.eq::<String>(k) {
        true
    } else {
        ParamSigHasName(n, t)
    }
}

#[k::function(total, internal)]
pub fn ParamsToTyEnv(ps: Term<ParamSigList>) -> Term<TyEnv>;

k::equations! {
    for ParamsToTyEnv;
    use ParamSigListCtor::*;
    use TyEnvCtor::*;
    ptte_nil: PsNil() => TEnvNil();
    ptte_cons: PsCons(n, ty, t) => TEnvCons(n, ty, ParamsToTyEnv(t));
}

#[k::function(total, internal)]
pub fn ParamsToNameList(ps: Term<ParamSigList>) -> Term<NameList>;

k::equations! {
    for ParamsToNameList;
    use ParamSigListCtor::*;
    use NameListCtor::*;
    ptnl_nil: PsNil() => NmNil();
    ptnl_cons: PsCons(n, _, t) => NmCons(n, ParamsToNameList(t));
}

// ============================================================================
// Phase 1: Declaration collection & pragma/import checking
// ============================================================================

#[k::function(total, internal)]
pub fn CollectProgram(prog: Term<CompactProgram>) -> Term<DeclTableOrErr> {
    CollectDeclSeq(
        prog,
        DeclTableCtor::Decls(
            LedgerEnvCtor::LedNil(),
            WitnessEnvCtor::WitNil(),
            CircuitEnvCtor::CirNil(),
        ),
    )
}

#[k::function(total, internal)]
pub fn CollectDeclSeq(ds: Term<DeclSeq>, acc: Term<DeclTable>) -> Term<DeclTableOrErr>;

k::equations! {
    for CollectDeclSeq;
    use crate::syntax::decls::DeclSeqSyntax::*;
    cds_cons: (Cons(h, t), acc) => CollectDeclThen(CollectDecl(h, acc), t);
    #[k::equation(owise)]
    cds_single: (d, acc) => CollectDecl(d, acc);
}

#[k::function(total, internal)]
pub fn CollectDeclThen(res: Term<DeclTableOrErr>, rest: Term<DeclSeq>) -> Term<DeclTableOrErr>;

k::equations! {
    for CollectDeclThen;
    use DeclTableOrErrCtor::*;
    cdt_err: (ErrDecls(msg), _) => ErrDecls(msg);
    cdt_ok: (OkDecls(tbl), rest) => CollectDeclSeq(rest, tbl);
}

#[k::function(total, internal)]
pub fn CollectDecl(d: Term<CompactDecl>, acc: Term<DeclTable>) -> Term<DeclTableOrErr>;

k::equations! {
    for CollectDecl;
    use crate::syntax::decls::CompactDeclSyntax::*;

    cd_pragma: (PragmaDecl(name, ver), acc) => ApplyPragmaCheck(CheckPragma(name, ver), acc);
    cd_import: (ImportDecl(name), acc) => CheckImport(IdToStr(name), acc);
    cd_led: (LedgerDecl(name, ty), acc) => AddLedgerDecl(IdToStr(name), ResolveType(ty), acc);
    cd_eled: (ExportLedgerDecl(name, ty), acc) => AddLedgerDecl(IdToStr(name), ResolveType(ty), acc);
    cd_wit: (WitnessDecl(name, ps, ret), acc) =>
        AddWitnessDecl(IdToStr(name), ResolveParams(ps), ResolveValueType(ret), acc);
    cd_ewit: (ExportWitnessDecl(name, ps, ret), acc) =>
        AddWitnessDecl(IdToStr(name), ResolveParams(ps), ResolveValueType(ret), acc);
    cd_cir: (CircuitDecl(name, ps, ret, body), acc) =>
        AddCircuitDecl(IdToStr(name), false, false, ResolveParams(ps), ResolveValueType(ret), body, acc);
    cd_pcir: (PureCircuitDecl(name, ps, ret, body), acc) =>
        AddCircuitDecl(IdToStr(name), false, true, ResolveParams(ps), ResolveValueType(ret), body, acc);
    cd_ecir: (ExportCircuitDecl(name, ps, ret, body), acc) =>
        AddCircuitDecl(IdToStr(name), true, false, ResolveParams(ps), ResolveValueType(ret), body, acc);
    cd_epcir: (ExportPureCircuitDecl(name, ps, ret, body), acc) =>
        AddCircuitDecl(IdToStr(name), true, true, ResolveParams(ps), ResolveValueType(ret), body, acc);
}

#[k::function(total, internal)]
pub fn ApplyPragmaCheck(res: Term<ErrOrOk>, acc: Term<DeclTable>) -> Term<DeclTableOrErr>;

k::equations! {
    for ApplyPragmaCheck;
    use ErrOrOkCtor::*;
    use DeclTableOrErrCtor::*;
    apc_ok: (OkUnit(), acc) => OkDecls(acc);
    apc_err: (ErrMsg(msg), _) => ErrDecls(msg);
}

#[k::function(total, internal)]
pub fn CheckImport(name: Term<String>, acc: Term<DeclTable>) -> Term<DeclTableOrErr> {
    if name.eq::<String>("CompactStandardLibrary") {
        DeclTableOrErrCtor::OkDecls(acc)
    } else {
        DeclTableOrErrCtor::ErrDecls("unknown module import")
    }
}

#[k::function(total, internal)]
pub fn AddLedgerDecl(
    name: Term<String>,
    ty: Term<TypeOrErr>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddLedgerDecl;
    use TypeOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;

    ald_err: (_, ErrTy(msg), _) => ErrDecls(msg);
    ald_ok: (name, OkTy(t), Decls(leds, wits, cirs)) =>
        AddLedgerDeclCheck(name, t, leds, wits, cirs);
}

#[k::function(total, internal)]
pub fn AddLedgerDeclCheck(
    name: Term<String>,
    t: Term<CType>,
    leds: Term<LedgerEnv>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
) -> Term<DeclTableOrErr> {
    if IsOptTypeSome(LookupLedger(name, leds)) {
        DeclTableOrErrCtor::ErrDecls("duplicate ledger declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            LedgerEnvCtor::LedCons(name, t, leds),
            wits,
            cirs,
        ))
    }
}

#[k::function(total, internal)]
pub fn ResolveParams(ps: Term<ParamGroup>) -> Term<ParamSigListOrErr>;

k::equations! {
    for ResolveParams;
    use crate::syntax::decls::ParamGroupSyntax::*;
    use ParamSigListCtor::*;
    use ParamSigListOrErrCtor::*;

    rp_empty: EmptyParams() => OkPs(PsNil());
    rp_nonempty: Params(es) => ResolveParamElems(es);
}

#[k::function(total, internal)]
pub fn ResolveParamElems(es: Term<ParamElems>) -> Term<ParamSigListOrErr>;

k::equations! {
    for ResolveParamElems;
    use crate::syntax::decls::ParamElemsSyntax::*;
    use ParamSigListCtor::*;
    use ParamSigListOrErrCtor::*;

    rpe_cons: Cons(p, t) => ConsParamSig(p, ResolveParamElems(t));
    #[k::equation(owise)]
    rpe_single: p => ConsParamSig(p, OkPs(PsNil()));
}

#[k::function(total, internal)]
pub fn ConsParamSig(p: Term<Param>, rest: Term<ParamSigListOrErr>) -> Term<ParamSigListOrErr>;

k::equations! {
    for ConsParamSig;
    use crate::syntax::decls::ParamSyntax::*;
    use ParamSigListOrErrCtor::*;

    cps_err: (_, ErrPs(msg)) => ErrPs(msg);
    cps_ok: (ParamDecl(name, ty), OkPs(tail)) =>
        ConsParamSigResolved(IdToStr(name), ResolveValueType(ty), tail);
}

#[k::function(total, internal)]
pub fn ConsParamSigResolved(
    name: Term<String>,
    ty: Term<TypeOrErr>,
    tail: Term<ParamSigList>,
) -> Term<ParamSigListOrErr>;

k::equations! {
    for ConsParamSigResolved;
    use TypeOrErrCtor::*;
    use ParamSigListOrErrCtor::*;

    cpsr_err: (_, ErrTy(msg), _) => ErrPs(msg);
    cpsr_ok: (name, OkTy(t), tail) => ConsParamSigCheckDup(name, t, tail);
}

#[k::function(total, internal)]
pub fn ConsParamSigCheckDup(
    name: Term<String>,
    t: Term<CType>,
    tail: Term<ParamSigList>,
) -> Term<ParamSigListOrErr> {
    if ParamSigHasName(name, tail) {
        ParamSigListOrErrCtor::ErrPs("duplicate parameter name")
    } else {
        ParamSigListOrErrCtor::OkPs(ParamSigListCtor::PsCons(name, t, tail))
    }
}

#[k::function(total, internal)]
pub fn AddWitnessDecl(
    name: Term<String>,
    ps: Term<ParamSigListOrErr>,
    ret: Term<TypeOrErr>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddWitnessDecl;
    use ParamSigListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;

    awd_ep: (_, ErrPs(msg), _, _) => ErrDecls(msg);
    awd_er: (_, OkPs(_), ErrTy(msg), _) => ErrDecls(msg);
    awd_ok: (name, OkPs(plist), OkTy(rty), Decls(leds, wits, cirs)) =>
        AddWitnessDeclCheck(name, plist, rty, leds, wits, cirs);
}

#[k::function(total, internal)]
pub fn AddWitnessDeclCheck(
    name: Term<String>,
    plist: Term<ParamSigList>,
    rty: Term<CType>,
    leds: Term<LedgerEnv>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
) -> Term<DeclTableOrErr> {
    if IsOptWitSome(LookupWitness(name, wits)) || IsOptCirSome(LookupCircuit(name, cirs)) {
        DeclTableOrErrCtor::ErrDecls("duplicate callable declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            leds,
            WitnessEnvCtor::WitCons(name, plist, rty, wits),
            cirs,
        ))
    }
}

#[k::function(total, internal)]
pub fn AddCircuitDecl(
    name: Term<String>,
    exported: Term<Bool>,
    pure: Term<Bool>,
    ps: Term<ParamSigListOrErr>,
    ret: Term<TypeOrErr>,
    body: Term<CompactBlock>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddCircuitDecl;
    use ParamSigListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;

    acd_ep: (_, _, _, ErrPs(msg), _, _, _) => ErrDecls(msg);
    acd_er: (_, _, _, OkPs(_), ErrTy(msg), _, _) => ErrDecls(msg);
    acd_ok: (name, exp, pure, OkPs(plist), OkTy(rty), body, Decls(leds, wits, cirs)) =>
        AddCircuitDeclCheck(name, exp, pure, plist, rty, body, leds, wits, cirs);
}

#[k::function(total, internal)]
pub fn AddCircuitDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    pure: Term<Bool>,
    plist: Term<ParamSigList>,
    rty: Term<CType>,
    body: Term<CompactBlock>,
    leds: Term<LedgerEnv>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
) -> Term<DeclTableOrErr> {
    if IsOptCirSome(LookupCircuit(name, cirs)) || IsOptWitSome(LookupWitness(name, wits)) {
        DeclTableOrErrCtor::ErrDecls("duplicate callable declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            leds,
            wits,
            CircuitEnvCtor::CirCons(name, exp, pure, plist, rty, body, cirs),
        ))
    }
}

// ============================================================================
// Phase 2: Typechecking all circuits
// ============================================================================

#[k::function(total, internal)]
pub fn TypeCheckAll(tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckAll;
    use DeclTableCtor::*;
    tca_go: Decls(leds, wits, cirs) => TypeCheckCircuits(cirs, Decls(leds, wits, cirs));
}

#[k::function(total, internal)]
pub fn TypeCheckCircuits(cirs: Term<CircuitEnv>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    tcc_nil: (CirNil(), _) => OkUnit();
    tcc_cons: (CirCons(_, _, _, params, ret, body, rest), tbl) =>
        ThenCheckErr(TypeCheckCircuitBody(params, ret, body, tbl), TypeCheckCircuits(rest, tbl));
}

#[k::function(total, internal)]
pub fn ThenCheckErr(first: Term<ErrOrOk>, next: Term<ErrOrOk>) -> Term<ErrOrOk>;

k::equations! {
    for ThenCheckErr;
    use ErrOrOkCtor::*;
    tce_err: (ErrMsg(msg), _) => ErrMsg(msg);
    tce_ok: (OkUnit(), next) => next;
}

#[k::function(total, internal)]
pub fn TypeCheckCircuitBody(
    params: Term<ParamSigList>,
    ret: Term<CType>,
    body: Term<CompactBlock>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk> {
    FinishCircuitBodyCheck(
        CheckBlock(body, ParamsToTyEnv(params), ParamsToNameList(params), ret, tbl),
        ret,
    )
}

#[k::function(total, internal)]
pub fn FinishCircuitBodyCheck(res: Term<StmtCheckRes>, ret: Term<CType>) -> Term<ErrOrOk>;

k::equations! {
    for FinishCircuitBodyCheck;
    use StmtCheckResCtor::*;
    use ErrOrOkCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;

    fcb_err: (ScErr(msg), _) => ErrMsg(msg);
    fcb_ok_ret: (ScOk(_, _, true), _) => OkUnit();
    fcb_ok_unit: (ScOk(_, _, false), TTuple(TyNil())) => OkUnit();
    #[k::equation(owise)]
    fcb_missing_ret: (ScOk(_, _, false), _) => ErrMsg("circuit missing return statement");
}

#[k::function(total, internal)]
pub fn CheckBlock(
    blk: Term<CompactBlock>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckBlock;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use StmtCheckResCtor::*;
    cb_empty: (EmptyBlock(), env, locals, _, _) => ScOk(env, locals, false);
    cb_go: (Block(seq), env, locals, ret, tbl) => CheckStmtSeq(seq, env, locals, ret, tbl);
}

#[k::function(total, internal)]
pub fn CheckStmtSeq(
    seq: Term<StmtSeq>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckStmtSeq;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    css_cons: (Cons(h, t), env, locals, ret, tbl) =>
        CheckStmtThen(CheckStmt(h, env, locals, ret, tbl), t, ret, tbl);
    #[k::equation(owise)]
    css_single: (s, env, locals, ret, tbl) => CheckStmt(s, env, locals, ret, tbl);
}

#[k::function(total, internal)]
pub fn CheckStmtThen(
    first: Term<StmtCheckRes>,
    rest: Term<StmtSeq>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckStmtThen;
    use StmtCheckResCtor::*;
    cst_err: (ScErr(msg), _, _, _) => ScErr(msg);
    cst_ok: (ScOk(env, locals, r1), rest, ret, tbl) =>
        CombineSeqRet(r1, CheckStmtSeq(rest, env, locals, ret, tbl));
}

#[k::function(total, internal)]
pub fn CombineSeqRet(r1: Term<Bool>, second: Term<StmtCheckRes>) -> Term<StmtCheckRes>;

k::equations! {
    for CombineSeqRet;
    use StmtCheckResCtor::*;
    csr_err: (_, ScErr(msg)) => ScErr(msg);
    csr_ok: (r1, ScOk(env, locals, r2)) => ScOk(env, locals, r1 || r2);
}

#[k::function(total, internal)]
pub fn CheckStmt(
    stmt: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckStmt;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;

    cs_const_infer: (ConstInfer(name, init), env, locals, _, tbl) =>
        CheckConstInfer(IdToStr(name), CheckExpr(init, env, tbl), env, locals);
    cs_const_typed: (ConstTyped(name, ty, init), env, locals, _, tbl) =>
        CheckConstTyped(IdToStr(name), ResolveValueType(ty), init, env, locals, tbl);
    cs_ret_unit: (ReturnUnit(), env, locals, ret, _) =>
        CheckReturnUnit(ret, env, locals);
    cs_ret_val: (ReturnVal(e), env, locals, ret, tbl) =>
        CheckReturnVal(CheckExpr(e, env, tbl), ret, env, locals);
    cs_assign: (AssignStmt(target, rhs), env, locals, _, tbl) =>
        CheckLedgerAssign(IdToStr(target), CheckExpr(rhs, env, tbl), env, locals, tbl);
    cs_add_assign: (AddAssignStmt(target, rhs), env, locals, _, tbl) =>
        CheckCounterAssign(IdToStr(target), CheckExpr(rhs, env, tbl), env, locals, tbl);
    cs_sub_assign: (SubAssignStmt(target, rhs), env, locals, _, tbl) =>
        CheckCounterAssign(IdToStr(target), CheckExpr(rhs, env, tbl), env, locals, tbl);
    cs_expr: (ExprStmt(e), env, locals, _, tbl) =>
        CheckExprStmt(CheckExpr(e, env, tbl), env, locals);
    cs_block: (BlockStmt(b), env, locals, ret, tbl) =>
        RestoreScopeAfterBlock(CheckBlock(b, env, NameListCtor::NmNil(), ret, tbl), env, locals);
    cs_if_only: (IfOnly(cond, then_s), env, locals, ret, tbl) =>
        CheckIfOnly(CheckExpr(cond, env, tbl), then_s, env, locals, ret, tbl);
    cs_if_else: (IfElse(cond, then_s, else_s), env, locals, ret, tbl) =>
        CheckIfElse(CheckExpr(cond, env, tbl), then_s, else_s, env, locals, ret, tbl);
}

#[k::function(total, internal)]
pub fn RestoreScopeAfterBlock(
    res: Term<StmtCheckRes>,
    outer_env: Term<TyEnv>,
    outer_locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for RestoreScopeAfterBlock;
    use StmtCheckResCtor::*;
    rsab_err: (ScErr(msg), _, _) => ScErr(msg);
    rsab_ok: (ScOk(_, _, returned), env, locals) => ScOk(env, locals, returned);
}

#[k::function(total, internal)]
pub fn CheckConstInfer(
    name: Term<String>,
    init: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckConstInfer;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    cci_err: (_, EcErr(msg), _, _) => ScErr(msg);
    cci_ok: (name, EcOk(ty, _, _), env, locals) => BindLocalChecked(name, ty, env, locals);
}

#[k::function(total, internal)]
pub fn CheckConstTyped(
    name: Term<String>,
    ty: Term<TypeOrErr>,
    init: Term<CompactExpr>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckConstTyped;
    use TypeOrErrCtor::*;
    use StmtCheckResCtor::*;
    cct_err: (_, ErrTy(msg), _, _, _, _) => ScErr(msg);
    cct_ok: (name, OkTy(expected), init, env, locals, tbl) =>
        CheckConstTypedMatch(name, expected, CheckExpr(init, env, tbl), env, locals);
}

#[k::function(total, internal)]
pub fn CheckConstTypedMatch(
    name: Term<String>,
    expected: Term<CType>,
    init: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckConstTypedMatch;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    cctm_err: (_, _, EcErr(msg), _, _) => ScErr(msg);
    cctm_ok: (name, expected, EcOk(actual, is_lit, lit_val), env, locals) =>
        CheckConstTypedCompat(name, expected, actual, is_lit, lit_val, env, locals);
}

#[k::function(total, internal)]
pub fn CheckConstTypedCompat(
    name: Term<String>,
    expected: Term<CType>,
    actual: Term<CType>,
    is_lit: Term<Bool>,
    lit_val: Term<Int>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes> {
    if ExprFitsType(actual, is_lit, lit_val, expected) {
        BindLocalChecked(name, expected, env, locals)
    } else {
        StmtCheckResCtor::ScErr("const initializer type mismatch")
    }
}

#[k::function(total, internal)]
pub fn BindLocalChecked(
    name: Term<String>,
    ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes> {
    if NameInList(name, locals) {
        StmtCheckResCtor::ScErr("duplicate const declaration in same block")
    } else {
        StmtCheckResCtor::ScOk(
            TyEnvCtor::TEnvCons(name, ty, env),
            NameListCtor::NmCons(name, locals),
            false,
        )
    }
}

#[k::function(total, internal)]
pub fn CheckReturnUnit(
    ret: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckReturnUnit;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;
    cru_ok: (TTuple(TyNil()), env, locals) => ScOk(env, locals, true);
    #[k::equation(owise)]
    cru_err: (_, _, _) => ScErr("return without value in non-unit circuit");
}

#[k::function(total, internal)]
pub fn CheckReturnVal(
    val: Term<ExprCheckRes>,
    ret: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckReturnVal;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    crv_err: (EcErr(msg), _, _, _) => ScErr(msg);
    crv_ok: (EcOk(ty, is_lit, lit_val), ret, env, locals) =>
        CheckReturnCompat(ty, is_lit, lit_val, ret, env, locals);
}

#[k::function(total, internal)]
pub fn CheckReturnCompat(
    ty: Term<CType>,
    is_lit: Term<Bool>,
    lit_val: Term<Int>,
    ret: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes> {
    if ExprFitsType(ty, is_lit, lit_val, ret) {
        StmtCheckResCtor::ScOk(env, locals, true)
    } else {
        StmtCheckResCtor::ScErr("return expression type mismatch")
    }
}

#[k::function(total, internal)]
pub fn CheckExprStmt(
    res: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckExprStmt;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    ces_err: (EcErr(msg), _, _) => ScErr(msg);
    ces_ok: (EcOk(_, _, _), env, locals) => ScOk(env, locals, false);
}

#[k::function(total, internal)]
pub fn CheckLedgerAssign(
    target: Term<String>,
    rhs: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckLedgerAssign;
    use ExprCheckResCtor::*;
    use DeclTableCtor::*;
    use StmtCheckResCtor::*;
    cla_err: (_, EcErr(msg), _, _, _) => ScErr(msg);
    cla_ok: (target, EcOk(rty, is_lit, lit_val), env, locals, Decls(leds, _, _)) =>
        CheckLedgerAssignTarget(LookupLedger(target, leds), rty, is_lit, lit_val, env, locals);
}

#[k::function(total, internal)]
pub fn CheckLedgerAssignTarget(
    found: Term<OptType>,
    rty: Term<CType>,
    is_lit: Term<Bool>,
    lit_val: Term<Int>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckLedgerAssignTarget;
    use OptTypeCtor::*;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    clat_none: (NoTy(), _, _, _, _, _) => ScErr("assignment target is not a ledger field");
    clat_counter: (SomeTy(TCounter()), _, _, _, _, _) => ScErr("cannot assign directly to Counter");
    #[k::equation(owise)]
    clat_cell: (SomeTy(cell_ty), rty, is_lit, lit_val, env, locals) =>
        CheckLedgerAssignCompat(cell_ty, rty, is_lit, lit_val, env, locals);
}

#[k::function(total, internal)]
pub fn CheckLedgerAssignCompat(
    cell_ty: Term<CType>,
    rty: Term<CType>,
    is_lit: Term<Bool>,
    lit_val: Term<Int>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes> {
    if ExprFitsType(rty, is_lit, lit_val, cell_ty) {
        StmtCheckResCtor::ScOk(env, locals, false)
    } else {
        StmtCheckResCtor::ScErr("ledger assignment value type mismatch")
    }
}

#[k::function(total, internal)]
pub fn CheckCounterAssign(
    target: Term<String>,
    rhs: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckCounterAssign;
    use ExprCheckResCtor::*;
    use DeclTableCtor::*;
    use StmtCheckResCtor::*;
    cca_err: (_, EcErr(msg), _, _, _) => ScErr(msg);
    cca_ok: (target, EcOk(rty, is_lit, lit_val), env, locals, Decls(leds, _, _)) =>
        CheckCounterAssignTarget(LookupLedger(target, leds), rty, is_lit, lit_val, env, locals);
}

#[k::function(total, internal)]
pub fn CheckCounterAssignTarget(
    found: Term<OptType>,
    rty: Term<CType>,
    is_lit: Term<Bool>,
    lit_val: Term<Int>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckCounterAssignTarget;
    use OptTypeCtor::*;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    ccat_counter: (SomeTy(TCounter()), rty, is_lit, lit_val, env, locals) =>
        CheckCounterArgCompat(rty, is_lit, lit_val, env, locals);
    #[k::equation(owise)]
    ccat_err: (_, _, _, _, _, _) => ScErr("+=/-= target must be a Counter ledger field");
}

#[k::function(total, internal)]
pub fn CheckCounterArgCompat(
    rty: Term<CType>,
    is_lit: Term<Bool>,
    lit_val: Term<Int>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes> {
    if ExprFitsType(rty, is_lit, lit_val, CTypeCtor::TUint(65535)) {
        StmtCheckResCtor::ScOk(env, locals, false)
    } else {
        StmtCheckResCtor::ScErr("Counter increment/decrement expects Uint<16>")
    }
}

#[k::function(total, internal)]
pub fn CheckIfOnly(
    cond: Term<ExprCheckRes>,
    then_s: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckIfOnly;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    cio_err: (EcErr(msg), _, _, _, _, _) => ScErr(msg);
    cio_ok: (EcOk(TBool(), _, _), then_s, env, locals, ret, tbl) =>
        FinishIfOnly(CheckStmt(then_s, env, NameListCtor::NmNil(), ret, tbl), env, locals);
    #[k::equation(owise)]
    cio_nonbool: (_, _, _, _, _, _) => ScErr("if condition must be Boolean");
}

#[k::function(total, internal)]
pub fn FinishIfOnly(
    then_res: Term<StmtCheckRes>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for FinishIfOnly;
    use StmtCheckResCtor::*;
    fio_err: (ScErr(msg), _, _) => ScErr(msg);
    fio_ok: (ScOk(_, _, _), env, locals) => ScOk(env, locals, false);
}

#[k::function(total, internal)]
pub fn CheckIfElse(
    cond: Term<ExprCheckRes>,
    then_s: Term<CompactStmt>,
    else_s: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckIfElse;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    cie_err: (EcErr(msg), _, _, _, _, _, _) => ScErr(msg);
    cie_ok: (EcOk(TBool(), _, _), then_s, else_s, env, locals, ret, tbl) =>
        FinishIfElse(
            CheckStmt(then_s, env, NameListCtor::NmNil(), ret, tbl),
            CheckStmt(else_s, env, NameListCtor::NmNil(), ret, tbl),
            env,
            locals,
        );
    #[k::equation(owise)]
    cie_nonbool: (_, _, _, _, _, _, _) => ScErr("if condition must be Boolean");
}

#[k::function(total, internal)]
pub fn FinishIfElse(
    r1: Term<StmtCheckRes>,
    r2: Term<StmtCheckRes>,
    env: Term<TyEnv>,
    locals: Term<NameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for FinishIfElse;
    use StmtCheckResCtor::*;
    fie_e1: (ScErr(msg), _, _, _) => ScErr(msg);
    fie_e2: (ScOk(_, _, _), ScErr(msg), _, _) => ScErr(msg);
    fie_ok: (ScOk(_, _, b1), ScOk(_, _, b2), env, locals) => ScOk(env, locals, b1 && b2);
}

// ============================================================================
// Expression typechecking
// ============================================================================

/// Whether an expression of `(actual, is_lit, lit_val)` is assignable to `expected`.
/// Integer literals can coerce to `Field` or any `Uint(m)` with `lit_val <= m`.
#[k::function(total, internal)]
pub fn ExprFitsType(
    actual: Term<CType>,
    is_lit: Term<Bool>,
    lit_val: Term<Int>,
    expected: Term<CType>,
) -> Term<Bool> {
    if IsSubType(actual, expected) {
        true
    } else if is_lit {
        IntLitFitsType(lit_val, expected)
    } else {
        false
    }
}

#[k::function(total, internal)]
pub fn IntLitFitsType(v: Term<Int>, expected: Term<CType>) -> Term<Bool>;

k::equations! {
    for IntLitFitsType;
    use CTypeCtor::*;
    ilft_field: (v, TField()) => (v >= 0) && (v < FrPrime());
    ilft_uint: (v, TUint(m)) => (v >= 0) && (v <= m);
    #[k::equation(owise)]
    ilft_other: (_, _) => false;
}

#[k::function(total, internal)]
pub fn CheckExpr(
    expr: Term<CompactExpr>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    use ExprCheckResCtor::*;

    ce_nat: (NatLit(n), _, _) => CheckIntLit(ParseNat(n));
    ce_true: (true, _, _) => EcOk(TBool(), false, 0);
    ce_false: (false, _, _) => EcOk(TBool(), false, 0);
    ce_str: (StrLit(s), _, _) => EcOk(TBytes(IntListLen(ParseStrBytes(s))), false, 0);
    ce_var: (VarRef(id), env, tbl) => CheckVarRef(IdToStr(id), env, tbl);
    ce_disclose: (DiscloseExpr(inner), env, tbl) => CheckExpr(inner, env, tbl);
    ce_default: (DefaultExpr(ty), _, _) => CheckDefaultExpr(ResolveValueType(ty));
    ce_assert: (AssertExpr(cond, msg), env, tbl) =>
        CheckAssertExpr(CheckExpr(cond, env, tbl), CheckExpr(msg, env, tbl));
    ce_tuple_empty: (TupleEmpty(), _, _) => EcOk(TTuple(TyNil()), false, 0);
    ce_tuple: (TupleLit(elems), env, tbl) => WrapTupleExprTypes(CheckExprElems(elems, env, tbl));

    ce_not: (Not(op), env, tbl) => CheckNotExpr(CheckExpr(op, env, tbl));
    ce_neg: (Neg(op), env, tbl) => CheckNegExpr(CheckExpr(op, env, tbl));

    ce_add: (Add(l, r), env, tbl) => CheckArithExpr(0, CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));
    ce_sub: (Sub(l, r), env, tbl) => CheckArithExpr(1, CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));
    ce_mul: (Mul(l, r), env, tbl) => CheckArithExpr(2, CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));

    ce_cast: (Cast(e, ty), env, tbl) => CheckCastExpr(CheckExpr(e, env, tbl), ResolveValueType(ty));

    ce_lt: (Lt(l, r), env, tbl) => CheckRelExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));
    ce_le: (Le(l, r), env, tbl) => CheckRelExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));
    ce_gt: (Gt(l, r), env, tbl) => CheckRelExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));
    ce_ge: (Ge(l, r), env, tbl) => CheckRelExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));

    ce_eq: (Eq(l, r), env, tbl) => CheckEqExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));
    ce_neq: (Neq(l, r), env, tbl) => CheckEqExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));

    ce_and: (And(l, r), env, tbl) => CheckLogicExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));
    ce_or: (Or(l, r), env, tbl) => CheckLogicExpr(CheckExpr(l, env, tbl), CheckExpr(r, env, tbl));

    ce_ternary: (Ternary(c, t, e), env, tbl) =>
        CheckTernaryExpr(CheckExpr(c, env, tbl), CheckExpr(t, env, tbl), CheckExpr(e, env, tbl));

    ce_index: (Index(base, idx), env, tbl) =>
        CheckIndexExpr(CheckExpr(base, env, tbl), CheckExpr(idx, env, tbl));
    ce_call: (Call(callee, args), env, tbl) => CheckCallExpr(IdToStr(callee), args, env, tbl);
    ce_method: (MethodCall(base, method, args), env, tbl) =>
        CheckMethodCallExpr(base, IdToStr(method), args, env, tbl);
}

#[k::function(total, internal)]
pub fn CheckIntLit(v: Term<Int>) -> Term<ExprCheckRes> {
    if v < 0 || v >= FrPrime() {
        ExprCheckResCtor::EcErr("integer literal exceeds Field modulus")
    } else if v <= MaxUintVal() {
        ExprCheckResCtor::EcOk(CTypeCtor::TUint(v), true, v)
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TField(), true, v)
    }
}

#[k::function(total, internal)]
pub fn CheckVarRef(
    name: Term<String>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes> {
    CheckVarRefLocal(name, LookupTyEnv(name, env), tbl)
}

#[k::function(total, internal)]
pub fn CheckVarRefLocal(
    name: Term<String>,
    found: Term<OptType>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckVarRefLocal;
    use OptTypeCtor::*;
    use DeclTableCtor::*;
    use ExprCheckResCtor::*;
    cvrl_some: (_, SomeTy(t), _) => EcOk(t, false, 0);
    cvrl_none: (name, NoTy(), Decls(leds, _, _)) => CheckVarRefLedger(LookupLedger(name, leds));
}

#[k::function(total, internal)]
pub fn CheckVarRefLedger(found: Term<OptType>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckVarRefLedger;
    use OptTypeCtor::*;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;
    cvrled_none: NoTy() => EcErr("unbound variable");
    cvrled_counter: SomeTy(TCounter()) => EcErr("Counter cannot be used directly as a value");
    #[k::equation(owise)]
    cvrled_cell: SomeTy(t) => EcOk(t, false, 0);
}

#[k::function(total, internal)]
pub fn CheckDefaultExpr(res: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckDefaultExpr;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    cde_err: ErrTy(msg) => EcErr(msg);
    cde_ok: OkTy(t) => EcOk(t, false, 0);
}

#[k::function(total, internal)]
pub fn CheckAssertExpr(cond: Term<ExprCheckRes>, msg: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckAssertExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    cae_ec: (EcErr(m), _) => EcErr(m);
    cae_em: (EcOk(_, _, _), EcErr(m)) => EcErr(m);
    cae_ok: (EcOk(TBool(), _, _), EcOk(TBytes(_), _, _)) => EcOk(TTuple(TyNil()), false, 0);
    #[k::equation(owise)]
    cae_bad: (_, _) => EcErr("assert expects (Boolean, string)");
}

#[k::function(total, internal)]
pub fn CheckNotExpr(op: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckNotExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cne_err: EcErr(msg) => EcErr(msg);
    cne_ok: EcOk(TBool(), _, _) => EcOk(TBool(), false, 0);
    #[k::equation(owise)]
    cne_bad: _ => EcErr("logical `!` expects Boolean");
}

#[k::function(total, internal)]
pub fn CheckNegExpr(op: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckNegExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cnge_err: EcErr(msg) => EcErr(msg);
    cnge_field: EcOk(TField(), _, _) => EcOk(TField(), false, 0);
    #[k::equation(owise)]
    cnge_bad: _ => EcErr("unary `-` expects Field");
}

/// `op_tag`: `0` = `+`, `1` = `-`, `2` = `*`.
#[k::function(total, internal)]
pub fn CheckArithExpr(
    op_tag: Term<Int>,
    l: Term<ExprCheckRes>,
    r: Term<ExprCheckRes>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckArithExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;

    car_el: (_, EcErr(msg), _) => EcErr(msg);
    car_er: (_, EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    car_ff: (_, EcOk(TField(), _, _), EcOk(TField(), _, _)) => EcOk(TField(), false, 0);
    car_fu: (_, EcOk(TField(), _, _), EcOk(TUint(_), _, _)) => EcOk(TField(), false, 0);
    car_uf: (_, EcOk(TUint(_), _, _), EcOk(TField(), _, _)) => EcOk(TField(), false, 0);
    car_uu: (op, EcOk(TUint(m1), _, _), EcOk(TUint(m2), _, _)) => CheckUintArith(op, m1, m2);
    #[k::equation(owise)]
    car_bad: (_, _, _) => EcErr("arithmetic requires Field or Uint operands");
}

#[k::function(total, internal)]
pub fn CheckUintArith(op_tag: Term<Int>, m1: Term<Int>, m2: Term<Int>) -> Term<ExprCheckRes> {
    if op_tag == 0 {
        CheckUintBound(m1 + m2)
    } else if op_tag == 1 {
        ExprCheckResCtor::EcOk(CTypeCtor::TUint(m1), false, 0)
    } else {
        CheckUintBound(m1 * m2)
    }
}

#[k::function(total, internal)]
pub fn CheckUintBound(bound: Term<Int>) -> Term<ExprCheckRes> {
    if bound > MaxUintVal() {
        ExprCheckResCtor::EcErr("Uint arithmetic result exceeds maximum 248-bit Uint")
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TUint(bound), false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckCastExpr(e: Term<ExprCheckRes>, target: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckCastExpr;
    use ExprCheckResCtor::*;
    use TypeOrErrCtor::*;

    cce_ee: (EcErr(msg), _) => EcErr(msg);
    cce_et: (EcOk(_, _, _), ErrTy(msg)) => EcErr(msg);
    cce_ok: (EcOk(src, _, _), OkTy(dst)) => CheckCastCompat(src, dst);
}

#[k::function(total, internal)]
pub fn CheckCastCompat(src: Term<CType>, dst: Term<CType>) -> Term<ExprCheckRes> {
    if CanCast(src, dst) {
        ExprCheckResCtor::EcOk(dst, false, 0)
    } else {
        ExprCheckResCtor::EcErr("invalid cast between incompatible types")
    }
}

#[k::function(total, internal)]
pub fn CheckRelExpr(l: Term<ExprCheckRes>, r: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckRelExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cre_el: (EcErr(msg), _) => EcErr(msg);
    cre_er: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    cre_uu: (EcOk(TUint(_), _, _), EcOk(TUint(_), _, _)) => EcOk(TBool(), false, 0);
    #[k::equation(owise)]
    cre_bad: (_, _) => EcErr("relational comparison requires Uint operands");
}

#[k::function(total, internal)]
pub fn CheckEqExpr(l: Term<ExprCheckRes>, r: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckEqExpr;
    use ExprCheckResCtor::*;
    cee_el: (EcErr(msg), _) => EcErr(msg);
    cee_er: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    cee_ok: (EcOk(t1, l1, v1), EcOk(t2, l2, v2)) => CheckEqCompat(t1, l1, v1, t2, l2, v2);
}

#[k::function(total, internal)]
pub fn CheckEqCompat(
    t1: Term<CType>,
    l1: Term<Bool>,
    v1: Term<Int>,
    t2: Term<CType>,
    l2: Term<Bool>,
    v2: Term<Int>,
) -> Term<ExprCheckRes> {
    if ExprFitsType(t1, l1, v1, t2) || ExprFitsType(t2, l2, v2, t1) {
        ExprCheckResCtor::EcOk(CTypeCtor::TBool(), false, 0)
    } else {
        CheckEqJoin(JoinTypes(t1, t2))
    }
}

#[k::function(total, internal)]
pub fn CheckEqJoin(res: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckEqJoin;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cej_ok: OkTy(_) => EcOk(TBool(), false, 0);
    cej_err: ErrTy(msg) => EcErr(msg);
}

#[k::function(total, internal)]
pub fn CheckLogicExpr(l: Term<ExprCheckRes>, r: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckLogicExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cle_el: (EcErr(msg), _) => EcErr(msg);
    cle_er: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    cle_ok: (EcOk(TBool(), _, _), EcOk(TBool(), _, _)) => EcOk(TBool(), false, 0);
    #[k::equation(owise)]
    cle_bad: (_, _) => EcErr("logical operator expects Boolean operands");
}

#[k::function(total, internal)]
pub fn CheckTernaryExpr(
    c: Term<ExprCheckRes>,
    t: Term<ExprCheckRes>,
    e: Term<ExprCheckRes>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckTernaryExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cte_ec: (EcErr(msg), _, _) => EcErr(msg);
    cte_et: (EcOk(_, _, _), EcErr(msg), _) => EcErr(msg);
    cte_ee: (EcOk(_, _, _), EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    cte_ok: (EcOk(TBool(), _, _), EcOk(t1, l1, v1), EcOk(t2, l2, v2)) =>
        CheckTernaryBranches(t1, l1, v1, t2, l2, v2);
    #[k::equation(owise)]
    cte_nonbool: (_, _, _) => EcErr("ternary condition must be Boolean");
}

#[k::function(total, internal)]
pub fn CheckTernaryBranches(
    t1: Term<CType>,
    l1: Term<Bool>,
    v1: Term<Int>,
    t2: Term<CType>,
    l2: Term<Bool>,
    v2: Term<Int>,
) -> Term<ExprCheckRes> {
    if ExprFitsType(t2, l2, v2, t1) {
        ExprCheckResCtor::EcOk(t1, false, 0)
    } else if ExprFitsType(t1, l1, v1, t2) {
        ExprCheckResCtor::EcOk(t2, false, 0)
    } else {
        WrapJoinedType(JoinTypes(t1, t2))
    }
}

#[k::function(total, internal)]
pub fn WrapJoinedType(res: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for WrapJoinedType;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    wjt_ok: OkTy(t) => EcOk(t, false, 0);
    wjt_err: ErrTy(msg) => EcErr(msg);
}

#[k::function(total, internal)]
pub fn CheckExprElems(
    es: Term<ExprElems>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<crate::semantics::values::TypeListOrErr>;

k::equations! {
    for CheckExprElems;
    use crate::syntax::exprs::ExprElemsSyntax::*;
    use crate::semantics::values::TypeListOrErrCtor::*;
    use CTypeListCtor::*;

    cee_cons: (Cons(h, t), env, tbl) =>
        ConsExprType(CheckExpr(h, env, tbl), CheckExprElems(t, env, tbl));
    #[k::equation(owise)]
    cee_single: (e, env, tbl) => ConsExprType(CheckExpr(e, env, tbl), OkTyList(TyNil()));
}

#[k::function(total, internal)]
pub fn ConsExprType(
    h: Term<ExprCheckRes>,
    t: Term<crate::semantics::values::TypeListOrErr>,
) -> Term<crate::semantics::values::TypeListOrErr>;

k::equations! {
    for ConsExprType;
    use ExprCheckResCtor::*;
    use crate::semantics::values::TypeListOrErrCtor::*;
    use CTypeListCtor::*;

    cet_eh: (EcErr(msg), _) => ErrTyList(msg);
    cet_et: (EcOk(_, _, _), ErrTyList(msg)) => ErrTyList(msg);
    cet_ok: (EcOk(ht, _, _), OkTyList(tt)) => OkTyList(TyCons(ht, tt));
}

#[k::function(total, internal)]
pub fn WrapTupleExprTypes(
    res: Term<crate::semantics::values::TypeListOrErr>,
) -> Term<ExprCheckRes>;

k::equations! {
    for WrapTupleExprTypes;
    use crate::semantics::values::TypeListOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    wtet_err: ErrTyList(msg) => EcErr(msg);
    wtet_ok: OkTyList(ts) => EcOk(TTuple(ts), false, 0);
}

#[k::function(total, internal)]
pub fn CheckIndexExpr(base: Term<ExprCheckRes>, idx: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckIndexExpr;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cie_eb: (EcErr(msg), _) => EcErr(msg);
    cie_ei: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    cie_vec: (EcOk(TVector(len, elem), _, _), EcOk(TUint(_), is_lit, iv)) =>
        CheckIndexBounds(elem, len, is_lit, iv);
    cie_bytes: (EcOk(TBytes(len), _, _), EcOk(TUint(_), is_lit, iv)) =>
        CheckIndexBounds(TUint(255), len, is_lit, iv);
    cie_tup: (EcOk(TTuple(ts), _, _), EcOk(TUint(_), true, iv)) =>
        CheckTupleIndex(TypeListGet(ts, iv));
    #[k::equation(owise)]
    cie_bad: (_, _) => EcErr("invalid index expression");
}

#[k::function(total, internal)]
pub fn CheckIndexBounds(
    elem_ty: Term<CType>,
    len: Term<Int>,
    is_lit: Term<Bool>,
    iv: Term<Int>,
) -> Term<ExprCheckRes> {
    if is_lit && (iv < 0 || iv >= len) {
        ExprCheckResCtor::EcErr("index out of bounds")
    } else {
        ExprCheckResCtor::EcOk(elem_ty, false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckTupleIndex(res: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckTupleIndex;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    cti_err: ErrTy(msg) => EcErr(msg);
    cti_ok: OkTy(t) => EcOk(t, false, 0);
}

#[k::function(total, internal)]
pub fn CheckCallExpr(
    callee: Term<String>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckCallExpr;
    use DeclTableCtor::*;
    cce_go: (callee, args, env, Decls(leds, wits, cirs)) =>
        CheckCallLookup(
            LookupCircuit(callee, cirs),
            LookupWitness(callee, wits),
            args,
            env,
            Decls(leds, wits, cirs),
        );
}

#[k::function(total, internal)]
pub fn CheckCallLookup(
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckCallLookup;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use ExprCheckResCtor::*;

    ccl_cir: (SomeCir(_, _, params, ret, _), _, args, env, tbl) =>
        FinishCallArgs(CheckCallArgs(args, params, env, tbl), ret);
    ccl_wit: (NoCir(), SomeWit(params, ret), args, env, tbl) =>
        FinishCallArgs(CheckCallArgs(args, params, env, tbl), ret);
    #[k::equation(owise)]
    ccl_none: (_, _, _, _, _) => EcErr("unknown circuit or witness");
}

#[k::function(total, internal)]
pub fn FinishCallArgs(res: Term<ErrOrOk>, ret: Term<CType>) -> Term<ExprCheckRes>;

k::equations! {
    for FinishCallArgs;
    use ErrOrOkCtor::*;
    use ExprCheckResCtor::*;
    fca_err: (ErrMsg(msg), _) => EcErr(msg);
    fca_ok: (OkUnit(), ret) => EcOk(ret, false, 0);
}

#[k::function(total, internal)]
pub fn CheckCallArgs(
    args: Term<ArgGroup>,
    params: Term<ParamSigList>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckCallArgs;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use ParamSigListCtor::*;
    use ErrOrOkCtor::*;

    cca_both_empty: (EmptyArgs(), PsNil(), _, _) => OkUnit();
    cca_nonempty: (Args(es), PsCons(_, pty, pt), env, tbl) =>
        CheckCallArgElems(es, pty, pt, env, tbl);
    #[k::equation(owise)]
    cca_arity: (_, _, _, _) => ErrMsg("call argument count mismatch");
}

#[k::function(total, internal)]
pub fn CheckCallArgElems(
    es: Term<ExprElems>,
    pty: Term<CType>,
    pt: Term<ParamSigList>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckCallArgElems;
    use crate::syntax::exprs::ExprElemsSyntax::*;
    use ParamSigListCtor::*;
    use ErrOrOkCtor::*;

    ccae_cons_cons: (Cons(a, rest), pty, PsCons(_, pty2, pt2), env, tbl) =>
        ThenCheckErr(
            CheckSingleArg(CheckExpr(a, env, tbl), pty),
            CheckCallArgElems(rest, pty2, pt2, env, tbl),
        );
    ccae_cons_nil: (Cons(_, _), _, PsNil(), _, _) => ErrMsg("too many call arguments");
    #[k::equation(owise)]
    ccae_single: (a, pty, pt, env, tbl) => CheckSingleLastArg(a, pty, pt, env, tbl);
}

#[k::function(total, internal)]
pub fn CheckSingleLastArg(
    a: Term<CompactExpr>,
    pty: Term<CType>,
    pt: Term<ParamSigList>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckSingleLastArg;
    use ParamSigListCtor::*;
    use ErrOrOkCtor::*;
    csla_ok: (a, pty, PsNil(), env, tbl) => CheckSingleArg(CheckExpr(a, env, tbl), pty);
    #[k::equation(owise)]
    csla_few: (_, _, _, _, _) => ErrMsg("too few call arguments");
}

#[k::function(total, internal)]
pub fn CheckSingleArg(arg: Term<ExprCheckRes>, pty: Term<CType>) -> Term<ErrOrOk>;

k::equations! {
    for CheckSingleArg;
    use ExprCheckResCtor::*;
    use ErrOrOkCtor::*;
    csa_err: (EcErr(msg), _) => ErrMsg(msg);
    csa_ok: (EcOk(ty, is_lit, lv), pty) => CheckSingleArgCompat(ty, is_lit, lv, pty);
}

#[k::function(total, internal)]
pub fn CheckSingleArgCompat(
    ty: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    pty: Term<CType>,
) -> Term<ErrOrOk> {
    if ExprFitsType(ty, is_lit, lv, pty) {
        ErrOrOkCtor::OkUnit()
    } else {
        ErrOrOkCtor::ErrMsg("call argument type mismatch")
    }
}

/// Ledger method calls (`counter.increment(n)`, `counter.decrement(n)`, `counter.read()`,
/// `counter.lessThan(n)`, `counter.resetToDefault()`, `cell.read()`, `cell.write(v)`, `cell.resetToDefault()`).
#[k::function(total, internal)]
pub fn CheckMethodCallExpr(
    base: Term<CompactExpr>,
    method: Term<String>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckMethodCallExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use DeclTableCtor::*;
    use ExprCheckResCtor::*;

    cmce_ident: (VarRef(id), method, args, env, Decls(leds, wits, cirs)) =>
        CheckLedgerMethod(
            LookupLedger(IdToStr(id), leds),
            method,
            args,
            env,
            Decls(leds, wits, cirs),
        );
    #[k::equation(owise)]
    cmce_bad: (_, _, _, _, _) => EcErr("method call receiver must be a ledger field");
}

#[k::function(total, internal)]
pub fn CheckLedgerMethod(
    led: Term<OptType>,
    method: Term<String>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckLedgerMethod;
    use OptTypeCtor::*;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;

    clm_none: (NoTy(), _, _, _, _) => EcErr("unknown ledger field for method call");
    clm_counter: (SomeTy(TCounter()), method, args, env, tbl) =>
        CheckCounterMethod(method, args, env, tbl);
    #[k::equation(owise)]
    clm_cell: (SomeTy(cell_ty), method, args, env, tbl) =>
        CheckCellMethod(cell_ty, method, args, env, tbl);
}

#[k::function(total, internal)]
pub fn CheckCounterMethod(
    method: Term<String>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes> {
    if method.eq::<String>("increment") || method.eq::<String>("decrement") {
        FinishCallArgs(
            CheckCallArgs(
                args,
                ParamSigListCtor::PsCons("n", CTypeCtor::TUint(65535), ParamSigListCtor::PsNil()),
                env,
                tbl,
            ),
            CTypeCtor::TTuple(CTypeListCtor::TyNil()),
        )
    } else if method.eq::<String>("read") {
        FinishCallArgs(
            CheckCallArgs(args, ParamSigListCtor::PsNil(), env, tbl),
            CTypeCtor::TUint(Pow264Minus1()),
        )
    } else if method.eq::<String>("lessThan") {
        FinishCallArgs(
            CheckCallArgs(
                args,
                ParamSigListCtor::PsCons(
                    "n",
                    CTypeCtor::TUint(Pow264Minus1()),
                    ParamSigListCtor::PsNil(),
                ),
                env,
                tbl,
            ),
            CTypeCtor::TBool(),
        )
    } else if method.eq::<String>("resetToDefault") {
        FinishCallArgs(
            CheckCallArgs(args, ParamSigListCtor::PsNil(), env, tbl),
            CTypeCtor::TTuple(CTypeListCtor::TyNil()),
        )
    } else {
        ExprCheckResCtor::EcErr("unknown Counter method")
    }
}

#[k::function(total, internal)]
pub fn Pow264Minus1() -> Term<Int> {
    18446744073709551615
}

#[k::function(total, internal)]
pub fn CheckCellMethod(
    cell_ty: Term<CType>,
    method: Term<String>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes> {
    if method.eq::<String>("read") {
        FinishCallArgs(CheckCallArgs(args, ParamSigListCtor::PsNil(), env, tbl), cell_ty)
    } else if method.eq::<String>("write") {
        FinishCallArgs(
            CheckCallArgs(
                args,
                ParamSigListCtor::PsCons("v", cell_ty, ParamSigListCtor::PsNil()),
                env,
                tbl,
            ),
            CTypeCtor::TTuple(CTypeListCtor::TyNil()),
        )
    } else if method.eq::<String>("resetToDefault") {
        FinishCallArgs(
            CheckCallArgs(args, ParamSigListCtor::PsNil(), env, tbl),
            CTypeCtor::TTuple(CTypeListCtor::TyNil()),
        )
    } else {
        ExprCheckResCtor::EcErr("unknown ledger cell method")
    }
}

// ============================================================================
// Phase 3: Recursion rejection & purity checking
// ============================================================================

#[k::function(total, internal)]
pub fn CheckNoRecursion(tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckNoRecursion;
    use DeclTableCtor::*;
    cnr_go: Decls(leds, wits, cirs) => CheckRecCircuits(cirs, Decls(leds, wits, cirs));
}

#[k::function(total, internal)]
pub fn CheckRecCircuits(cirs: Term<CircuitEnv>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    use NameListCtor::*;
    crc_nil: (CirNil(), _) => OkUnit();
    crc_cons: (CirCons(name, _, _, _, _, body, rest), tbl) =>
        ThenCheckErr(
            CheckRecBlock(body, NmCons(name, NmNil()), tbl),
            CheckRecCircuits(rest, tbl),
        );
}

#[k::function(total, internal)]
pub fn CheckRecBlock(
    blk: Term<CompactBlock>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecBlock;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use ErrOrOkCtor::*;
    crb_empty: (EmptyBlock(), _, _) => OkUnit();
    crb_nonempty: (Block(seq), stack, tbl) => CheckRecStmtSeq(seq, stack, tbl);
}

#[k::function(total, internal)]
pub fn CheckRecStmtSeq(
    seq: Term<StmtSeq>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecStmtSeq;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    crss_cons: (Cons(h, t), stack, tbl) =>
        ThenCheckErr(CheckRecStmt(h, stack, tbl), CheckRecStmtSeq(t, stack, tbl));
    #[k::equation(owise)]
    crss_single: (s, stack, tbl) => CheckRecStmt(s, stack, tbl);
}

#[k::function(total, internal)]
pub fn CheckRecStmt(
    s: Term<CompactStmt>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecStmt;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use ErrOrOkCtor::*;

    crs_ci: (ConstInfer(_, e), st, tbl) => CheckRecExpr(e, st, tbl);
    crs_ct: (ConstTyped(_, _, e), st, tbl) => CheckRecExpr(e, st, tbl);
    crs_ru: (ReturnUnit(), _, _) => OkUnit();
    crs_rv: (ReturnVal(e), st, tbl) => CheckRecExpr(e, st, tbl);
    crs_as: (AssignStmt(_, e), st, tbl) => CheckRecExpr(e, st, tbl);
    crs_aa: (AddAssignStmt(_, e), st, tbl) => CheckRecExpr(e, st, tbl);
    crs_sa: (SubAssignStmt(_, e), st, tbl) => CheckRecExpr(e, st, tbl);
    crs_ex: (ExprStmt(e), st, tbl) => CheckRecExpr(e, st, tbl);
    crs_bk: (BlockStmt(b), st, tbl) => CheckRecBlock(b, st, tbl);
    crs_if: (IfOnly(c, t), st, tbl) =>
        ThenCheckErr(CheckRecExpr(c, st, tbl), CheckRecStmt(t, st, tbl));
    crs_ife: (IfElse(c, t, e), st, tbl) =>
        ThenCheckErr(
            CheckRecExpr(c, st, tbl),
            ThenCheckErr(CheckRecStmt(t, st, tbl), CheckRecStmt(e, st, tbl)),
        );
}

#[k::function(total, internal)]
pub fn CheckRecExpr(
    e: Term<CompactExpr>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use ErrOrOkCtor::*;

    cre_tern: (Ternary(c, t, f), st, tbl) =>
        ThenCheckErr(CheckRecExpr(c, st, tbl), ThenCheckErr(CheckRecExpr(t, st, tbl), CheckRecExpr(f, st, tbl)));
    cre_or: (Or(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_and: (And(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_eq: (Eq(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_neq: (Neq(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_lt: (Lt(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_le: (Le(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_gt: (Gt(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_ge: (Ge(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_cast: (Cast(x, _), st, tbl) => CheckRecExpr(x, st, tbl);
    cre_add: (Add(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_sub: (Sub(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_mul: (Mul(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_not: (Not(x), st, tbl) => CheckRecExpr(x, st, tbl);
    cre_neg: (Neg(x), st, tbl) => CheckRecExpr(x, st, tbl);
    cre_idx: (Index(a, b), st, tbl) => ThenCheckErr(CheckRecExpr(a, st, tbl), CheckRecExpr(b, st, tbl));
    cre_meth: (MethodCall(_, _, args), st, tbl) => CheckRecExprList(args, st, tbl);
    cre_call: (Call(id, args), st, tbl) =>
        ThenCheckErr(CheckRecExprList(args, st, tbl), CheckRecCallee(IdToStr(id), st, tbl));
    cre_tup: (TupleLit(es), st, tbl) => CheckRecExprElems(es, st, tbl);
    cre_assert: (AssertExpr(c, m), st, tbl) =>
        ThenCheckErr(CheckRecExpr(c, st, tbl), CheckRecExpr(m, st, tbl));
    cre_disc: (DiscloseExpr(x), st, tbl) => CheckRecExpr(x, st, tbl);
    #[k::equation(owise)]
    cre_leaf: (_, _, _) => OkUnit();
}

#[k::function(total, internal)]
pub fn CheckRecExprList(
    es: Term<ArgGroup>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecExprList;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use ErrOrOkCtor::*;
    crel_empty: (EmptyArgs(), _, _) => OkUnit();
    crel_nonempty: (Args(xs), st, tbl) => CheckRecExprElems(xs, st, tbl);
}

#[k::function(total, internal)]
pub fn CheckRecExprElems(
    es: Term<ExprElems>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecExprElems;
    use crate::syntax::exprs::ExprElemsSyntax::*;
    cree_cons: (Cons(h, t), st, tbl) =>
        ThenCheckErr(CheckRecExpr(h, st, tbl), CheckRecExprElems(t, st, tbl));
    #[k::equation(owise)]
    cree_single: (e, st, tbl) => CheckRecExpr(e, st, tbl);
}

#[k::function(total, internal)]
pub fn CheckRecCallee(
    name: Term<String>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk> {
    if NameInList(name, stack) {
        ErrOrOkCtor::ErrMsg("recursive circuit call is not allowed")
    } else {
        CheckRecCalleeBody(name, stack, tbl)
    }
}

#[k::function(total, internal)]
pub fn CheckRecCalleeBody(
    name: Term<String>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecCalleeBody;
    use DeclTableCtor::*;
    crcb_go: (name, st, Decls(l, w, c)) =>
        CheckRecCalleeFound(name, LookupCircuit(name, c), st, Decls(l, w, c));
}

#[k::function(total, internal)]
pub fn CheckRecCalleeFound(
    name: Term<String>,
    found: Term<OptCircuit>,
    stack: Term<NameList>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecCalleeFound;
    use OptCircuitCtor::*;
    use NameListCtor::*;
    use ErrOrOkCtor::*;
    crcf_none: (_, NoCir(), _, _) => OkUnit();
    crcf_some: (name, SomeCir(_, _, _, _, body), st, tbl) =>
        CheckRecBlock(body, NmCons(name, st), tbl);
}

// Purity checking (guaranteed terminating because `CheckNoRecursion` succeeded first!).

#[k::function(total, internal)]
pub fn CheckPurityAll(tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckPurityAll;
    use DeclTableCtor::*;
    cpa_go: Decls(l, w, c) => CheckPurityCircuits(c, Decls(l, w, c));
}

#[k::function(total, internal)]
pub fn CheckPurityCircuits(cirs: Term<CircuitEnv>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckPurityCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    cpc_nil: (CirNil(), _) => OkUnit();
    cpc_pure: (CirCons(_, _, true, _, _, body, rest), tbl) =>
        ThenCheckErr(
            VerifyPureEffect(BlockEffects(body, tbl)),
            CheckPurityCircuits(rest, tbl),
        );
    cpc_impure: (CirCons(_, _, false, _, _, _, rest), tbl) => CheckPurityCircuits(rest, tbl);
}

#[k::function(total, internal)]
pub fn VerifyPureEffect(eff: Term<EffectPair>) -> Term<ErrOrOk>;

k::equations! {
    for VerifyPureEffect;
    use EffectPairCtor::*;
    use ErrOrOkCtor::*;
    vpe_ok: Eff(false, false) => OkUnit();
    #[k::equation(owise)]
    vpe_err: _ => ErrMsg("circuit declared pure accesses ledger or witness state");
}

#[k::function(total, internal)]
pub fn MergeEff(a: Term<EffectPair>, b: Term<EffectPair>) -> Term<EffectPair>;

k::equations! {
    for MergeEff;
    use EffectPairCtor::*;
    me_go: (Eff(l1, w1), Eff(l2, w2)) => Eff(l1 || l2, w1 || w2);
}

#[k::function(total, internal)]
pub fn BlockEffects(blk: Term<CompactBlock>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for BlockEffects;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use EffectPairCtor::*;
    be_empty: (EmptyBlock(), _) => Eff(false, false);
    be_nonempty: (Block(seq), tbl) => StmtSeqEffects(seq, tbl);
}

#[k::function(total, internal)]
pub fn StmtSeqEffects(seq: Term<StmtSeq>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for StmtSeqEffects;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    sse_cons: (Cons(h, t), tbl) => MergeEff(StmtEffects(h, tbl), StmtSeqEffects(t, tbl));
    #[k::equation(owise)]
    sse_single: (s, tbl) => StmtEffects(s, tbl);
}

#[k::function(total, internal)]
pub fn StmtEffects(s: Term<CompactStmt>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for StmtEffects;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use EffectPairCtor::*;

    se_ci: (ConstInfer(_, e), tbl) => ExprEffects(e, tbl);
    se_ct: (ConstTyped(_, _, e), tbl) => ExprEffects(e, tbl);
    se_ru: (ReturnUnit(), _) => Eff(false, false);
    se_rv: (ReturnVal(e), tbl) => ExprEffects(e, tbl);
    se_as: (AssignStmt(_, e), tbl) => MergeEff(Eff(true, false), ExprEffects(e, tbl));
    se_aa: (AddAssignStmt(_, e), tbl) => MergeEff(Eff(true, false), ExprEffects(e, tbl));
    se_sa: (SubAssignStmt(_, e), tbl) => MergeEff(Eff(true, false), ExprEffects(e, tbl));
    se_ex: (ExprStmt(e), tbl) => ExprEffects(e, tbl);
    se_bk: (BlockStmt(b), tbl) => BlockEffects(b, tbl);
    se_if: (IfOnly(c, t), tbl) => MergeEff(ExprEffects(c, tbl), StmtEffects(t, tbl));
    se_ife: (IfElse(c, t, e), tbl) =>
        MergeEff(ExprEffects(c, tbl), MergeEff(StmtEffects(t, tbl), StmtEffects(e, tbl)));
}

#[k::function(total, internal)]
pub fn ExprEffects(e: Term<CompactExpr>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for ExprEffects;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use EffectPairCtor::*;

    ee_tern: (Ternary(c, t, f), tbl) =>
        MergeEff(ExprEffects(c, tbl), MergeEff(ExprEffects(t, tbl), ExprEffects(f, tbl)));
    ee_or: (Or(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_and: (And(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_eq: (Eq(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_neq: (Neq(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_lt: (Lt(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_le: (Le(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_gt: (Gt(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_ge: (Ge(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_cast: (Cast(x, _), tbl) => ExprEffects(x, tbl);
    ee_add: (Add(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_sub: (Sub(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_mul: (Mul(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_not: (Not(x), tbl) => ExprEffects(x, tbl);
    ee_neg: (Neg(x), tbl) => ExprEffects(x, tbl);
    ee_idx: (Index(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_meth: (MethodCall(_, _, args), tbl) =>
        MergeEff(Eff(true, false), ExprListEffects(args, tbl));
    ee_call: (Call(id, args), tbl) =>
        MergeEff(ExprListEffects(args, tbl), CalleeEffects(IdToStr(id), tbl));
    ee_var: (VarRef(id), tbl) => VarRefEffects(IdToStr(id), tbl);
    ee_tup: (TupleLit(es), tbl) => ExprElemsEffects(es, tbl);
    ee_assert: (AssertExpr(c, m), tbl) => MergeEff(ExprEffects(c, tbl), ExprEffects(m, tbl));
    ee_disc: (DiscloseExpr(x), tbl) => ExprEffects(x, tbl);
    #[k::equation(owise)]
    ee_leaf: (_, _) => Eff(false, false);
}

#[k::function(total, internal)]
pub fn ExprListEffects(es: Term<ArgGroup>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for ExprListEffects;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use EffectPairCtor::*;
    ele_empty: (EmptyArgs(), _) => Eff(false, false);
    ele_nonempty: (Args(xs), tbl) => ExprElemsEffects(xs, tbl);
}

#[k::function(total, internal)]
pub fn ExprElemsEffects(es: Term<ExprElems>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for ExprElemsEffects;
    use crate::syntax::exprs::ExprElemsSyntax::*;
    eee_cons: (Cons(h, t), tbl) => MergeEff(ExprEffects(h, tbl), ExprElemsEffects(t, tbl));
    #[k::equation(owise)]
    eee_single: (e, tbl) => ExprEffects(e, tbl);
}

#[k::function(total, internal)]
pub fn VarRefEffects(name: Term<String>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for VarRefEffects;
    use DeclTableCtor::*;
    use EffectPairCtor::*;
    vre_go: (name, Decls(leds, _, _)) => Eff(IsOptTypeSome(LookupLedger(name, leds)), false);
}

#[k::function(total, internal)]
pub fn CalleeEffects(name: Term<String>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for CalleeEffects;
    use DeclTableCtor::*;
    ceff_go: (name, Decls(l, w, c)) =>
        CalleeEffectsFound(LookupCircuit(name, c), LookupWitness(name, w), Decls(l, w, c));
}

#[k::function(total, internal)]
pub fn CalleeEffectsFound(
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    tbl: Term<DeclTable>,
) -> Term<EffectPair>;

k::equations! {
    for CalleeEffectsFound;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use EffectPairCtor::*;
    cef_cir: (SomeCir(_, _, _, _, body), _, tbl) => BlockEffects(body, tbl);
    cef_wit: (NoCir(), SomeWit(_, _), _) => Eff(false, true);
    #[k::equation(owise)]
    cef_none: (_, _, _) => Eff(false, false);
}
