//! Declaration table, module & import expansion, `export { ... }`, and Phase 1 collection (M2.2).

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::type_res::{
    BindGenericArgs, ConvertEnumVariants, ConvertGParamList, GParamIsEmpty, GParamList,
    GParamListCtor, GParamListOrErr, GParamListOrErrCtor, GenericEnv, GenericEnvCtor,
    GenericEnvOrErr, GenericEnvOrErrCtor, IsOptTypeDeclSome, LookupTypeDecl, MarkTypeDeclExported,
    NameListPrefix, OptTypeDecl, OptTypeDeclCtor, ResolveStructBody, ResolveType, ResolveValueType,
    TypeDeclEnv, TypeDeclEnvCtor,
};
use crate::semantics::values::{
    CNameList, CNameListCtor, CType, CTypeCtor, CheckPragma, ErrOrOk, ErrOrOkCtor,
    FieldTyListOrErr, FieldTyListOrErrCtor, IdToStr, NameListHasDup, TypeOrErr, TypeOrErrCtor,
};
use crate::syntax::decls::{
    CompactDecl, CompactProgram, DeclSeq, IdListElems, ImportItem, ImportItemElems, ModuleBody,
    Param, ParamElems, ParamGroup, StructBody,
};
use crate::syntax::stmts::CompactBlock;
use crate::syntax::types::{CompactType, GenericArgList};

k::sorts! {
    ParamSigList: KResult;
    ParamSigListOrErr: KResult;

    LedgerEnv: KResult;
    WitnessEnv: KResult;
    CircuitEnv: KResult;
    ModuleEnv: KResult;
    CtorOpt: KResult;
    DeclTable: KResult;
    DeclTableOrErr: KResult;

    OptLedger: KResult;
    OptWitness: KResult;
    OptCircuit: KResult;
    OptModule: KResult;

    ImportFilter: KResult;
    ImportRenameList: KResult;
    OptString: KResult;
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
    #[k::syntax("#ledCons ( {name} , {ty} , {sealed} , {exported} , {tail} )")]
    LedCons {
        name: String,
        ty: CType,
        sealed: Bool,
        exported: Bool,
        tail: LedgerEnv,
    },
}

#[k::constructors(sort = WitnessEnv, result = k::KResult, internal)]
pub enum WitnessEnvCtor {
    #[k::syntax("#witNil")]
    WitNil(),
    #[k::syntax("#witCons ( {name} , {exported} , {gparams} , {params} , {ret} , {cap_genv} , {tail} )")]
    WitCons {
        name: String,
        exported: Bool,
        gparams: GParamList,
        params: ParamGroup,
        ret: CompactType,
        cap_genv: GenericEnv,
        tail: WitnessEnv,
    },
}

#[k::constructors(sort = CircuitEnv, result = k::KResult, internal)]
pub enum CircuitEnvCtor {
    #[k::syntax("#cirNil")]
    CirNil(),
    #[k::syntax("#cirCons ( {name} , {exported} , {pure} , {gparams} , {params} , {ret} , {body} , {cap_genv} , {tail} )")]
    CirCons {
        name: String,
        exported: Bool,
        pure: Bool,
        gparams: GParamList,
        params: ParamGroup,
        ret: CompactType,
        body: CompactBlock,
        cap_genv: GenericEnv,
        tail: CircuitEnv,
    },
}

#[k::constructors(sort = ModuleEnv, result = k::KResult, internal)]
pub enum ModuleEnvCtor {
    #[k::syntax("#modNil")]
    ModNil(),
    #[k::syntax("#modCons ( {name} , {exported} , {gparams} , {body} , {tail} )")]
    ModCons {
        name: String,
        exported: Bool,
        gparams: GParamList,
        body: ModuleBody,
        tail: ModuleEnv,
    },
}

#[k::constructors(sort = CtorOpt, result = k::KResult, internal)]
pub enum CtorOptCtor {
    #[k::syntax("#noCtor")]
    NoCtor(),
    #[k::syntax("#someCtor ( {params} , {body} )")]
    SomeCtor { params: ParamGroup, body: CompactBlock },
}

#[k::constructors(sort = DeclTable, result = k::KResult, internal)]
pub enum DeclTableCtor {
    #[k::syntax("#decls ( {tdecls} , {mods} , {ledgers} , {ctor} , {witnesses} , {circuits} , {stdlib} )")]
    Decls {
        tdecls: TypeDeclEnv,
        mods: ModuleEnv,
        ledgers: LedgerEnv,
        ctor: CtorOpt,
        witnesses: WitnessEnv,
        circuits: CircuitEnv,
        stdlib: Bool,
    },
}

#[k::constructors(sort = DeclTableOrErr, result = k::KResult, internal)]
pub enum DeclTableOrErrCtor {
    #[k::syntax("#okDecls ( {tbl} )")]
    OkDecls { tbl: DeclTable },
    #[k::syntax("#errDecls ( {msg} )")]
    ErrDecls { msg: String },
}

#[k::constructors(sort = OptLedger, result = k::KResult, internal)]
pub enum OptLedgerCtor {
    #[k::syntax("#noLed")]
    NoLed(),
    #[k::syntax("#someLed ( {ty} , {sealed} )")]
    SomeLed { ty: CType, sealed: Bool },
}

#[k::constructors(sort = OptWitness, result = k::KResult, internal)]
pub enum OptWitnessCtor {
    #[k::syntax("#noWit")]
    NoWit(),
    #[k::syntax("#someWit ( {gparams} , {params} , {ret} , {cap_genv} )")]
    SomeWit {
        gparams: GParamList,
        params: ParamGroup,
        ret: CompactType,
        cap_genv: GenericEnv,
    },
}

#[k::constructors(sort = OptCircuit, result = k::KResult, internal)]
pub enum OptCircuitCtor {
    #[k::syntax("#noCir")]
    NoCir(),
    #[k::syntax("#someCir ( {exported} , {pure} , {gparams} , {params} , {ret} , {body} , {cap_genv} )")]
    SomeCir {
        exported: Bool,
        pure: Bool,
        gparams: GParamList,
        params: ParamGroup,
        ret: CompactType,
        body: CompactBlock,
        cap_genv: GenericEnv,
    },
}

#[k::constructors(sort = OptModule, result = k::KResult, internal)]
pub enum OptModuleCtor {
    #[k::syntax("#noMod")]
    NoMod(),
    #[k::syntax("#someMod ( {gparams} , {body} )")]
    SomeMod { gparams: GParamList, body: ModuleBody },
}

#[k::constructors(sort = ImportFilter, result = k::KResult, internal)]
pub enum ImportFilterCtor {
    #[k::syntax("#impAll")]
    ImpAll(),
    #[k::syntax("#impOnly ( {renames} )")]
    ImpOnly { renames: ImportRenameList },
}

#[k::constructors(sort = ImportRenameList, result = k::KResult, internal)]
pub enum ImportRenameListCtor {
    #[k::syntax("#irNil")]
    IrNil(),
    #[k::syntax("#irCons ( {orig} , {alias} , {tail} )")]
    IrCons { orig: String, alias: String, tail: ImportRenameList },
}

#[k::constructors(sort = OptString, result = k::KResult, internal)]
pub enum OptStringCtor {
    #[k::syntax("#noStr")]
    NoStr(),
    #[k::syntax("#someStr ( {s} )")]
    SomeStr { s: String },
}

// ============================================================================
// Environment lookups & helpers
// ============================================================================

#[k::function(total, internal)]
pub fn EmptyDeclTable() -> Term<DeclTable> {
    DeclTableCtor::Decls(
        TypeDeclEnvCtor::TdNil(),
        ModuleEnvCtor::ModNil(),
        LedgerEnvCtor::LedNil(),
        CtorOptCtor::NoCtor(),
        WitnessEnvCtor::WitNil(),
        CircuitEnvCtor::CirNil(),
        false,
    )
}

#[k::function(total, internal)]
pub fn LookupLedger(name: Term<String>, env: Term<LedgerEnv>) -> Term<OptLedger>;

k::equations! {
    for LookupLedger;
    use LedgerEnvCtor::*;
    use OptLedgerCtor::*;
    ll_nil: (_, LedNil()) => NoLed();
    ll_cons: (n, LedCons(k, ty, sealed, _, t)) => LookupLedgerStep(n, k, ty, sealed, t);
}

#[k::function(total, internal)]
pub fn LookupLedgerStep(
    n: Term<String>,
    k: Term<String>,
    ty: Term<CType>,
    sealed: Term<Bool>,
    t: Term<LedgerEnv>,
) -> Term<OptLedger> {
    if n.eq::<String>(k) {
        OptLedgerCtor::SomeLed(ty, sealed)
    } else {
        LookupLedger(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupLedgerOrKernel(name: Term<String>, tbl: Term<DeclTable>) -> Term<OptLedger>;

k::equations! {
    for LookupLedgerOrKernel;
    use DeclTableCtor::*;
    llok_go: (n, Decls(_, _, leds, _, _, _, std)) => LookupLedgerOrKernelStep(n, leds, std);
}

#[k::function(total, internal)]
pub fn LookupLedgerOrKernelStep(
    name: Term<String>,
    leds: Term<LedgerEnv>,
    std: Term<Bool>,
) -> Term<OptLedger> {
    if std && name.eq::<String>("kernel") {
        OptLedgerCtor::SomeLed(CTypeCtor::TKernel(), false)
    } else {
        LookupLedger(name, leds)
    }
}

#[k::function(total, internal)]
pub fn LookupWitness(name: Term<String>, env: Term<WitnessEnv>) -> Term<OptWitness>;

k::equations! {
    for LookupWitness;
    use WitnessEnvCtor::*;
    use OptWitnessCtor::*;
    lw_nil: (_, WitNil()) => NoWit();
    lw_cons: (n, WitCons(k, _, gps, ps, r, cg, t)) => LookupWitnessStep(n, k, gps, ps, r, cg, t);
}

#[k::function(total, internal)]
pub fn LookupWitnessStep(
    n: Term<String>,
    k: Term<String>,
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    r: Term<CompactType>,
    cg: Term<GenericEnv>,
    t: Term<WitnessEnv>,
) -> Term<OptWitness> {
    if n.eq::<String>(k) {
        OptWitnessCtor::SomeWit(gps, ps, r, cg)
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
    lc_cons: (n, CirCons(k, e, p, gps, ps, r, b, cg, t)) =>
        LookupCircuitStep(n, k, e, p, gps, ps, r, b, cg, t);
}

#[k::function(total, internal)]
pub fn LookupCircuitStep(
    n: Term<String>,
    k: Term<String>,
    e: Term<Bool>,
    p: Term<Bool>,
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    r: Term<CompactType>,
    b: Term<CompactBlock>,
    cg: Term<GenericEnv>,
    t: Term<CircuitEnv>,
) -> Term<OptCircuit> {
    if n.eq::<String>(k) {
        OptCircuitCtor::SomeCir(e, p, gps, ps, r, b, cg)
    } else {
        LookupCircuit(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupModule(name: Term<String>, env: Term<ModuleEnv>) -> Term<OptModule>;

k::equations! {
    for LookupModule;
    use ModuleEnvCtor::*;
    use OptModuleCtor::*;
    lm_nil: (_, ModNil()) => NoMod();
    lm_cons: (n, ModCons(k, _, gps, b, t)) => LookupModuleStep(n, k, gps, b, t);
}

#[k::function(total, internal)]
pub fn LookupModuleStep(
    n: Term<String>,
    k: Term<String>,
    gps: Term<GParamList>,
    b: Term<ModuleBody>,
    t: Term<ModuleEnv>,
) -> Term<OptModule> {
    if n.eq::<String>(k) {
        OptModuleCtor::SomeMod(gps, b)
    } else {
        LookupModule(n, t)
    }
}

#[k::function(total, internal)]
pub fn IsOptLedSome(o: Term<OptLedger>) -> Term<Bool>;

k::equations! {
    for IsOptLedSome;
    use OptLedgerCtor::*;
    iols_no: NoLed() => false;
    iols_yes: SomeLed(_, _) => true;
}

#[k::function(total, internal)]
pub fn IsOptWitSome(o: Term<OptWitness>) -> Term<Bool>;

k::equations! {
    for IsOptWitSome;
    use OptWitnessCtor::*;
    iows_no: NoWit() => false;
    iows_yes: SomeWit(_, _, _, _) => true;
}

#[k::function(total, internal)]
pub fn IsOptCirSome(o: Term<OptCircuit>) -> Term<Bool>;

k::equations! {
    for IsOptCirSome;
    use OptCircuitCtor::*;
    iocs_no: NoCir() => false;
    iocs_yes: SomeCir(_, _, _, _, _, _, _) => true;
}

#[k::function(total, internal)]
pub fn IsOptModSome(o: Term<OptModule>) -> Term<Bool>;

k::equations! {
    for IsOptModSome;
    use OptModuleCtor::*;
    ioms_no: NoMod() => false;
    ioms_yes: SomeMod(_, _) => true;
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
pub fn ParamsToNameList(ps: Term<ParamSigList>) -> Term<CNameList>;

k::equations! {
    for ParamsToNameList;
    use ParamSigListCtor::*;
    use CNameListCtor::*;
    ptnl_nil: PsNil() => NmNil();
    ptnl_cons: PsCons(n, _, t) => NmCons(n, ParamsToNameList(t));
}

#[k::function(total, internal)]
pub fn ResolveParams(
    ps: Term<ParamGroup>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ParamSigListOrErr>;

k::equations! {
    for ResolveParams;
    use crate::syntax::decls::ParamGroupSyntax::*;
    use ParamSigListCtor::*;
    use ParamSigListOrErrCtor::*;

    rp_empty: (EmptyParams(), _, _, _) => OkPs(PsNil());
    rp_nonempty: (Params(es), genv, td, std) => ResolveParamElems(es, genv, td, std);
}

#[k::function(total, internal)]
pub fn ResolveParamElems(
    es: Term<ParamElems>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ParamSigListOrErr>;

k::equations! {
    for ResolveParamElems;
    use crate::syntax::decls::ParamElemsSyntax::*;
    use ParamSigListCtor::*;
    use ParamSigListOrErrCtor::*;

    rpe_cons: (Cons(p, t), genv, td, std) =>
        ConsParamSig(p, ResolveParamElems(t, genv, td, std), genv, td, std);
    #[k::equation(owise)]
    rpe_single: (p, genv, td, std) => ConsParamSig(p, OkPs(PsNil()), genv, td, std);
}

#[k::function(total, internal)]
pub fn ConsParamSig(
    p: Term<Param>,
    rest: Term<ParamSigListOrErr>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ParamSigListOrErr>;

k::equations! {
    for ConsParamSig;
    use crate::syntax::decls::ParamSyntax::*;
    use ParamSigListOrErrCtor::*;

    cps_err: (_, ErrPs(msg), _, _, _) => ErrPs(msg);
    cps_ok: (ParamDecl(name, ty), OkPs(tail), genv, td, std) =>
        ConsParamSigResolved(IdToStr(name), ResolveValueType(ty, genv, td, std), tail);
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

// ============================================================================
// Phase 1: Declaration collection & module/import expansion
// ============================================================================

#[k::function(total, internal)]
pub fn CollectProgram(prog: Term<CompactProgram>) -> Term<DeclTableOrErr>;

k::equations! {
    for CollectProgram;
    use crate::syntax::decls::CompactProgramSyntax::*;
    cp_go: Program(ds) =>
        FinishCollectProgram(CollectDeclSeq(ds, GenericEnvCtor::GEnvNil(), EmptyDeclTable(), 16));
}

#[k::function(total, internal)]
pub fn FinishCollectProgram(res: Term<DeclTableOrErr>) -> Term<DeclTableOrErr>;

k::equations! {
    for FinishCollectProgram;
    use DeclTableOrErrCtor::*;
    fcp_err: ErrDecls(msg) => ErrDecls(msg);
    fcp_ok: OkDecls(tbl) => ValidateAllDecls(tbl);
}

/// Validate all non-generic type declarations, witnesses, and circuits so invalid types
/// are caught even if a declaration is never called.
#[k::function(total, internal)]
pub fn ValidateAllDecls(tbl: Term<DeclTable>) -> Term<DeclTableOrErr>;

k::equations! {
    for ValidateAllDecls;
    use DeclTableCtor::*;
    vad_go: Decls(td, mods, leds, ctor, wits, cirs, std) =>
        FinishValidateAllDecls(
            ValidateTypeDecls(td, td, std),
            ValidateWitnessDecls(wits, td, std),
            ValidateCircuitHeaders(cirs, td, std),
            ValidateCtorHeader(ctor, td, std),
            Decls(td, mods, leds, ctor, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn FinishValidateAllDecls(
    r1: Term<ErrOrOk>,
    r2: Term<ErrOrOk>,
    r3: Term<ErrOrOk>,
    r4: Term<ErrOrOk>,
    tbl: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for FinishValidateAllDecls;
    use ErrOrOkCtor::*;
    use DeclTableOrErrCtor::*;
    fvad_e1: (ErrMsg(msg), _, _, _, _) => ErrDecls(msg);
    fvad_e2: (OkUnit(), ErrMsg(msg), _, _, _) => ErrDecls(msg);
    fvad_e3: (OkUnit(), OkUnit(), ErrMsg(msg), _, _) => ErrDecls(msg);
    fvad_e4: (OkUnit(), OkUnit(), OkUnit(), ErrMsg(msg), _) => ErrDecls(msg);
    fvad_ok: (OkUnit(), OkUnit(), OkUnit(), OkUnit(), tbl) => OkDecls(tbl);
}

#[k::function(total, internal)]
pub fn ValidateTypeDecls(
    cur: Term<TypeDeclEnv>,
    all_td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ErrOrOk>;

k::equations! {
    for ValidateTypeDecls;
    use TypeDeclEnvCtor::*;
    use ErrOrOkCtor::*;
    vtd_nil: (TdNil(), _, _) => OkUnit();
    vtd_enum: (TdEnum(_, _, _, _, t), all, std) => ValidateTypeDecls(t, all, std);
    vtd_struct: (TdStruct(_, _, _, gps, body, cg, t), all, std) =>
        ValidateOneStruct(gps, body, cg, all, std, ValidateTypeDecls(t, all, std));
    vtd_alias: (TdAlias(_, _, gps, rhs, cg, t), all, std) =>
        ValidateOneAlias(gps, rhs, cg, all, std, ValidateTypeDecls(t, all, std));
    vtd_nt: (TdNewType(_, _, _, gps, rhs, cg, t), all, std) =>
        ValidateOneNewType(gps, rhs, cg, all, std, ValidateTypeDecls(t, all, std));
}

#[k::function(total, internal)]
pub fn ValidateOneStruct(
    gps: Term<GParamList>,
    body: Term<StructBody>,
    cg: Term<GenericEnv>,
    all: Term<TypeDeclEnv>,
    std: Term<Bool>,
    rest: Term<ErrOrOk>,
) -> Term<ErrOrOk> {
    if !GParamIsEmpty(gps) {
        rest
    } else {
        CheckFtResThen(ResolveStructBody(body, cg, all, std, 32), rest)
    }
}

#[k::function(total, internal)]
pub fn CheckFtResThen(res: Term<FieldTyListOrErr>, next: Term<ErrOrOk>) -> Term<ErrOrOk>;

k::equations! {
    for CheckFtResThen;
    use FieldTyListOrErrCtor::*;
    use ErrOrOkCtor::*;
    cftrt_err: (ErrFtList(msg), _) => ErrMsg(msg);
    cftrt_ok: (OkFtList(_), next) => next;
}

#[k::function(total, internal)]
pub fn ValidateOneAlias(
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    all: Term<TypeDeclEnv>,
    std: Term<Bool>,
    rest: Term<ErrOrOk>,
) -> Term<ErrOrOk> {
    if !GParamIsEmpty(gps) {
        rest
    } else {
        CheckTyResThen(ResolveType(rhs, cg, all, std), rest)
    }
}

#[k::function(total, internal)]
pub fn ValidateOneNewType(
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    all: Term<TypeDeclEnv>,
    std: Term<Bool>,
    rest: Term<ErrOrOk>,
) -> Term<ErrOrOk> {
    if !GParamIsEmpty(gps) {
        rest
    } else {
        CheckTyResThen(ResolveValueType(rhs, cg, all, std), rest)
    }
}

#[k::function(total, internal)]
pub fn CheckTyResThen(res: Term<TypeOrErr>, next: Term<ErrOrOk>) -> Term<ErrOrOk>;

k::equations! {
    for CheckTyResThen;
    use TypeOrErrCtor::*;
    use ErrOrOkCtor::*;
    ctrt_err: (ErrTy(msg), _) => ErrMsg(msg);
    ctrt_ok: (OkTy(_), next) => next;
}

#[k::function(total, internal)]
pub fn CheckPsResThen(res: Term<ParamSigListOrErr>, next: Term<ErrOrOk>) -> Term<ErrOrOk>;

k::equations! {
    for CheckPsResThen;
    use ParamSigListOrErrCtor::*;
    use ErrOrOkCtor::*;
    cprt_err: (ErrPs(msg), _) => ErrMsg(msg);
    cprt_ok: (OkPs(_), next) => next;
}

#[k::function(total, internal)]
pub fn ValidateWitnessDecls(
    wits: Term<WitnessEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ErrOrOk>;

k::equations! {
    for ValidateWitnessDecls;
    use WitnessEnvCtor::*;
    use ErrOrOkCtor::*;
    vwd_nil: (WitNil(), _, _) => OkUnit();
    vwd_cons: (WitCons(_, _, gps, ps, ret, cg, t), td, std) =>
        ValidateOneCallableHeader(gps, ps, ret, cg, td, std, ValidateWitnessDecls(t, td, std));
}

#[k::function(total, internal)]
pub fn ValidateCircuitHeaders(
    cirs: Term<CircuitEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ErrOrOk>;

k::equations! {
    for ValidateCircuitHeaders;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    vch_nil: (CirNil(), _, _) => OkUnit();
    vch_cons: (CirCons(_, exp, _, gps, ps, ret, _, cg, t), td, std) =>
        ValidateOneCircuitHeader(exp, gps, ps, ret, cg, td, std, ValidateCircuitHeaders(t, td, std));
}

#[k::function(total, internal)]
pub fn ValidateOneCircuitHeader(
    exp: Term<Bool>,
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    cg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    next: Term<ErrOrOk>,
) -> Term<ErrOrOk> {
    if exp && !GParamIsEmpty(gps) {
        ErrOrOkCtor::ErrMsg("exported circuit cannot have generic parameters")
    } else {
        ValidateOneCallableHeader(gps, ps, ret, cg, td, std, next)
    }
}

#[k::function(total, internal)]
pub fn ValidateOneCallableHeader(
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    cg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    next: Term<ErrOrOk>,
) -> Term<ErrOrOk> {
    if !GParamIsEmpty(gps) {
        next
    } else {
        CheckPsResThen(
            ResolveParams(ps, cg, td, std),
            CheckTyResThen(ResolveValueType(ret, cg, td, std), next),
        )
    }
}

#[k::function(total, internal)]
pub fn ValidateCtorHeader(
    ctor: Term<CtorOpt>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ErrOrOk>;

k::equations! {
    for ValidateCtorHeader;
    use CtorOptCtor::*;
    use ErrOrOkCtor::*;
    vctor_none: (NoCtor(), _, _) => OkUnit();
    vctor_some: (SomeCtor(ps, _), td, std) =>
        CheckPsResThen(ResolveParams(ps, GenericEnvCtor::GEnvNil(), td, std), OkUnit());
}

// ============================================================================
// Recursive declaration sequence collection
// ============================================================================

#[k::function(total, internal)]
pub fn CollectDeclSeq(
    ds: Term<DeclSeq>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for CollectDeclSeq;
    use crate::syntax::decls::DeclSeqSyntax::*;
    cds_cons: (Cons(h, t), genv, acc, fuel) =>
        CollectDeclThen(CollectDecl(h, genv, acc, fuel), t, genv, fuel);
    #[k::equation(owise)]
    cds_single: (d, genv, acc, fuel) => CollectDecl(d, genv, acc, fuel);
}

#[k::function(total, internal)]
pub fn CollectDeclThen(
    res: Term<DeclTableOrErr>,
    rest: Term<DeclSeq>,
    genv: Term<GenericEnv>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for CollectDeclThen;
    use DeclTableOrErrCtor::*;
    cdt_err: (ErrDecls(msg), _, _, _) => ErrDecls(msg);
    cdt_ok: (OkDecls(tbl), rest, genv, fuel) => CollectDeclSeq(rest, genv, tbl, fuel);
}

#[k::function(total, internal)]
pub fn CollectDecl(
    d: Term<CompactDecl>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for CollectDecl;
    use crate::syntax::decls::CompactDeclSyntax::*;
    use GParamListCtor::*;
    use GParamListOrErrCtor::*;
    use ImportFilterCtor::*;

    cd_pragma: (PragmaDecl(name, ver), _, acc, _) =>
        ApplyPragmaCheck(CheckPragma(name, ver), acc);

    // Imports
    cd_imp: (ImportDecl(name), genv, acc, fuel) =>
        ApplyImportNoArgs(IdToStr(name), ImpAll(), "", genv, acc, fuel);
    cd_imp_g: (ImportGenericDecl(name, gargs), genv, acc, fuel) =>
        ApplyImportWithArgs(IdToStr(name), gargs, ImpAll(), "", genv, acc, fuel);
    cd_imp_p: (ImportPrefixDecl(name, pfx), genv, acc, fuel) =>
        ApplyImportNoArgs(IdToStr(name), ImpAll(), IdToStr(pfx), genv, acc, fuel);
    cd_imp_gp: (ImportGenericPrefixDecl(name, gargs, pfx), genv, acc, fuel) =>
        ApplyImportWithArgs(IdToStr(name), gargs, ImpAll(), IdToStr(pfx), genv, acc, fuel);
    cd_imp_s: (ImportSelectDecl(items, name), genv, acc, fuel) =>
        ApplyImportNoArgs(IdToStr(name), ImpOnly(ConvertImportItems(items)), "", genv, acc, fuel);
    cd_imp_sg: (ImportSelectGenericDecl(items, name, gargs), genv, acc, fuel) =>
        ApplyImportWithArgs(
            IdToStr(name),
            gargs,
            ImpOnly(ConvertImportItems(items)),
            "",
            genv,
            acc,
            fuel,
        );
    cd_imp_sp: (ImportSelectPrefixDecl(items, name, pfx), genv, acc, fuel) =>
        ApplyImportNoArgs(
            IdToStr(name),
            ImpOnly(ConvertImportItems(items)),
            IdToStr(pfx),
            genv,
            acc,
            fuel,
        );
    cd_imp_sgp: (ImportSelectGenericPrefixDecl(items, name, gargs, pfx), genv, acc, fuel) =>
        ApplyImportWithArgs(
            IdToStr(name),
            gargs,
            ImpOnly(ConvertImportItems(items)),
            IdToStr(pfx),
            genv,
            acc,
            fuel,
        );

    // Export lists
    cd_exp_list: (ExportListDecl(names), _, acc, _) => ApplyExportList(names, acc);
    cd_exp_list_ns: (ExportListNoSemiDecl(names), _, acc, _) => ApplyExportList(names, acc);

    // Modules
    cd_mod: (ModuleDecl(name, body), _, acc, _) =>
        AddModuleDecl(IdToStr(name), false, OkGp(GpNil()), body, acc);
    cd_emod: (ExportModuleDecl(name, body), _, acc, _) =>
        AddModuleDecl(IdToStr(name), true, OkGp(GpNil()), body, acc);
    cd_gmod: (GenericModuleDecl(name, gps, body), _, acc, _) =>
        AddModuleDecl(IdToStr(name), false, ConvertGParamList(gps), body, acc);
    cd_egmod: (ExportGenericModuleDecl(name, gps, body), _, acc, _) =>
        AddModuleDecl(IdToStr(name), true, ConvertGParamList(gps), body, acc);

    // Structs
    cd_struct: (StructDecl(name, body), genv, acc, _) =>
        AddStructDecl(IdToStr(name), false, OkGp(GpNil()), body, genv, acc);
    cd_estruct: (ExportStructDecl(name, body), genv, acc, _) =>
        AddStructDecl(IdToStr(name), true, OkGp(GpNil()), body, genv, acc);
    cd_gstruct: (GenericStructDecl(name, gps, body), genv, acc, _) =>
        AddStructDecl(IdToStr(name), false, ConvertGParamList(gps), body, genv, acc);
    cd_egstruct: (ExportGenericStructDecl(name, gps, body), genv, acc, _) =>
        AddStructDecl(IdToStr(name), true, ConvertGParamList(gps), body, genv, acc);

    // Enums
    cd_enum: (EnumDecl(name, vs), _, acc, _) =>
        AddEnumDecl(IdToStr(name), false, ConvertEnumVariants(vs), acc);
    cd_eenum: (ExportEnumDecl(name, vs), _, acc, _) =>
        AddEnumDecl(IdToStr(name), true, ConvertEnumVariants(vs), acc);

    // Type aliases & newtypes
    cd_alias: (TypeAliasDecl(name, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), false, false, OkGp(GpNil()), ty, genv, acc);
    cd_ealias: (ExportTypeAliasDecl(name, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), true, false, OkGp(GpNil()), ty, genv, acc);
    cd_galias: (GenericTypeAliasDecl(name, gps, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), false, false, ConvertGParamList(gps), ty, genv, acc);
    cd_egalias: (ExportGenericTypeAliasDecl(name, gps, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), true, false, ConvertGParamList(gps), ty, genv, acc);
    cd_nt: (NewTypeDecl(name, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), false, true, OkGp(GpNil()), ty, genv, acc);
    cd_ent: (ExportNewTypeDecl(name, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), true, true, OkGp(GpNil()), ty, genv, acc);
    cd_gnt: (GenericNewTypeDecl(name, gps, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), false, true, ConvertGParamList(gps), ty, genv, acc);
    cd_egnt: (ExportGenericNewTypeDecl(name, gps, ty), genv, acc, _) =>
        AddAliasDecl(IdToStr(name), true, true, ConvertGParamList(gps), ty, genv, acc);

    // Ledgers
    cd_led: (LedgerDecl(name, ty), genv, acc, _) =>
        AddLedgerDecl(IdToStr(name), false, false, ty, genv, acc);
    cd_eled: (ExportLedgerDecl(name, ty), genv, acc, _) =>
        AddLedgerDecl(IdToStr(name), true, false, ty, genv, acc);
    cd_sled: (SealedLedgerDecl(name, ty), genv, acc, _) =>
        AddLedgerDecl(IdToStr(name), false, true, ty, genv, acc);
    cd_esled: (ExportSealedLedgerDecl(name, ty), genv, acc, _) =>
        AddLedgerDecl(IdToStr(name), true, true, ty, genv, acc);

    // Constructor
    cd_ctor: (ConstructorDecl(ps, body), _, acc, _) => AddConstructorDecl(ps, body, acc);

    // Witnesses
    cd_wit: (WitnessDecl(name, ps, ret), genv, acc, _) =>
        AddWitnessDecl(IdToStr(name), false, OkGp(GpNil()), ps, ret, genv, acc);
    cd_ewit: (ExportWitnessDecl(name, ps, ret), genv, acc, _) =>
        AddWitnessDecl(IdToStr(name), true, OkGp(GpNil()), ps, ret, genv, acc);
    cd_gwit: (GenericWitnessDecl(name, gps, ps, ret), genv, acc, _) =>
        AddWitnessDecl(IdToStr(name), false, ConvertGParamList(gps), ps, ret, genv, acc);
    cd_egwit: (ExportGenericWitnessDecl(name, gps, ps, ret), genv, acc, _) =>
        AddWitnessDecl(IdToStr(name), true, ConvertGParamList(gps), ps, ret, genv, acc);

    // Circuits
    cd_cir: (CircuitDecl(name, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), false, false, OkGp(GpNil()), ps, ret, body, genv, acc);
    cd_pcir: (PureCircuitDecl(name, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), false, true, OkGp(GpNil()), ps, ret, body, genv, acc);
    cd_ecir: (ExportCircuitDecl(name, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), true, false, OkGp(GpNil()), ps, ret, body, genv, acc);
    cd_epcir: (ExportPureCircuitDecl(name, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), true, true, OkGp(GpNil()), ps, ret, body, genv, acc);
    cd_gcir: (GenericCircuitDecl(name, gps, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), false, false, ConvertGParamList(gps), ps, ret, body, genv, acc);
    cd_pgcir: (PureGenericCircuitDecl(name, gps, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), false, true, ConvertGParamList(gps), ps, ret, body, genv, acc);
    cd_egcir: (ExportGenericCircuitDecl(name, gps, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), true, false, ConvertGParamList(gps), ps, ret, body, genv, acc);
    cd_epgcir: (ExportPureGenericCircuitDecl(name, gps, ps, ret, body), genv, acc, _) =>
        AddCircuitDecl(IdToStr(name), true, true, ConvertGParamList(gps), ps, ret, body, genv, acc);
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

// ============================================================================
// Adding individual declarations to DeclTable
// ============================================================================

#[k::function(total, internal)]
pub fn AddModuleDecl(
    name: Term<String>,
    exported: Term<Bool>,
    gps: Term<GParamListOrErr>,
    body: Term<ModuleBody>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddModuleDecl;
    use GParamListOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;
    amd_err: (_, _, ErrGp(msg), _, _) => ErrDecls(msg);
    amd_ok: (name, exp, OkGp(gp), body, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        AddModuleDeclCheck(name, exp, gp, body, td, mods, leds, ctor, wits, cirs, std);
}

#[k::function(total, internal)]
pub fn AddModuleDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    gp: Term<GParamList>,
    body: Term<ModuleBody>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if IsOptModSome(LookupModule(name, mods)) {
        DeclTableOrErrCtor::ErrDecls("duplicate module declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            td,
            ModuleEnvCtor::ModCons(name, exp, gp, body, mods),
            leds,
            ctor,
            wits,
            cirs,
            std,
        ))
    }
}

#[k::function(total, internal)]
pub fn AddStructDecl(
    name: Term<String>,
    exported: Term<Bool>,
    gps: Term<GParamListOrErr>,
    body: Term<StructBody>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddStructDecl;
    use GParamListOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;
    asd_err: (_, _, ErrGp(msg), _, _, _) => ErrDecls(msg);
    asd_ok: (name, exp, OkGp(gp), body, genv, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        AddStructDeclCheck(name, exp, gp, body, genv, td, mods, leds, ctor, wits, cirs, std);
}

#[k::function(total, internal)]
pub fn AddStructDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    gp: Term<GParamList>,
    body: Term<StructBody>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if IsOptTypeDeclSome(LookupTypeDecl(name, td)) {
        DeclTableOrErrCtor::ErrDecls("duplicate type declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            TypeDeclEnvCtor::TdStruct(name, name, exp, gp, body, genv, td),
            mods,
            leds,
            ctor,
            wits,
            cirs,
            std,
        ))
    }
}

#[k::function(total, internal)]
pub fn AddEnumDecl(
    name: Term<String>,
    exported: Term<Bool>,
    vs: Term<CNameList>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddEnumDecl;
    use DeclTableCtor::*;
    aed_go: (name, exp, vs, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        AddEnumDeclCheck(name, exp, vs, td, mods, leds, ctor, wits, cirs, std);
}

#[k::function(total, internal)]
pub fn AddEnumDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    vs: Term<CNameList>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if NameListHasDup(vs) {
        DeclTableOrErrCtor::ErrDecls("duplicate enum variant name")
    } else if IsOptTypeDeclSome(LookupTypeDecl(name, td)) {
        DeclTableOrErrCtor::ErrDecls("duplicate type declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            TypeDeclEnvCtor::TdEnum(name, name, exp, vs, td),
            mods,
            leds,
            ctor,
            wits,
            cirs,
            std,
        ))
    }
}

#[k::function(total, internal)]
pub fn AddAliasDecl(
    name: Term<String>,
    exported: Term<Bool>,
    is_new: Term<Bool>,
    gps: Term<GParamListOrErr>,
    rhs: Term<CompactType>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddAliasDecl;
    use GParamListOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;
    aad_err: (_, _, _, ErrGp(msg), _, _, _) => ErrDecls(msg);
    aad_ok: (name, exp, is_new, OkGp(gp), rhs, genv, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        AddAliasDeclCheck(name, exp, is_new, gp, rhs, genv, td, mods, leds, ctor, wits, cirs, std);
}

#[k::function(total, internal)]
pub fn AddAliasDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    is_new: Term<Bool>,
    gp: Term<GParamList>,
    rhs: Term<CompactType>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if IsOptTypeDeclSome(LookupTypeDecl(name, td)) {
        DeclTableOrErrCtor::ErrDecls("duplicate type declaration")
    } else if is_new {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            TypeDeclEnvCtor::TdNewType(name, name, exp, gp, rhs, genv, td),
            mods,
            leds,
            ctor,
            wits,
            cirs,
            std,
        ))
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            TypeDeclEnvCtor::TdAlias(name, exp, gp, rhs, genv, td),
            mods,
            leds,
            ctor,
            wits,
            cirs,
            std,
        ))
    }
}

#[k::function(total, internal)]
pub fn AddLedgerDecl(
    name: Term<String>,
    exported: Term<Bool>,
    sealed: Term<Bool>,
    ty: Term<CompactType>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddLedgerDecl;
    use DeclTableCtor::*;
    ald_go: (name, exp, sealed, ty, genv, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        AddLedgerDeclResolved(
            name,
            exp,
            sealed,
            ResolveType(ty, genv, td, std),
            td,
            mods,
            leds,
            ctor,
            wits,
            cirs,
            std,
        );
}

#[k::function(total, internal)]
pub fn AddLedgerDeclResolved(
    name: Term<String>,
    exp: Term<Bool>,
    sealed: Term<Bool>,
    ty: Term<TypeOrErr>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddLedgerDeclResolved;
    use TypeOrErrCtor::*;
    use DeclTableOrErrCtor::*;
    aldr_err: (_, _, _, ErrTy(msg), _, _, _, _, _, _, _) => ErrDecls(msg);
    aldr_ok: (name, exp, sealed, OkTy(t), td, mods, leds, ctor, wits, cirs, std) =>
        AddLedgerDeclCheck(name, exp, sealed, t, td, mods, leds, ctor, wits, cirs, std);
}

#[k::function(total, internal)]
pub fn AddLedgerDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    sealed: Term<Bool>,
    t: Term<CType>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if IsOptLedSome(LookupLedger(name, leds)) {
        DeclTableOrErrCtor::ErrDecls("duplicate ledger declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            td,
            mods,
            LedgerEnvCtor::LedCons(name, t, sealed, exp, leds),
            ctor,
            wits,
            cirs,
            std,
        ))
    }
}

#[k::function(total, internal)]
pub fn AddConstructorDecl(
    ps: Term<ParamGroup>,
    body: Term<CompactBlock>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddConstructorDecl;
    use DeclTableCtor::*;
    use CtorOptCtor::*;
    use DeclTableOrErrCtor::*;
    actor_ok: (ps, body, Decls(td, mods, leds, NoCtor(), wits, cirs, std)) =>
        OkDecls(Decls(td, mods, leds, SomeCtor(ps, body), wits, cirs, std));
    actor_dup: (_, _, Decls(_, _, _, SomeCtor(_, _), _, _, _)) =>
        ErrDecls("duplicate constructor declaration");
}

#[k::function(total, internal)]
pub fn AddWitnessDecl(
    name: Term<String>,
    exported: Term<Bool>,
    gps: Term<GParamListOrErr>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddWitnessDecl;
    use GParamListOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;
    awd_err: (_, _, ErrGp(msg), _, _, _, _) => ErrDecls(msg);
    awd_ok: (name, exp, OkGp(gp), ps, ret, genv, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        AddWitnessDeclCheck(name, exp, gp, ps, ret, genv, td, mods, leds, ctor, wits, cirs, std);
}

#[k::function(total, internal)]
pub fn AddWitnessDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    gp: Term<GParamList>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if IsOptWitSome(LookupWitness(name, wits)) || IsOptCirSome(LookupCircuit(name, cirs)) {
        DeclTableOrErrCtor::ErrDecls("duplicate callable declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            td,
            mods,
            leds,
            ctor,
            WitnessEnvCtor::WitCons(name, exp, gp, ps, ret, genv, wits),
            cirs,
            std,
        ))
    }
}

#[k::function(total, internal)]
pub fn AddCircuitDecl(
    name: Term<String>,
    exported: Term<Bool>,
    pure: Term<Bool>,
    gps: Term<GParamListOrErr>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for AddCircuitDecl;
    use GParamListOrErrCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;
    acd_err: (_, _, _, ErrGp(msg), _, _, _, _, _) => ErrDecls(msg);
    acd_ok: (
        name,
        exp,
        pure,
        OkGp(gp),
        ps,
        ret,
        body,
        genv,
        Decls(td, mods, leds, ctor, wits, cirs, std),
    ) => AddCircuitDeclCheck(
        name, exp, pure, gp, ps, ret, body, genv, td, mods, leds, ctor, wits, cirs, std,
    );
}

#[k::function(total, internal)]
pub fn AddCircuitDeclCheck(
    name: Term<String>,
    exp: Term<Bool>,
    pure: Term<Bool>,
    gp: Term<GParamList>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if IsOptCirSome(LookupCircuit(name, cirs)) || IsOptWitSome(LookupWitness(name, wits)) {
        DeclTableOrErrCtor::ErrDecls("duplicate callable declaration")
    } else {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            td,
            mods,
            leds,
            ctor,
            wits,
            CircuitEnvCtor::CirCons(name, exp, pure, gp, ps, ret, body, genv, cirs),
            std,
        ))
    }
}

// ============================================================================
// `export { a, b };` handling
// ============================================================================

#[k::function(total, internal)]
pub fn ApplyExportList(names: Term<IdListElems>, acc: Term<DeclTable>) -> Term<DeclTableOrErr>;

k::equations! {
    for ApplyExportList;
    use crate::syntax::decls::IdListElemsSyntax::*;
    ael_cons: (Cons(h, t), acc) => ApplyExportOneThen(ApplyExportOne(IdToStr(h), acc), t);
    #[k::equation(owise)]
    ael_single: (id, acc) => ApplyExportOne(IdToStr(id), acc);
}

#[k::function(total, internal)]
pub fn ApplyExportOneThen(
    res: Term<DeclTableOrErr>,
    rest: Term<IdListElems>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for ApplyExportOneThen;
    use DeclTableOrErrCtor::*;
    aeot_err: (ErrDecls(msg), _) => ErrDecls(msg);
    aeot_ok: (OkDecls(tbl), rest) => ApplyExportList(rest, tbl);
}

#[k::function(total, internal)]
pub fn ApplyExportOne(name: Term<String>, acc: Term<DeclTable>) -> Term<DeclTableOrErr>;

k::equations! {
    for ApplyExportOne;
    use DeclTableCtor::*;
    aeo_go: (name, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        ApplyExportOneCheck(name, td, mods, leds, ctor, wits, cirs, std);
}

#[k::function(total, internal)]
pub fn ApplyExportOneCheck(
    name: Term<String>,
    td: Term<TypeDeclEnv>,
    mods: Term<ModuleEnv>,
    leds: Term<LedgerEnv>,
    ctor: Term<CtorOpt>,
    wits: Term<WitnessEnv>,
    cirs: Term<CircuitEnv>,
    std: Term<Bool>,
) -> Term<DeclTableOrErr> {
    if IsOptTypeDeclSome(LookupTypeDecl(name, td))
        || IsOptModSome(LookupModule(name, mods))
        || IsOptLedSome(LookupLedger(name, leds))
        || IsOptWitSome(LookupWitness(name, wits))
        || IsOptCirSome(LookupCircuit(name, cirs))
    {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(
            MarkTypeDeclExported(name, td),
            MarkModuleExported(name, mods),
            MarkLedgerExported(name, leds),
            ctor,
            MarkWitnessExported(name, wits),
            MarkCircuitExported(name, cirs),
            std,
        ))
    } else if std && IsStdlibExportable(name) {
        DeclTableOrErrCtor::OkDecls(DeclTableCtor::Decls(td, mods, leds, ctor, wits, cirs, std))
    } else {
        DeclTableOrErrCtor::ErrDecls("cannot export undefined identifier")
    }
}

#[k::function(total, internal)]
pub fn IsStdlibExportable(name: Term<String>) -> Term<Bool> {
    name.eq::<String>("Maybe")
        || name.eq::<String>("Either")
        || name.eq::<String>("MerkleTreeDigest")
        || name.eq::<String>("MerkleTreePathEntry")
        || name.eq::<String>("MerkleTreePath")
        || name.eq::<String>("ContractAddress")
        || name.eq::<String>("UserAddress")
        || name.eq::<String>("PublicAddress")
        || name.eq::<String>("ZswapCoinPublicKey")
        || name.eq::<String>("ShieldedCoinInfo")
        || name.eq::<String>("QualifiedShieldedCoinInfo")
}

#[k::function(total, internal)]
pub fn MarkModuleExported(name: Term<String>, env: Term<ModuleEnv>) -> Term<ModuleEnv>;

k::equations! {
    for MarkModuleExported;
    use ModuleEnvCtor::*;
    mme_nil: (_, ModNil()) => ModNil();
    mme_cons: (n, ModCons(k, e, gps, b, t)) =>
        ModCons(k, e || n.eq::<String>(k), gps, b, MarkModuleExported(n, t));
}

#[k::function(total, internal)]
pub fn MarkLedgerExported(name: Term<String>, env: Term<LedgerEnv>) -> Term<LedgerEnv>;

k::equations! {
    for MarkLedgerExported;
    use LedgerEnvCtor::*;
    mle_nil: (_, LedNil()) => LedNil();
    mle_cons: (n, LedCons(k, ty, s, e, t)) =>
        LedCons(k, ty, s, e || n.eq::<String>(k), MarkLedgerExported(n, t));
}

#[k::function(total, internal)]
pub fn MarkWitnessExported(name: Term<String>, env: Term<WitnessEnv>) -> Term<WitnessEnv>;

k::equations! {
    for MarkWitnessExported;
    use WitnessEnvCtor::*;
    mwe_nil: (_, WitNil()) => WitNil();
    mwe_cons: (n, WitCons(k, e, gps, ps, r, cg, t)) =>
        WitCons(k, e || n.eq::<String>(k), gps, ps, r, cg, MarkWitnessExported(n, t));
}

#[k::function(total, internal)]
pub fn MarkCircuitExported(name: Term<String>, env: Term<CircuitEnv>) -> Term<CircuitEnv>;

k::equations! {
    for MarkCircuitExported;
    use CircuitEnvCtor::*;
    mce_nil: (_, CirNil()) => CirNil();
    mce_cons: (n, CirCons(k, e, p, gps, ps, r, b, cg, t)) =>
        CirCons(k, e || n.eq::<String>(k), p, gps, ps, r, b, cg, MarkCircuitExported(n, t));
}

// ============================================================================
// Module & import expansion (`import M<gargs> prefix P;`, `import { a as b } from M;`)
// ============================================================================

#[k::function(total, internal)]
pub fn ConvertImportItems(es: Term<ImportItemElems>) -> Term<ImportRenameList>;

k::equations! {
    for ConvertImportItems;
    use crate::syntax::decls::ImportItemElemsSyntax::*;
    use ImportRenameListCtor::*;
    cii_cons: Cons(h, t) => ConsImportItem(h, ConvertImportItems(t));
    #[k::equation(owise)]
    cii_single: x => ConsImportItem(x, IrNil());
}

#[k::function(total, internal)]
pub fn ConsImportItem(
    item: Term<ImportItem>,
    tail: Term<ImportRenameList>,
) -> Term<ImportRenameList>;

k::equations! {
    for ConsImportItem;
    use crate::syntax::decls::ImportItemSyntax::*;
    use ImportRenameListCtor::*;
    ciit_name: (ImpName(id), t) => IrCons(IdToStr(id), IdToStr(id), t);
    ciit_rename: (ImpRename(id, al), t) => IrCons(IdToStr(id), IdToStr(al), t);
}

#[k::function(total, internal)]
pub fn FilterLookupName(name: Term<String>, flt: Term<ImportFilter>) -> Term<OptString>;

k::equations! {
    for FilterLookupName;
    use ImportFilterCtor::*;
    use OptStringCtor::*;
    fln_all: (n, ImpAll()) => SomeStr(n);
    fln_only: (n, ImpOnly(rs)) => LookupRename(n, rs);
}

#[k::function(total, internal)]
pub fn LookupRename(name: Term<String>, rs: Term<ImportRenameList>) -> Term<OptString>;

k::equations! {
    for LookupRename;
    use ImportRenameListCtor::*;
    use OptStringCtor::*;
    lr_nil: (_, IrNil()) => NoStr();
    lr_cons: (n, IrCons(orig, alias, t)) => LookupRenameStep(n, orig, alias, t);
}

#[k::function(total, internal)]
pub fn LookupRenameStep(
    n: Term<String>,
    orig: Term<String>,
    alias: Term<String>,
    t: Term<ImportRenameList>,
) -> Term<OptString> {
    if n.eq::<String>(orig) {
        OptStringCtor::SomeStr(alias)
    } else {
        LookupRename(n, t)
    }
}

#[k::function(total, internal)]
pub fn ApplyImportNoArgs(
    name: Term<String>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr> {
    if fuel <= 0 {
        DeclTableOrErrCtor::ErrDecls("cyclic module import")
    } else if name.eq::<String>("CompactStandardLibrary") {
        ActivateStdlib(acc)
    } else {
        ApplyUserModuleNoArgs(name, flt, pfx, genv, acc, fuel - 1)
    }
}

#[k::function(total, internal)]
pub fn ApplyImportWithArgs(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr> {
    if fuel <= 0 {
        DeclTableOrErrCtor::ErrDecls("cyclic module import")
    } else if name.eq::<String>("CompactStandardLibrary") {
        DeclTableOrErrCtor::ErrDecls("CompactStandardLibrary takes no generic arguments")
    } else {
        ApplyUserModuleWithArgs(name, gargs, flt, pfx, genv, acc, fuel - 1)
    }
}

#[k::function(total, internal)]
pub fn ActivateStdlib(acc: Term<DeclTable>) -> Term<DeclTableOrErr>;

k::equations! {
    for ActivateStdlib;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;
    as_go: Decls(td, mods, leds, ctor, wits, cirs, _) =>
        OkDecls(Decls(td, mods, leds, ctor, wits, cirs, true));
}

#[k::function(total, internal)]
pub fn ApplyUserModuleNoArgs(
    name: Term<String>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    _genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for ApplyUserModuleNoArgs;
    use DeclTableCtor::*;
    aumna_go: (name, flt, pfx, _, Decls(td, mods, leds, ctor, wits, cirs, std), fuel) =>
        ExpandFoundModuleNoArgs(
            LookupModule(name, mods),
            flt,
            pfx,
            Decls(td, mods, leds, ctor, wits, cirs, std),
            fuel,
        );
}

#[k::function(total, internal)]
pub fn ExpandFoundModuleNoArgs(
    found: Term<OptModule>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for ExpandFoundModuleNoArgs;
    use OptModuleCtor::*;
    use DeclTableOrErrCtor::*;
    efmna_none: (NoMod(), _, _, _, _) => ErrDecls("unknown module import");
    efmna_some: (SomeMod(gps, body), flt, pfx, acc, fuel) =>
        ExpandModuleCheckEmptyGParams(gps, body, flt, pfx, acc, fuel);
}

#[k::function(total, internal)]
pub fn ExpandModuleCheckEmptyGParams(
    gps: Term<GParamList>,
    body: Term<ModuleBody>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr> {
    if !GParamIsEmpty(gps) {
        DeclTableOrErrCtor::ErrDecls("generic module requires type/size arguments on import")
    } else {
        InstantiateModuleBody(body, GenericEnvCtor::GEnvNil(), flt, pfx, acc, fuel)
    }
}

#[k::function(total, internal)]
pub fn ApplyUserModuleWithArgs(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for ApplyUserModuleWithArgs;
    use DeclTableCtor::*;
    aumwa_go: (name, gargs, flt, pfx, genv, Decls(td, mods, leds, ctor, wits, cirs, std), fuel) =>
        ExpandFoundModuleWithArgs(
            LookupModule(name, mods),
            gargs,
            flt,
            pfx,
            genv,
            Decls(td, mods, leds, ctor, wits, cirs, std),
            fuel,
        );
}

#[k::function(total, internal)]
pub fn ExpandFoundModuleWithArgs(
    found: Term<OptModule>,
    gargs: Term<GenericArgList>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    genv: Term<GenericEnv>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for ExpandFoundModuleWithArgs;
    use OptModuleCtor::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;
    efmwa_none: (NoMod(), _, _, _, _, _, _) => ErrDecls("unknown module import");
    efmwa_some: (
        SomeMod(gps, body),
        gargs,
        flt,
        pfx,
        genv,
        Decls(td, mods, leds, ctor, wits, cirs, std),
        fuel,
    ) => ExpandModuleBound(
        body,
        BindGenericArgs(gps, gargs, genv, GenericEnvCtor::GEnvNil(), td, std, 32),
        flt,
        pfx,
        Decls(td, mods, leds, ctor, wits, cirs, std),
        fuel,
    );
}

#[k::function(total, internal)]
pub fn ExpandModuleBound(
    body: Term<ModuleBody>,
    bound: Term<GenericEnvOrErr>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    acc: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for ExpandModuleBound;
    use GenericEnvOrErrCtor::*;
    use DeclTableOrErrCtor::*;
    emb_err: (_, ErrGEnv(msg), _, _, _, _) => ErrDecls(msg);
    emb_ok: (body, OkGEnv(m_genv), flt, pfx, acc, fuel) =>
        InstantiateModuleBody(body, m_genv, flt, pfx, acc, fuel);
}

/// Evaluate a module body in an isolated table (inheriting outer types/modules/stdlib),
/// then merge exported declarations into `outer` under `flt` and `pfx`.
#[k::function(total, internal)]
pub fn InstantiateModuleBody(
    body: Term<ModuleBody>,
    m_genv: Term<GenericEnv>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    outer: Term<DeclTable>,
    fuel: Term<Int>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for InstantiateModuleBody;
    use crate::syntax::decls::ModuleBodySyntax::*;
    use DeclTableCtor::*;
    use DeclTableOrErrCtor::*;

    imb_empty: (ModEmpty(), _, flt, _, outer, _) =>
        CheckImportFilterAllFound(flt, EmptyDeclTable(), outer);
    imb_decls: (ModDecls(ds), m_genv, flt, pfx, Decls(td, mods, leds, ctor, wits, cirs, std), fuel) =>
        MergeModuleResult(
            CollectDeclSeq(
                ds,
                m_genv,
                Decls(
                    crate::semantics::type_res::ClearTypeDeclExports(td),
                    mods,
                    LedgerEnvCtor::LedNil(),
                    CtorOptCtor::NoCtor(),
                    WitnessEnvCtor::WitNil(),
                    CircuitEnvCtor::CirNil(),
                    std,
                ),
                fuel,
            ),
            flt,
            pfx,
            Decls(td, mods, leds, ctor, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn CheckImportFilterAllFound(
    flt: Term<ImportFilter>,
    mod_tbl: Term<DeclTable>,
    outer: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for CheckImportFilterAllFound;
    use ImportFilterCtor::*;
    use DeclTableOrErrCtor::*;
    cifaf_all: (ImpAll(), _, outer) => OkDecls(outer);
    cifaf_only: (ImpOnly(rs), mod_tbl, outer) => CheckRenamesExist(rs, mod_tbl, outer);
}

#[k::function(total, internal)]
pub fn CheckRenamesExist(
    rs: Term<ImportRenameList>,
    mod_tbl: Term<DeclTable>,
    outer: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for CheckRenamesExist;
    use ImportRenameListCtor::*;
    use DeclTableOrErrCtor::*;
    cre_nil: (IrNil(), _, outer) => OkDecls(outer);
    cre_cons: (IrCons(orig, _, t), mod_tbl, outer) =>
        CheckOneRenameExists(orig, mod_tbl, t, outer);
}

#[k::function(total, internal)]
pub fn CheckOneRenameExists(
    orig: Term<String>,
    mod_tbl: Term<DeclTable>,
    rest: Term<ImportRenameList>,
    outer: Term<DeclTable>,
) -> Term<DeclTableOrErr> {
    if IsExportedInModule(orig, mod_tbl) {
        CheckRenamesExist(rest, mod_tbl, outer)
    } else {
        DeclTableOrErrCtor::ErrDecls("imported symbol not exported by module")
    }
}

#[k::function(total, internal)]
pub fn IsExportedInModule(name: Term<String>, tbl: Term<DeclTable>) -> Term<Bool>;

k::equations! {
    for IsExportedInModule;
    use DeclTableCtor::*;
    ieim_go: (n, Decls(td, _, leds, _, wits, cirs, _)) =>
        IsTypeDeclExported(LookupTypeDecl(n, td))
            || IsLedgerExported(n, leds)
            || IsWitnessExported(n, wits)
            || IsCircuitExported(n, cirs);
}

#[k::function(total, internal)]
pub fn IsTypeDeclExported(o: Term<OptTypeDecl>) -> Term<Bool>;

k::equations! {
    for IsTypeDeclExported;
    use OptTypeDeclCtor::*;
    itde_no: NoTd() => false;
    itde_s: SomeStructTd(_, e, _, _, _) => e;
    itde_e: SomeEnumTd(_, e, _) => e;
    itde_a: SomeAliasTd(_, e, _, _, _) => e;
    itde_n: SomeNewTypeTd(_, e, _, _, _) => e;
}

#[k::function(total, internal)]
pub fn IsLedgerExported(name: Term<String>, env: Term<LedgerEnv>) -> Term<Bool>;

k::equations! {
    for IsLedgerExported;
    use LedgerEnvCtor::*;
    ile_nil: (_, LedNil()) => false;
    ile_cons: (n, LedCons(k, _, _, e, t)) => IsLedgerExportedStep(n, k, e, t);
}

#[k::function(total, internal)]
pub fn IsLedgerExportedStep(
    n: Term<String>,
    k: Term<String>,
    e: Term<Bool>,
    t: Term<LedgerEnv>,
) -> Term<Bool> {
    if n.eq::<String>(k) {
        e
    } else {
        IsLedgerExported(n, t)
    }
}

#[k::function(total, internal)]
pub fn IsWitnessExported(name: Term<String>, env: Term<WitnessEnv>) -> Term<Bool>;

k::equations! {
    for IsWitnessExported;
    use WitnessEnvCtor::*;
    iwe_nil: (_, WitNil()) => false;
    iwe_cons: (n, WitCons(k, e, _, _, _, _, t)) => IsWitnessExportedStep(n, k, e, t);
}

#[k::function(total, internal)]
pub fn IsWitnessExportedStep(
    n: Term<String>,
    k: Term<String>,
    e: Term<Bool>,
    t: Term<WitnessEnv>,
) -> Term<Bool> {
    if n.eq::<String>(k) {
        e
    } else {
        IsWitnessExported(n, t)
    }
}

#[k::function(total, internal)]
pub fn IsCircuitExported(name: Term<String>, env: Term<CircuitEnv>) -> Term<Bool>;

k::equations! {
    for IsCircuitExported;
    use CircuitEnvCtor::*;
    ice_nil: (_, CirNil()) => false;
    ice_cons: (n, CirCons(k, e, _, _, _, _, _, _, t)) => IsCircuitExportedStep(n, k, e, t);
}

#[k::function(total, internal)]
pub fn IsCircuitExportedStep(
    n: Term<String>,
    k: Term<String>,
    e: Term<Bool>,
    t: Term<CircuitEnv>,
) -> Term<Bool> {
    if n.eq::<String>(k) {
        e
    } else {
        IsCircuitExported(n, t)
    }
}

#[k::function(total, internal)]
pub fn MergeModuleResult(
    mod_res: Term<DeclTableOrErr>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    outer: Term<DeclTable>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for MergeModuleResult;
    use DeclTableOrErrCtor::*;
    mmr_err: (ErrDecls(msg), _, _, _) => ErrDecls(msg);
    mmr_ok: (OkDecls(mtbl), flt, pfx, outer) =>
        MergeModuleChecked(CheckImportFilterAllFound(flt, mtbl, outer), mtbl, flt, pfx);
}

#[k::function(total, internal)]
pub fn MergeModuleChecked(
    chk: Term<DeclTableOrErr>,
    mtbl: Term<DeclTable>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
) -> Term<DeclTableOrErr>;

k::equations! {
    for MergeModuleChecked;
    use DeclTableOrErrCtor::*;
    use DeclTableCtor::*;
    mmc_err: (ErrDecls(msg), _, _, _) => ErrDecls(msg);
    mmc_ok: (
        OkDecls(Decls(otd, omods, oleds, octor, owits, ocirs, ostd)),
        Decls(mtd, _, mleds, _, mwits, mcirs, mstd),
        flt,
        pfx,
    ) => OkDecls(Decls(
        MergeTypeDecls(mtd, flt, pfx, otd),
        omods,
        MergeLedgers(mleds, flt, pfx, oleds),
        octor,
        MergeWitnesses(mwits, flt, pfx, owits),
        MergeCircuits(mcirs, flt, pfx, ocirs),
        ostd || mstd,
    ));
}

#[k::function(total, internal)]
pub fn MergeTypeDecls(
    src: Term<TypeDeclEnv>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv>;

k::equations! {
    for MergeTypeDecls;
    use TypeDeclEnvCtor::*;
    mtd_nil: (TdNil(), _, _, dst) => dst;
    mtd_s: (TdStruct(k, canon, true, gps, b, cg, t), flt, pfx, dst) =>
        MergeOneStruct(
            FilterLookupName(k, flt),
            k,
            canon,
            pfx,
            gps,
            b,
            cg,
            MergeTypeDecls(t, flt, pfx, dst),
        );
    mtd_e: (TdEnum(k, canon, true, vs, t), flt, pfx, dst) =>
        MergeOneEnum(
            FilterLookupName(k, flt),
            k,
            canon,
            pfx,
            vs,
            MergeTypeDecls(t, flt, pfx, dst),
        );
    mtd_a: (TdAlias(k, true, gps, rhs, cg, t), flt, pfx, dst) =>
        MergeOneAlias(
            FilterLookupName(k, flt),
            k,
            k,
            pfx,
            false,
            gps,
            rhs,
            cg,
            MergeTypeDecls(t, flt, pfx, dst),
        );
    mtd_n: (TdNewType(k, canon, true, gps, rhs, cg, t), flt, pfx, dst) =>
        MergeOneAlias(
            FilterLookupName(k, flt),
            k,
            canon,
            pfx,
            true,
            gps,
            rhs,
            cg,
            MergeTypeDecls(t, flt, pfx, dst),
        );
    #[k::equation(owise)]
    mtd_priv_s: (TdStruct(k, canon, false, gps, b, cg, t), flt, pfx, dst) =>
        AddStructIfAbsent(k, canon, gps, b, cg, MergeTypeDecls(t, flt, pfx, dst));
    #[k::equation(owise)]
    mtd_priv_e: (TdEnum(k, canon, false, vs, t), flt, pfx, dst) =>
        AddEnumIfAbsent(k, canon, vs, MergeTypeDecls(t, flt, pfx, dst));
    #[k::equation(owise)]
    mtd_priv_a: (TdAlias(k, false, gps, rhs, cg, t), flt, pfx, dst) =>
        AddAliasIfAbsent(k, gps, rhs, cg, MergeTypeDecls(t, flt, pfx, dst));
    #[k::equation(owise)]
    mtd_priv_n: (TdNewType(k, canon, false, gps, rhs, cg, t), flt, pfx, dst) =>
        AddNewTypeIfAbsent(k, canon, gps, rhs, cg, MergeTypeDecls(t, flt, pfx, dst));
}

#[k::function(total, internal)]
pub fn AddStructIfAbsent(
    k: Term<String>,
    canon: Term<String>,
    gps: Term<GParamList>,
    b: Term<StructBody>,
    cg: Term<GenericEnv>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv> {
    if IsOptTypeDeclSome(LookupTypeDecl(k, dst)) {
        dst
    } else {
        TypeDeclEnvCtor::TdStruct(k, canon, false, gps, b, cg, dst)
    }
}

#[k::function(total, internal)]
pub fn AddEnumIfAbsent(
    k: Term<String>,
    canon: Term<String>,
    vs: Term<CNameList>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv> {
    if IsOptTypeDeclSome(LookupTypeDecl(k, dst)) {
        dst
    } else {
        TypeDeclEnvCtor::TdEnum(k, canon, false, vs, dst)
    }
}

#[k::function(total, internal)]
pub fn AddAliasIfAbsent(
    k: Term<String>,
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv> {
    if IsOptTypeDeclSome(LookupTypeDecl(k, dst)) {
        dst
    } else {
        TypeDeclEnvCtor::TdAlias(k, false, gps, rhs, cg, dst)
    }
}

#[k::function(total, internal)]
pub fn AddNewTypeIfAbsent(
    k: Term<String>,
    canon: Term<String>,
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv> {
    if IsOptTypeDeclSome(LookupTypeDecl(k, dst)) {
        dst
    } else {
        TypeDeclEnvCtor::TdNewType(k, canon, false, gps, rhs, cg, dst)
    }
}

#[k::function(total, internal)]
pub fn MergeOneStruct(
    mapped: Term<OptString>,
    orig: Term<String>,
    canon: Term<String>,
    pfx: Term<String>,
    gps: Term<GParamList>,
    b: Term<StructBody>,
    cg: Term<GenericEnv>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv>;

k::equations! {
    for MergeOneStruct;
    use OptStringCtor::*;
    use TypeDeclEnvCtor::*;
    mos_no: (NoStr(), orig, canon, _, gps, b, cg, dst) =>
        AddStructIfAbsent(orig, canon, gps, b, cg, dst);
    mos_yes: (SomeStr(n), orig, canon, pfx, gps, b, cg, dst) =>
        TdStruct(
            NameListPrefix(pfx, n),
            canon,
            false,
            gps,
            b,
            cg,
            AddStructIfAbsent(orig, canon, gps, b, cg, dst),
        );
}

#[k::function(total, internal)]
pub fn MergeOneEnum(
    mapped: Term<OptString>,
    orig: Term<String>,
    canon: Term<String>,
    pfx: Term<String>,
    vs: Term<CNameList>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv>;

k::equations! {
    for MergeOneEnum;
    use OptStringCtor::*;
    use TypeDeclEnvCtor::*;
    moe_no: (NoStr(), orig, canon, _, vs, dst) => AddEnumIfAbsent(orig, canon, vs, dst);
    moe_yes: (SomeStr(n), orig, canon, pfx, vs, dst) =>
        TdEnum(
            NameListPrefix(pfx, n),
            canon,
            false,
            vs,
            AddEnumIfAbsent(orig, canon, vs, dst),
        );
}

#[k::function(total, internal)]
pub fn MergeOneAlias(
    mapped: Term<OptString>,
    orig: Term<String>,
    canon: Term<String>,
    pfx: Term<String>,
    is_new: Term<Bool>,
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    dst: Term<TypeDeclEnv>,
) -> Term<TypeDeclEnv>;

k::equations! {
    for MergeOneAlias;
    use OptStringCtor::*;
    use TypeDeclEnvCtor::*;
    moa_no_a: (NoStr(), orig, _, _, false, gps, rhs, cg, dst) =>
        AddAliasIfAbsent(orig, gps, rhs, cg, dst);
    moa_no_n: (NoStr(), orig, canon, _, true, gps, rhs, cg, dst) =>
        AddNewTypeIfAbsent(orig, canon, gps, rhs, cg, dst);
    moa_alias: (SomeStr(n), orig, _, pfx, false, gps, rhs, cg, dst) =>
        TdAlias(
            NameListPrefix(pfx, n),
            false,
            gps,
            rhs,
            cg,
            AddAliasIfAbsent(orig, gps, rhs, cg, dst),
        );
    moa_nt: (SomeStr(n), orig, canon, pfx, true, gps, rhs, cg, dst) =>
        TdNewType(
            NameListPrefix(pfx, n),
            canon,
            false,
            gps,
            rhs,
            cg,
            AddNewTypeIfAbsent(orig, canon, gps, rhs, cg, dst),
        );
}

#[k::function(total, internal)]
pub fn MergeLedgers(
    src: Term<LedgerEnv>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    dst: Term<LedgerEnv>,
) -> Term<LedgerEnv>;

k::equations! {
    for MergeLedgers;
    use LedgerEnvCtor::*;
    mlg_nil: (LedNil(), _, _, dst) => dst;
    mlg_exp: (LedCons(k, ty, s, true, t), flt, pfx, dst) =>
        MergeOneLedger(FilterLookupName(k, flt), pfx, ty, s, MergeLedgers(t, flt, pfx, dst));
    mlg_priv: (LedCons(_, _, _, false, t), flt, pfx, dst) => MergeLedgers(t, flt, pfx, dst);
}

#[k::function(total, internal)]
pub fn MergeOneLedger(
    mapped: Term<OptString>,
    pfx: Term<String>,
    ty: Term<CType>,
    s: Term<Bool>,
    dst: Term<LedgerEnv>,
) -> Term<LedgerEnv>;

k::equations! {
    for MergeOneLedger;
    use OptStringCtor::*;
    use LedgerEnvCtor::*;
    mol_no: (NoStr(), _, _, _, dst) => dst;
    mol_yes: (SomeStr(n), pfx, ty, s, dst) => LedCons(NameListPrefix(pfx, n), ty, s, false, dst);
}

#[k::function(total, internal)]
pub fn MergeWitnesses(
    src: Term<WitnessEnv>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    dst: Term<WitnessEnv>,
) -> Term<WitnessEnv>;

k::equations! {
    for MergeWitnesses;
    use WitnessEnvCtor::*;
    mw_nil: (WitNil(), _, _, dst) => dst;
    mw_exp: (WitCons(k, true, gps, ps, r, cg, t), flt, pfx, dst) =>
        MergeOneWitness(FilterLookupName(k, flt), pfx, gps, ps, r, cg, MergeWitnesses(t, flt, pfx, dst));
    mw_priv: (WitCons(_, false, _, _, _, _, t), flt, pfx, dst) => MergeWitnesses(t, flt, pfx, dst);
}

#[k::function(total, internal)]
pub fn MergeOneWitness(
    mapped: Term<OptString>,
    pfx: Term<String>,
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    r: Term<CompactType>,
    cg: Term<GenericEnv>,
    dst: Term<WitnessEnv>,
) -> Term<WitnessEnv>;

k::equations! {
    for MergeOneWitness;
    use OptStringCtor::*;
    use WitnessEnvCtor::*;
    mow_no: (NoStr(), _, _, _, _, _, dst) => dst;
    mow_yes: (SomeStr(n), pfx, gps, ps, r, cg, dst) =>
        WitCons(NameListPrefix(pfx, n), false, gps, ps, r, cg, dst);
}

#[k::function(total, internal)]
pub fn MergeCircuits(
    src: Term<CircuitEnv>,
    flt: Term<ImportFilter>,
    pfx: Term<String>,
    dst: Term<CircuitEnv>,
) -> Term<CircuitEnv>;

k::equations! {
    for MergeCircuits;
    use CircuitEnvCtor::*;
    mc_nil: (CirNil(), _, _, dst) => dst;
    mc_exp: (CirCons(k, true, p, gps, ps, r, b, cg, t), flt, pfx, dst) =>
        MergeOneCircuit(
            FilterLookupName(k, flt),
            pfx,
            p,
            gps,
            ps,
            r,
            b,
            cg,
            MergeCircuits(t, flt, pfx, dst),
        );
    mc_priv: (CirCons(k, false, p, gps, ps, r, b, cg, t), flt, pfx, dst) =>
        CirCons(k, false, p, gps, ps, r, b, cg, MergeCircuits(t, flt, pfx, dst));
}

#[k::function(total, internal)]
pub fn MergeOneCircuit(
    mapped: Term<OptString>,
    pfx: Term<String>,
    p: Term<Bool>,
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    r: Term<CompactType>,
    b: Term<CompactBlock>,
    cg: Term<GenericEnv>,
    dst: Term<CircuitEnv>,
) -> Term<CircuitEnv>;

k::equations! {
    for MergeOneCircuit;
    use OptStringCtor::*;
    use CircuitEnvCtor::*;
    moc_no: (NoStr(), _, _, _, _, _, _, _, dst) => dst;
    moc_yes: (SomeStr(n), pfx, p, gps, ps, r, b, cg, dst) =>
        CirCons(NameListPrefix(pfx, n), false, p, gps, ps, r, b, cg, dst);
}
