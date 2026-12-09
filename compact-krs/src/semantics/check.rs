//! Static typechecking, recursion rejection, and purity analysis for Midnight Compact (M2.2).
//!
//! Covers structs (named/positional/spread), enums, `new type`, `for` loops, `map`/`fold`
//! (named & inline arrow functions), `slice`, `pad`, `Bytes[...]`, tuple/vector spread,
//! destructuring `const` patterns, generics, `sealed ledger` + `constructor`, and all
//! 8 ledger ADTs (`Cell`, `Counter`, `Set`, `List`, `Map`, `MerkleTree`, `HistoricMerkleTree`, `Kernel`).

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::decls_env::{
    CircuitEnv, CircuitEnvCtor, CtorOpt, CtorOptCtor, DeclTable, DeclTableCtor, LookupCircuit,
    LookupLedgerOrKernel, LookupWitness, OptCircuit, OptCircuitCtor, OptLedger, OptLedgerCtor,
    OptWitness, OptWitnessCtor, ParamSigList, ParamSigListCtor, ParamSigListOrErr,
    ParamSigListOrErrCtor, ParamsToNameList, ResolveParams,
};
use crate::semantics::ledger_ops::{
    CheckLedgerMethodSig, LedgerOpRes, LedgerOpResCtor, Uint16Type, Uint64Type,
};
use crate::semantics::type_res::{
    BindGenericArgs, GParamIsEmpty, GParamList, GenericEnv, GenericEnvCtor, GenericEnvOrErr,
    GenericEnvOrErrCtor, LookupTypeDecl, OptTypeDecl, OptTypeDeclCtor, ResolveGenericArgAsValueType,
    ResolveTSize, ResolveValueType, StdlibEitherType, StdlibMaybeType, TypeDeclEnv,
};
use crate::semantics::values::{
    CFieldTyList, CFieldTyListCtor, CMaxInt, CNameList, CNameListCtor, CType, CTypeCtor, CTypeList,
    CTypeListCtor, CanCast, ErrOrOk, ErrOrOkCtor, FieldTyLookup, FrPrime, IdToStr, IntListLen,
    IntOrErr, IntOrErrCtor, IsSubType, IsValueType, JoinTypeList, JoinTypes, MaxUintVal,
    NameInList, OptType, OptTypeCtor, ParseNat, ParseStrBytes, PeelNewType, RepeatType,
    TypeListAppend, TypeListGet, TypeListLen, TypeListOrErr, TypeListOrErrCtor, TypeListSlice,
    TypeOrErr, TypeOrErrCtor,
};
use crate::syntax::decls::ParamGroup;
use crate::syntax::exprs::{
    ArgGroup, ArrowParam, ArrowParamElems, ArrowParamGroup, CompactExpr, ExprPairList, FunExpr,
    StructArg, StructArgElems, TupleArg, TupleArgPairList,
};
use crate::syntax::stmts::{
    CompactBlock, CompactPat, CompactStmt, PatElems, StmtSeq, StructPatElems, StructPatField,
};
use crate::syntax::types::{CompactType, GenericArgList};

k::sorts! {
    TyEnv: KResult;
    StmtCheckRes: KResult;
    ExprCheckRes: KResult;
    LedgerTargetRes: KResult;
    VecElemsRes: KResult;
    StructLitAcc: KResult;
    EffectPair: KResult;
}

#[k::constructors(sort = TyEnv, result = k::KResult, internal)]
pub enum TyEnvCtor {
    #[k::syntax("#tenvNil")]
    TEnvNil(),
    #[k::syntax("#tenvCons ( {name} , {ty} , {tail} )")]
    TEnvCons { name: String, ty: CType, tail: TyEnv },
}

#[k::constructors(sort = StmtCheckRes, result = k::KResult, internal)]
pub enum StmtCheckResCtor {
    #[k::syntax("#scOk ( {env} , {locals} , {returned} )")]
    ScOk { env: TyEnv, locals: CNameList, returned: Bool },
    #[k::syntax("#scErr ( {msg} )")]
    ScErr { msg: String },
}

#[k::constructors(sort = ExprCheckRes, result = k::KResult, internal)]
pub enum ExprCheckResCtor {
    #[k::syntax("#ecOk ( {ty} , {is_lit} , {lit_val} )")]
    EcOk { ty: CType, is_lit: Bool, lit_val: Int },
    #[k::syntax("#ecErr ( {msg} )")]
    EcErr { msg: String },
}

#[k::constructors(sort = LedgerTargetRes, result = k::KResult, internal)]
pub enum LedgerTargetResCtor {
    #[k::syntax("#ltOk ( {adt} , {sealed} )")]
    LtOk { adt: CType, sealed: Bool },
    #[k::syntax("#ltNot")]
    LtNot(),
    #[k::syntax("#ltErr ( {msg} )")]
    LtErr { msg: String },
}

#[k::constructors(sort = VecElemsRes, result = k::KResult, internal)]
pub enum VecElemsResCtor {
    #[k::syntax("#veOk ( {len} , {elem_tys} )")]
    VeOk { len: Int, elem_tys: CTypeList },
    #[k::syntax("#veErr ( {msg} )")]
    VeErr { msg: String },
}

#[k::constructors(sort = StructLitAcc, result = k::KResult, internal)]
pub enum StructLitAccCtor {
    #[k::syntax("#slaOk ( {seen} , {pos_idx} , {has_named} , {has_pos} , {has_spread} )")]
    SlaOk { seen: CNameList, pos_idx: Int, has_named: Bool, has_pos: Bool, has_spread: Bool },
    #[k::syntax("#slaErr ( {msg} )")]
    SlaErr { msg: String },
}

#[k::constructors(sort = EffectPair, result = k::KResult, internal)]
pub enum EffectPairCtor {
    #[k::syntax("#eff ( {touches_ledger} , {calls_witness} )")]
    Eff { touches_ledger: Bool, calls_witness: Bool },
}

// ============================================================================
// TyEnv helpers
// ============================================================================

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
pub fn ParamsToTyEnv(ps: Term<ParamSigList>) -> Term<TyEnv>;

k::equations! {
    for ParamsToTyEnv;
    use ParamSigListCtor::*;
    use TyEnvCtor::*;
    ptte_nil: PsNil() => TEnvNil();
    ptte_cons: PsCons(n, ty, t) => TEnvCons(n, ty, ParamsToTyEnv(t));
}

#[k::function(total, internal)]
pub fn ThenCheckErr(first: Term<ErrOrOk>, next: Term<ErrOrOk>) -> Term<ErrOrOk>;

k::equations! {
    for ThenCheckErr;
    use ErrOrOkCtor::*;
    tce_err: (ErrMsg(msg), _) => ErrMsg(msg);
    tce_ok: (OkUnit(), next) => next;
}

// ============================================================================
// Phase 2: Typechecking constructor and all non-generic circuits
// ============================================================================

#[k::function(total, internal)]
pub fn TypeCheckAll(tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckAll;
    use DeclTableCtor::*;
    tca_go: Decls(td, mods, leds, ctor, wits, cirs, std) =>
        ThenCheckErr(
            TypeCheckCtor(ctor, Decls(td, mods, leds, ctor, wits, cirs, std)),
            TypeCheckCircuits(cirs, Decls(td, mods, leds, ctor, wits, cirs, std)),
        );
}

#[k::function(total, internal)]
pub fn TypeCheckCtor(ctor: Term<CtorOpt>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckCtor;
    use CtorOptCtor::*;
    use DeclTableCtor::*;
    use ErrOrOkCtor::*;
    tcc_none: (NoCtor(), _) => OkUnit();
    tcc_some: (SomeCtor(ps, body), Decls(td, mods, leds, c, wits, cirs, std)) =>
        TypeCheckBodyWithResolvedParams(
            ResolveParams(ps, GenericEnvCtor::GEnvNil(), td, std),
            CTypeCtor::TTuple(CTypeListCtor::TyNil()),
            body,
            GenericEnvCtor::GEnvNil(),
            true,
            Decls(td, mods, leds, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn TypeCheckCircuits(cirs: Term<CircuitEnv>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    tc_nil: (CirNil(), _) => OkUnit();
    tc_cons: (CirCons(_, _, _, gps, ps, ret, body, cg, rest), tbl) =>
        ThenCheckErr(
            TypeCheckOneCircuit(gps, ps, ret, body, cg, tbl),
            TypeCheckCircuits(rest, tbl),
        );
}

#[k::function(total, internal)]
pub fn TypeCheckOneCircuit(
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    body: Term<CompactBlock>,
    cg: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk> {
    if !GParamIsEmpty(gps) {
        // Generic circuits are typechecked on instantiation.
        ErrOrOkCtor::OkUnit()
    } else {
        TypeCheckCircuitResolved(ps, ret, body, cg, tbl)
    }
}

#[k::function(total, internal)]
pub fn TypeCheckCircuitResolved(
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckCircuitResolved;
    use DeclTableCtor::*;
    tcr_go: (ps, ret, body, genv, Decls(td, mods, leds, ctor, wits, cirs, std)) =>
        TypeCheckCircuitWithRet(
            ResolveParams(ps, genv, td, std),
            ResolveValueType(ret, genv, td, std),
            body,
            genv,
            Decls(td, mods, leds, ctor, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn TypeCheckCircuitWithRet(
    ps: Term<ParamSigListOrErr>,
    ret: Term<TypeOrErr>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckCircuitWithRet;
    use TypeOrErrCtor::*;
    use ErrOrOkCtor::*;
    tcwr_er: (_, ErrTy(msg), _, _, _) => ErrMsg(msg);
    tcwr_ok: (ps, OkTy(rty), body, genv, tbl) =>
        TypeCheckBodyWithResolvedParams(ps, rty, body, genv, false, tbl);
}

#[k::function(total, internal)]
pub fn TypeCheckBodyWithResolvedParams(
    ps: Term<ParamSigListOrErr>,
    rty: Term<CType>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ErrOrOk>;

k::equations! {
    for TypeCheckBodyWithResolvedParams;
    use ParamSigListOrErrCtor::*;
    use ErrOrOkCtor::*;
    tcb_err: (ErrPs(msg), _, _, _, _, _) => ErrMsg(msg);
    tcb_ok: (OkPs(params), rty, body, genv, in_ctor, tbl) =>
        FinishCircuitBodyCheck(
            CheckBlock(
                body,
                ParamsToTyEnv(params),
                ParamsToNameList(params),
                rty,
                genv,
                in_ctor,
                tbl,
            ),
            rty,
        );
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

// ============================================================================
// Statement checking
// ============================================================================

#[k::function(total, internal)]
pub fn CheckBlock(
    blk: Term<CompactBlock>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckBlock;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use StmtCheckResCtor::*;
    cb_empty: (EmptyBlock(), env, locals, _, _, _, _) => ScOk(env, locals, false);
    cb_go: (Block(seq), env, locals, ret, genv, in_ctor, tbl) =>
        CheckStmtSeq(seq, env, locals, ret, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn CheckStmtSeq(
    seq: Term<StmtSeq>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckStmtSeq;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    css_cons: (Cons(h, t), env, locals, ret, genv, in_ctor, tbl) =>
        CheckStmtThen(CheckStmt(h, env, locals, ret, genv, in_ctor, tbl), t, ret, genv, in_ctor, tbl);
    #[k::equation(owise)]
    css_single: (s, env, locals, ret, genv, in_ctor, tbl) =>
        CheckStmt(s, env, locals, ret, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn CheckStmtThen(
    first: Term<StmtCheckRes>,
    rest: Term<StmtSeq>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckStmtThen;
    use StmtCheckResCtor::*;
    cst_err: (ScErr(msg), _, _, _, _, _) => ScErr(msg);
    cst_ok: (ScOk(env, locals, r1), rest, ret, genv, in_ctor, tbl) =>
        CombineSeqRet(r1, CheckStmtSeq(rest, env, locals, ret, genv, in_ctor, tbl));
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
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckStmt;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use DeclTableCtor::*;

    cs_ci: (ConstInfer(pat, init), env, locals, _, genv, in_ctor, tbl) =>
        CheckConstInfer(pat, CheckExpr(init, env, genv, in_ctor, tbl), env, locals);
    cs_ct: (ConstTyped(pat, ty, init), env, locals, _, genv, in_ctor, Decls(td, m, l, c, w, cr, std)) =>
        CheckConstTyped(
            pat,
            ResolveValueType(ty, genv, td, std),
            CheckExpr(init, env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)),
            env,
            locals,
        );
    cs_ru: (ReturnUnit(), env, locals, ret, _, _, _) => CheckReturnUnit(ret, env, locals);
    cs_rv: (ReturnVal(e), env, locals, ret, genv, in_ctor, tbl) =>
        CheckReturnVal(CheckExpr(e, env, genv, in_ctor, tbl), ret, env, locals);
    cs_assign: (AssignStmt(target, rhs), env, locals, _, genv, in_ctor, tbl) =>
        CheckAssignStmt(
            ResolveLedgerTarget(target, env, genv, in_ctor, tbl),
            CheckExpr(rhs, env, genv, in_ctor, tbl),
            in_ctor,
            env,
            locals,
        );
    cs_add_asgn: (AddAssignStmt(target, rhs), env, locals, _, genv, in_ctor, tbl) =>
        CheckCounterAssignStmt(
            ResolveLedgerTarget(target, env, genv, in_ctor, tbl),
            CheckExpr(rhs, env, genv, in_ctor, tbl),
            in_ctor,
            env,
            locals,
        );
    cs_sub_asgn: (SubAssignStmt(target, rhs), env, locals, _, genv, in_ctor, tbl) =>
        CheckCounterAssignStmt(
            ResolveLedgerTarget(target, env, genv, in_ctor, tbl),
            CheckExpr(rhs, env, genv, in_ctor, tbl),
            in_ctor,
            env,
            locals,
        );
    cs_for_range: (ForRangeStmt(id, lo, hi, body), env, locals, ret, genv, in_ctor, tbl) =>
        CheckForRange(
            IdToStr(id),
            ResolveTSize(lo, genv),
            ResolveTSize(hi, genv),
            body,
            env,
            locals,
            ret,
            genv,
            in_ctor,
            tbl,
        );
    cs_for_each: (ForEachStmt(id, iter, body), env, locals, ret, genv, in_ctor, tbl) =>
        CheckForEach(
            IdToStr(id),
            CheckExpr(iter, env, genv, in_ctor, tbl),
            body,
            env,
            locals,
            ret,
            genv,
            in_ctor,
            tbl,
        );
    cs_expr: (ExprStmt(e), env, locals, _, genv, in_ctor, tbl) =>
        CheckExprStmt(CheckExpr(e, env, genv, in_ctor, tbl), env, locals);
    cs_block: (BlockStmt(b), env, locals, ret, genv, in_ctor, tbl) =>
        RestoreScope(
            CheckBlock(b, env, CNameListCtor::NmNil(), ret, genv, in_ctor, tbl),
            env,
            locals,
        );
    cs_if: (IfOnly(c, t), env, locals, ret, genv, in_ctor, tbl) =>
        CheckIfOnly(CheckExpr(c, env, genv, in_ctor, tbl), t, env, locals, ret, genv, in_ctor, tbl);
    cs_ife: (IfElse(c, t, e), env, locals, ret, genv, in_ctor, tbl) =>
        CheckIfElse(
            CheckExpr(c, env, genv, in_ctor, tbl),
            t,
            e,
            env,
            locals,
            ret,
            genv,
            in_ctor,
            tbl,
        );
}

// ============================================================================
// Pattern binding (`const x`, `const [a, b]`, `const { x, y: z }`)
// ============================================================================

#[k::function(total, internal)]
pub fn CheckConstInfer(
    pat: Term<CompactPat>,
    init: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckConstInfer;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    cci_err: (_, EcErr(msg), _, _) => ScErr(msg);
    cci_ok: (pat, EcOk(ty, _, _), env, locals) => BindPatType(pat, ty, env, locals);
}

#[k::function(total, internal)]
pub fn CheckConstTyped(
    pat: Term<CompactPat>,
    decl_ty: Term<TypeOrErr>,
    init: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckConstTyped;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    cct_et: (_, ErrTy(msg), _, _, _) => ScErr(msg);
    cct_ei: (_, OkTy(_), EcErr(msg), _, _) => ScErr(msg);
    cct_ok: (pat, OkTy(dt), EcOk(it, is_lit, lv), env, locals) =>
        CheckConstTypedCompat(pat, dt, it, is_lit, lv, env, locals);
}

#[k::function(total, internal)]
pub fn CheckConstTypedCompat(
    pat: Term<CompactPat>,
    dt: Term<CType>,
    it: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes> {
    if ExprFitsType(it, is_lit, lv, dt) {
        BindPatType(pat, dt, env, locals)
    } else {
        StmtCheckResCtor::ScErr("const initializer type does not match annotation")
    }
}

#[k::function(total, internal)]
pub fn BindPatType(
    pat: Term<CompactPat>,
    ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindPatType;
    use crate::syntax::stmts::CompactPatSyntax::*;
    use StmtCheckResCtor::*;

    bpt_id: (PatId(id), ty, env, locals) => BindIdLocal(IdToStr(id), ty, env, locals);
    bpt_tup: (PatTuple(es), ty, env, locals) => BindTuplePat(es, PeelNewType(ty), env, locals);
    bpt_struct: (PatStruct(fs), ty, env, locals) => BindStructPat(fs, PeelNewType(ty), env, locals);
}

#[k::function(total, internal)]
pub fn BindIdLocal(
    name: Term<String>,
    ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes> {
    if NameInList(name, locals) {
        StmtCheckResCtor::ScErr("duplicate local const binding in same scope")
    } else {
        StmtCheckResCtor::ScOk(
            TyEnvCtor::TEnvCons(name, ty, env),
            CNameListCtor::NmCons(name, locals),
            false,
        )
    }
}

#[k::function(total, internal)]
pub fn BindTuplePat(
    es: Term<PatElems>,
    ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindTuplePat;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    btp_tup: (es, TTuple(ts), env, locals) => BindTuplePatElems(es, ts, env, locals);
    btp_vec: (es, TVector(n, elem), env, locals) =>
        BindTuplePatElems(es, RepeatType(n, elem), env, locals);
    #[k::equation(owise)]
    btp_err: (_, _, _, _) => ScErr("tuple pattern requires Tuple or Vector type");
}

#[k::function(total, internal)]
pub fn BindTuplePatElems(
    es: Term<PatElems>,
    ts: Term<CTypeList>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindTuplePatElems;
    use crate::syntax::stmts::PatElemsSyntax::*;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;
    btpe_cc: (Cons(p, pt), TyCons(ty, tt), env, locals) =>
        BindTuplePatThen(BindPatType(p, ty, env, locals), pt, tt);
    btpe_cn: (Cons(_, _), TyNil(), _, _) => ScErr("tuple pattern has too many elements");
    #[k::equation(owise)]
    btpe_single: (p, ts, env, locals) => BindTuplePatLast(p, ts, env, locals);
}

#[k::function(total, internal)]
pub fn BindTuplePatThen(
    res: Term<StmtCheckRes>,
    pt: Term<PatElems>,
    tt: Term<CTypeList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindTuplePatThen;
    use StmtCheckResCtor::*;
    btpt_err: (ScErr(msg), _, _) => ScErr(msg);
    btpt_ok: (ScOk(env, locals, _), pt, tt) => BindTuplePatElems(pt, tt, env, locals);
}

#[k::function(total, internal)]
pub fn BindTuplePatLast(
    p: Term<CompactPat>,
    ts: Term<CTypeList>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindTuplePatLast;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;
    btpl_ok: (p, TyCons(ty, TyNil()), env, locals) => BindPatType(p, ty, env, locals);
    #[k::equation(owise)]
    btpl_err: (_, _, _, _) => ScErr("tuple pattern arity mismatch");
}

#[k::function(total, internal)]
pub fn BindStructPat(
    fs: Term<StructPatElems>,
    ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindStructPat;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    bsp_ok: (fs, TStruct(_, fts), env, locals) => BindStructPatElems(fs, fts, env, locals);
    #[k::equation(owise)]
    bsp_err: (_, _, _, _) => ScErr("struct pattern requires struct type");
}

#[k::function(total, internal)]
pub fn BindStructPatElems(
    fs: Term<StructPatElems>,
    fts: Term<CFieldTyList>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindStructPatElems;
    use crate::syntax::stmts::StructPatElemsSyntax::*;
    bspe_cons: (Cons(h, t), fts, env, locals) =>
        BindStructPatThen(BindOneStructPat(h, fts, env, locals), t, fts);
    #[k::equation(owise)]
    bspe_single: (f, fts, env, locals) => BindOneStructPat(f, fts, env, locals);
}

#[k::function(total, internal)]
pub fn BindStructPatThen(
    res: Term<StmtCheckRes>,
    rest: Term<StructPatElems>,
    fts: Term<CFieldTyList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindStructPatThen;
    use StmtCheckResCtor::*;
    bspt_err: (ScErr(msg), _, _) => ScErr(msg);
    bspt_ok: (ScOk(env, locals, _), rest, fts) => BindStructPatElems(rest, fts, env, locals);
}

#[k::function(total, internal)]
pub fn BindOneStructPat(
    f: Term<StructPatField>,
    fts: Term<CFieldTyList>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindOneStructPat;
    use crate::syntax::stmts::StructPatFieldSyntax::*;
    bosp_short: (SpShort(id), fts, env, locals) =>
        BindOneStructPatField(
            IdToStr(id),
            FieldTyLookup(IdToStr(id), fts),
            crate::syntax::stmts::CompactPatSyntax::PatId(id),
            env,
            locals,
        );
    bosp_bind: (SpBind(id, pat), fts, env, locals) =>
        BindOneStructPatField(IdToStr(id), FieldTyLookup(IdToStr(id), fts), pat, env, locals);
}

#[k::function(total, internal)]
pub fn BindOneStructPatField(
    _fname: Term<String>,
    found: Term<OptType>,
    pat: Term<CompactPat>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindOneStructPatField;
    use OptTypeCtor::*;
    use StmtCheckResCtor::*;
    bospf_none: (_, NoTy(), _, _, _) => ScErr("unknown field in struct destructuring pattern");
    bospf_some: (_, SomeTy(fty), pat, env, locals) => BindPatType(pat, fty, env, locals);
}

// ============================================================================
// Return, assignment, for-loops, if-else helpers
// ============================================================================

#[k::function(total, internal)]
pub fn CheckReturnUnit(
    ret: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckReturnUnit;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;
    cru_ok: (TTuple(TyNil()), env, locals) => ScOk(env, locals, true);
    #[k::equation(owise)]
    cru_err: (_, _, _) => ScErr("bare return requires unit [] return type");
}

#[k::function(total, internal)]
pub fn CheckReturnVal(
    res: Term<ExprCheckRes>,
    ret: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckReturnVal;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    crv_err: (EcErr(msg), _, _, _) => ScErr(msg);
    crv_ok: (EcOk(ty, is_lit, lv), ret, env, locals) =>
        CheckReturnValFits(ty, is_lit, lv, ret, env, locals);
}

#[k::function(total, internal)]
pub fn CheckReturnValFits(
    ty: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    ret: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes> {
    if ExprFitsType(ty, is_lit, lv, ret) {
        StmtCheckResCtor::ScOk(env, locals, true)
    } else {
        StmtCheckResCtor::ScErr("return expression type does not match circuit return type")
    }
}

#[k::function(total, internal)]
pub fn CheckAssignStmt(
    target: Term<LedgerTargetRes>,
    rhs: Term<ExprCheckRes>,
    in_ctor: Term<Bool>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckAssignStmt;
    use LedgerTargetResCtor::*;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    cas_lt_err: (LtErr(msg), _, _, _, _) => ScErr(msg);
    cas_lt_not: (LtNot(), _, _, _, _) => ScErr("assignment target must be a ledger cell");
    cas_rhs_err: (LtOk(_, _), EcErr(msg), _, _, _) => ScErr(msg);
    cas_ok: (LtOk(adt, sealed), EcOk(rty, is_lit, lv), in_ctor, env, locals) =>
        CheckAssignStmtValid(adt, sealed, rty, is_lit, lv, in_ctor, env, locals);
}

#[k::function(total, internal)]
pub fn CheckAssignStmtValid(
    adt: Term<CType>,
    sealed: Term<Bool>,
    rty: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    in_ctor: Term<Bool>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes> {
    if sealed && !in_ctor {
        StmtCheckResCtor::ScErr("cannot mutate sealed ledger field outside constructor")
    } else if !IsValueType(adt) {
        StmtCheckResCtor::ScErr("cannot assign directly to ledger ADT (use method call)")
    } else if !ExprFitsType(rty, is_lit, lv, adt) {
        StmtCheckResCtor::ScErr("ledger cell assignment type mismatch")
    } else {
        StmtCheckResCtor::ScOk(env, locals, false)
    }
}

#[k::function(total, internal)]
pub fn CheckCounterAssignStmt(
    target: Term<LedgerTargetRes>,
    rhs: Term<ExprCheckRes>,
    in_ctor: Term<Bool>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckCounterAssignStmt;
    use LedgerTargetResCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    ccas_lt_err: (LtErr(msg), _, _, _, _) => ScErr(msg);
    ccas_lt_not: (LtNot(), _, _, _, _) => ScErr("+=/-= target must be a ledger Counter");
    ccas_rhs_err: (LtOk(_, _), EcErr(msg), _, _, _) => ScErr(msg);
    ccas_counter: (LtOk(TCounter(), sealed), EcOk(rty, is_lit, lv), in_ctor, env, locals) =>
        CheckCounterAssignValid(sealed, rty, is_lit, lv, in_ctor, env, locals);
    #[k::equation(owise)]
    ccas_non_counter: (_, _, _, _, _) => ScErr("+=/-= requires a ledger Counter");
}

#[k::function(total, internal)]
pub fn CheckCounterAssignValid(
    sealed: Term<Bool>,
    rty: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    in_ctor: Term<Bool>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes> {
    if sealed && !in_ctor {
        StmtCheckResCtor::ScErr("cannot mutate sealed ledger field outside constructor")
    } else if !ExprFitsType(rty, is_lit, lv, Uint16Type()) {
        StmtCheckResCtor::ScErr("Counter +=/-= operand must fit in Uint<16>")
    } else {
        StmtCheckResCtor::ScOk(env, locals, false)
    }
}

#[k::function(total, internal)]
pub fn CheckForRange(
    name: Term<String>,
    lo: Term<IntOrErr>,
    hi: Term<IntOrErr>,
    body: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckForRange;
    use IntOrErrCtor::*;
    use StmtCheckResCtor::*;
    cfr_elo: (_, ErrInt(msg), _, _, _, _, _, _, _, _) => ScErr(msg);
    cfr_ehi: (_, OkInt(_), ErrInt(msg), _, _, _, _, _, _, _) => ScErr(msg);
    cfr_ok: (name, OkInt(a), OkInt(b), body, env, locals, ret, genv, in_ctor, tbl) =>
        CheckForRangeBounds(name, a, b, body, env, locals, ret, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn CheckForRangeBounds(
    name: Term<String>,
    lo: Term<Int>,
    hi: Term<Int>,
    body: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes> {
    if lo < 0 || hi < lo {
        StmtCheckResCtor::ScErr("invalid for-loop range bounds")
    } else {
        let idx_ty = CTypeCtor::TUint(CMaxInt(hi - 1, 0));
        RestoreScopeNoRet(
            CheckStmt(
                body,
                TyEnvCtor::TEnvCons(name, idx_ty, env),
                CNameListCtor::NmCons(name, CNameListCtor::NmNil()),
                ret,
                genv,
                in_ctor,
                tbl,
            ),
            env,
            locals,
        )
    }
}

#[k::function(total, internal)]
pub fn CheckForEach(
    name: Term<String>,
    iter: Term<ExprCheckRes>,
    body: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckForEach;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    cfe_err: (_, EcErr(msg), _, _, _, _, _, _, _) => ScErr(msg);
    cfe_ok: (name, EcOk(ity, _, _), body, env, locals, ret, genv, in_ctor, tbl) =>
        CheckForEachIter(
            name,
            ExtractIterableElem(PeelNewType(ity)),
            body,
            env,
            locals,
            ret,
            genv,
            in_ctor,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn ExtractIterableElem(ty: Term<CType>) -> Term<TypeOrErr>;

k::equations! {
    for ExtractIterableElem;
    use CTypeCtor::*;
    use TypeOrErrCtor::*;
    eie_vec: TVector(_, elem) => OkTy(elem);
    eie_tup: TTuple(ts) => JoinTypeList(ts);
    #[k::equation(owise)]
    eie_err: _ => ErrTy("for-of iterable must be a Vector or uniform Tuple");
}

#[k::function(total, internal)]
pub fn CheckForEachIter(
    name: Term<String>,
    elem: Term<TypeOrErr>,
    body: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckForEachIter;
    use TypeOrErrCtor::*;
    use StmtCheckResCtor::*;
    cfei_err: (_, ErrTy(msg), _, _, _, _, _, _, _) => ScErr(msg);
    cfei_ok: (name, OkTy(ety), body, env, locals, ret, genv, in_ctor, tbl) =>
        RestoreScopeNoRet(
            CheckStmt(
                body,
                TyEnvCtor::TEnvCons(name, ety, env),
                CNameListCtor::NmCons(name, CNameListCtor::NmNil()),
                ret,
                genv,
                in_ctor,
                tbl,
            ),
            env,
            locals,
        );
}

#[k::function(total, internal)]
pub fn CheckExprStmt(
    res: Term<ExprCheckRes>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckExprStmt;
    use ExprCheckResCtor::*;
    use StmtCheckResCtor::*;
    ces_err: (EcErr(msg), _, _) => ScErr(msg);
    ces_ok: (EcOk(_, _, _), env, locals) => ScOk(env, locals, false);
}

#[k::function(total, internal)]
pub fn RestoreScope(
    res: Term<StmtCheckRes>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for RestoreScope;
    use StmtCheckResCtor::*;
    rs_err: (ScErr(msg), _, _) => ScErr(msg);
    rs_ok: (ScOk(_, _, ret), env, locals) => ScOk(env, locals, ret);
}

#[k::function(total, internal)]
pub fn RestoreScopeNoRet(
    res: Term<StmtCheckRes>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for RestoreScopeNoRet;
    use StmtCheckResCtor::*;
    rsnr_err: (ScErr(msg), _, _) => ScErr(msg);
    rsnr_ok: (ScOk(_, _, _), env, locals) => ScOk(env, locals, false);
}

#[k::function(total, internal)]
pub fn CheckIfOnly(
    cond: Term<ExprCheckRes>,
    then_s: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckIfOnly;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    cio_err: (EcErr(msg), _, _, _, _, _, _, _) => ScErr(msg);
    cio_ok: (EcOk(TBool(), _, _), then_s, env, locals, ret, genv, in_ctor, tbl) =>
        RestoreScopeNoRet(
            CheckStmt(then_s, env, CNameListCtor::NmNil(), ret, genv, in_ctor, tbl),
            env,
            locals,
        );
    #[k::equation(owise)]
    cio_bad_cond: (_, _, _, _, _, _, _, _) => ScErr("if condition must be Boolean");
}

#[k::function(total, internal)]
pub fn CheckIfElse(
    cond: Term<ExprCheckRes>,
    then_s: Term<CompactStmt>,
    else_s: Term<CompactStmt>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CheckIfElse;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use StmtCheckResCtor::*;
    cie_err: (EcErr(msg), _, _, _, _, _, _, _, _) => ScErr(msg);
    cie_ok: (EcOk(TBool(), _, _), then_s, else_s, env, locals, ret, genv, in_ctor, tbl) =>
        CombineIfElseRes(
            CheckStmt(then_s, env, CNameListCtor::NmNil(), ret, genv, in_ctor, tbl),
            CheckStmt(else_s, env, CNameListCtor::NmNil(), ret, genv, in_ctor, tbl),
            env,
            locals,
        );
    #[k::equation(owise)]
    cie_bad_cond: (_, _, _, _, _, _, _, _, _) => ScErr("if condition must be Boolean");
}

#[k::function(total, internal)]
pub fn CombineIfElseRes(
    r1: Term<StmtCheckRes>,
    r2: Term<StmtCheckRes>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for CombineIfElseRes;
    use StmtCheckResCtor::*;
    cier_e1: (ScErr(msg), _, _, _) => ScErr(msg);
    cier_e2: (ScOk(_, _, _), ScErr(msg), _, _) => ScErr(msg);
    cier_ok: (ScOk(_, _, b1), ScOk(_, _, b2), env, locals) => ScOk(env, locals, b1 && b2);
}

// ============================================================================
// Ledger target chain resolution (`x`, `kernel`, `m.lookup(k)`, `m.lookup(k1).lookup(k2)`)
// ============================================================================

#[k::function(total, internal)]
pub fn ResolveLedgerTarget(
    expr: Term<CompactExpr>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<LedgerTargetRes>;

k::equations! {
    for ResolveLedgerTarget;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use LedgerTargetResCtor::*;

    rlt_var: (VarRef(id), env, _, _, tbl) =>
        ResolveLedgerTargetVar(IdToStr(id), LookupTyEnv(IdToStr(id), env), tbl);
    rlt_meth: (MethodCall(base, m, args), env, genv, in_ctor, tbl) =>
        ResolveLedgerTargetChain(
            ResolveLedgerTarget(base, env, genv, in_ctor, tbl),
            IdToStr(m),
            args,
            env,
            genv,
            in_ctor,
            tbl,
        );
    #[k::equation(owise)]
    rlt_other: (_, _, _, _, _) => LtNot();
}

#[k::function(total, internal)]
pub fn ResolveLedgerTargetVar(
    name: Term<String>,
    local: Term<OptType>,
    tbl: Term<DeclTable>,
) -> Term<LedgerTargetRes>;

k::equations! {
    for ResolveLedgerTargetVar;
    use OptTypeCtor::*;
    use LedgerTargetResCtor::*;
    rltv_shadow: (_, SomeTy(_), _) => LtNot();
    rltv_check: (name, NoTy(), tbl) => ResolveLedgerTargetFound(LookupLedgerOrKernel(name, tbl));
}

#[k::function(total, internal)]
pub fn ResolveLedgerTargetFound(found: Term<OptLedger>) -> Term<LedgerTargetRes>;

k::equations! {
    for ResolveLedgerTargetFound;
    use OptLedgerCtor::*;
    use LedgerTargetResCtor::*;
    rltf_no: NoLed() => LtNot();
    rltf_yes: SomeLed(adt, sealed) => LtOk(adt, sealed);
}

#[k::function(total, internal)]
pub fn ResolveLedgerTargetChain(
    base: Term<LedgerTargetRes>,
    method: Term<String>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<LedgerTargetRes>;

k::equations! {
    for ResolveLedgerTargetChain;
    use LedgerTargetResCtor::*;
    use CTypeCtor::*;
    rltc_not: (LtNot(), _, _, _, _, _, _) => LtNot();
    rltc_err: (LtErr(msg), _, _, _, _, _, _) => LtErr(msg);
    rltc_map: (LtOk(TMap(kt, vt), sealed), m, args, env, genv, in_ctor, tbl) =>
        ResolveLedgerTargetMapStep(kt, vt, sealed, m, args, env, genv, in_ctor, tbl);
    #[k::equation(owise)]
    rltc_other: (_, _, _, _, _, _, _) => LtNot();
}

#[k::function(total, internal)]
pub fn ResolveLedgerTargetMapStep(
    kt: Term<CType>,
    vt: Term<CType>,
    sealed: Term<Bool>,
    m: Term<String>,
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<LedgerTargetRes> {
    if m.eq::<String>("lookup") {
        CheckLedgerLookupArg(CheckArgGroup(args, env, genv, in_ctor, tbl), kt, vt, sealed)
    } else {
        LedgerTargetResCtor::LtNot()
    }
}

#[k::function(total, internal)]
pub fn CheckLedgerLookupArg(
    args: Term<TypeListOrErr>,
    kt: Term<CType>,
    vt: Term<CType>,
    sealed: Term<Bool>,
) -> Term<LedgerTargetRes>;

k::equations! {
    for CheckLedgerLookupArg;
    use TypeListOrErrCtor::*;
    use CTypeListCtor::*;
    use LedgerTargetResCtor::*;
    clla_err: (ErrTyList(msg), _, _, _) => LtErr(msg);
    clla_one: (OkTyList(TyCons(a, TyNil())), kt, vt, sealed) =>
        CheckLedgerLookupArgMatch(a, kt, vt, sealed);
    #[k::equation(owise)]
    clla_arity: (_, _, _, _) => LtErr("Map.lookup expects 1 key argument");
}

#[k::function(total, internal)]
pub fn CheckLedgerLookupArgMatch(
    a: Term<CType>,
    kt: Term<CType>,
    vt: Term<CType>,
    sealed: Term<Bool>,
) -> Term<LedgerTargetRes> {
    if IsSubType(a, kt) {
        LedgerTargetResCtor::LtOk(vt, sealed)
    } else {
        LedgerTargetResCtor::LtErr("Map.lookup key type mismatch")
    }
}

// ============================================================================
// Expression typechecking
// ============================================================================

#[k::function(total, internal)]
pub fn ExprFitsType(
    ty: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    dst: Term<CType>,
) -> Term<Bool> {
    if IsSubType(ty, dst) {
        true
    } else if is_lit {
        LitFitsType(lv, dst)
    } else {
        false
    }
}

#[k::function(total, internal)]
pub fn LitFitsType(lv: Term<Int>, dst: Term<CType>) -> Term<Bool>;

k::equations! {
    for LitFitsType;
    use CTypeCtor::*;
    lft_field: (v, TField()) => (v >= 0) && (v < FrPrime());
    lft_uint: (v, TUint(m)) => (v >= 0) && (v <= m);
    #[k::equation(owise)]
    lft_other: (_, _) => false;
}

#[k::function(total, internal)]
pub fn CheckExpr(
    e: Term<CompactExpr>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use DeclTableCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;

    ce_nat: (NatLit(n), _, _, _, _) => CheckNatLit(ParseNat(n));
    ce_true: (true, _, _, _, _) => EcOk(TBool(), false, 0);
    ce_false: (false, _, _, _, _) => EcOk(TBool(), false, 0);
    ce_str: (StrLit(s), _, _, _, _) => EcOk(TBytes(IntListLen(ParseStrBytes(s))), false, 0);
    ce_var: (VarRef(id), env, _, _, tbl) =>
        CheckVarRef(IdToStr(id), LookupTyEnv(IdToStr(id), env), tbl);
    ce_tup_empty: (TupleEmpty(), _, _, _, _) => EcOk(TTuple(TyNil()), false, 0);
    ce_tup_one: (TupleOne(a), env, genv, in_ctor, tbl) =>
        WrapTupleExprRes(CheckOneTupleArg(a, env, genv, in_ctor, tbl));
    ce_tup_many: (TupleMany(es), env, genv, in_ctor, tbl) =>
        WrapTupleExprRes(CheckTupleArgPairList(es, env, genv, in_ctor, tbl));
    ce_bytes_empty: (BytesEmpty(), _, _, _, _) => EcOk(TBytes(0), false, 0);
    ce_bytes_one: (BytesOne(a), env, genv, in_ctor, tbl) =>
        WrapBytesLitRes(CheckOneBytesArg(a, env, genv, in_ctor, tbl));
    ce_bytes_many: (BytesMany(es), env, genv, in_ctor, tbl) =>
        WrapBytesLitRes(CheckBytesArgPairList(es, env, genv, in_ctor, tbl));
    ce_slit_empty: (StructLitEmpty(id), _, genv, _, Decls(td, _, _, _, _, _, std)) =>
        CheckStructLitEmpty(
            ResolveValueType(crate::syntax::types::CompactTypeSyntax::TyNamed(id), genv, td, std),
        );
    ce_slit: (StructLit(id, fs), env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)) =>
        CheckStructLit(
            ResolveValueType(crate::syntax::types::CompactTypeSyntax::TyNamed(id), genv, td, std),
            fs,
            env,
            genv,
            in_ctor,
            Decls(td, m, l, c, w, cr, std),
        );
    ce_gslit_empty: (GenericStructLitEmpty(id, ga), _, genv, _, Decls(td, _, _, _, _, _, std)) =>
        CheckStructLitEmpty(
            ResolveValueType(crate::syntax::types::CompactTypeSyntax::TyApp(id, ga), genv, td, std),
        );
    ce_gslit: (GenericStructLit(id, ga, fs), env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)) =>
        CheckStructLit(
            ResolveValueType(crate::syntax::types::CompactTypeSyntax::TyApp(id, ga), genv, td, std),
            fs,
            env,
            genv,
            in_ctor,
            Decls(td, m, l, c, w, cr, std),
        );
    ce_assert: (AssertExpr(c, m), env, genv, in_ctor, tbl) =>
        CheckAssert(CheckExpr(c, env, genv, in_ctor, tbl), m);
    ce_disclose: (DiscloseExpr(x), env, genv, in_ctor, tbl) => CheckExpr(x, env, genv, in_ctor, tbl);
    ce_default: (DefaultExpr(ty), _, genv, _, Decls(td, _, _, _, _, _, std)) =>
        CheckDefaultType(ResolveValueType(ty, genv, td, std));
    ce_pad: (PadExpr(len, s), _, genv, _, _) =>
        CheckPadExpr(ResolveTSize(len, genv), IntListLen(ParseStrBytes(s)));
    ce_slice: (SliceExpr(len, base, start), env, genv, in_ctor, tbl) =>
        CheckSliceExpr(
            ResolveTSize(len, genv),
            CheckExpr(base, env, genv, in_ctor, tbl),
            CheckExpr(start, env, genv, in_ctor, tbl),
        );
    ce_map_one: (MapOne(fun, vec), env, genv, in_ctor, tbl) =>
        CheckMapExpr(fun, ExtractVecLenElem(CheckExpr(vec, env, genv, in_ctor, tbl)), env, genv, in_ctor, tbl);
    ce_map_many: (MapMany(fun, vecs), env, genv, in_ctor, tbl) =>
        CheckMapExpr(fun, CheckVecListElems(vecs, env, genv, in_ctor, tbl), env, genv, in_ctor, tbl);
    ce_fold_one: (FoldOne(fun, init, vec), env, genv, in_ctor, tbl) =>
        CheckFoldExpr(
            fun,
            CheckExpr(init, env, genv, in_ctor, tbl),
            ExtractVecLenElem(CheckExpr(vec, env, genv, in_ctor, tbl)),
            env,
            genv,
            in_ctor,
            tbl,
        );
    ce_fold_many: (FoldMany(fun, init, vecs), env, genv, in_ctor, tbl) =>
        CheckFoldExpr(
            fun,
            CheckExpr(init, env, genv, in_ctor, tbl),
            CheckVecListElems(vecs, env, genv, in_ctor, tbl),
            env,
            genv,
            in_ctor,
            tbl,
        );
    ce_idx: (Index(b, i), env, genv, in_ctor, tbl) =>
        CheckIndex(CheckExpr(b, env, genv, in_ctor, tbl), CheckExpr(i, env, genv, in_ctor, tbl));
    ce_field: (FieldAccess(base, field), env, genv, in_ctor, tbl) =>
        CheckFieldAccess(base, IdToStr(field), env, genv, in_ctor, tbl);
    ce_meth: (MethodCall(base, m, args), env, genv, in_ctor, tbl) =>
        CheckMethodCall(
            ResolveLedgerTarget(base, env, genv, in_ctor, tbl),
            IdToStr(m),
            CheckArgGroup(args, env, genv, in_ctor, tbl),
            in_ctor,
            tbl,
        );
    ce_call: (Call(id, args), env, genv, in_ctor, tbl) =>
        CheckCall(IdToStr(id), CheckArgGroup(args, env, genv, in_ctor, tbl), genv, in_ctor, tbl);
    ce_gcall: (GenericCall(id, ga, args), env, genv, in_ctor, tbl) =>
        CheckGenericCall(
            IdToStr(id),
            ga,
            CheckArgGroup(args, env, genv, in_ctor, tbl),
            genv,
            in_ctor,
            tbl,
        );
    ce_not: (Not(x), env, genv, in_ctor, tbl) => CheckNot(CheckExpr(x, env, genv, in_ctor, tbl));
    ce_neg: (Neg(x), env, genv, in_ctor, tbl) => CheckNeg(CheckExpr(x, env, genv, in_ctor, tbl));
    ce_cast: (Cast(x, ty), env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)) =>
        CheckCast(
            CheckExpr(x, env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)),
            ResolveValueType(ty, genv, td, std),
        );
    ce_add: (Add(a, b), env, genv, in_ctor, tbl) =>
        CheckArith(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl), 0);
    ce_sub: (Sub(a, b), env, genv, in_ctor, tbl) =>
        CheckArith(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl), 1);
    ce_mul: (Mul(a, b), env, genv, in_ctor, tbl) =>
        CheckArith(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl), 2);
    ce_lt: (Lt(a, b), env, genv, in_ctor, tbl) =>
        CheckRel(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_le: (Le(a, b), env, genv, in_ctor, tbl) =>
        CheckRel(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_gt: (Gt(a, b), env, genv, in_ctor, tbl) =>
        CheckRel(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_ge: (Ge(a, b), env, genv, in_ctor, tbl) =>
        CheckRel(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_eq: (Eq(a, b), env, genv, in_ctor, tbl) =>
        CheckEq(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_neq: (Neq(a, b), env, genv, in_ctor, tbl) =>
        CheckEq(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_and: (And(a, b), env, genv, in_ctor, tbl) =>
        CheckLogic(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_or: (Or(a, b), env, genv, in_ctor, tbl) =>
        CheckLogic(CheckExpr(a, env, genv, in_ctor, tbl), CheckExpr(b, env, genv, in_ctor, tbl));
    ce_tern: (Ternary(c, t, f), env, genv, in_ctor, tbl) =>
        CheckTernary(
            CheckExpr(c, env, genv, in_ctor, tbl),
            CheckExpr(t, env, genv, in_ctor, tbl),
            CheckExpr(f, env, genv, in_ctor, tbl),
        );
}

#[k::function(total, internal)]
pub fn CheckNatLit(v: Term<Int>) -> Term<ExprCheckRes> {
    if v >= FrPrime() {
        ExprCheckResCtor::EcErr("integer literal exceeds Field modulus")
    } else if v <= MaxUintVal() {
        ExprCheckResCtor::EcOk(CTypeCtor::TUint(v), true, v)
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TField(), true, v)
    }
}

#[k::function(total, internal)]
pub fn CheckVarRef(name: Term<String>, local: Term<OptType>, tbl: Term<DeclTable>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckVarRef;
    use OptTypeCtor::*;
    use ExprCheckResCtor::*;
    cvr_local: (_, SomeTy(t), _) => EcOk(t, false, 0);
    cvr_ledger: (name, NoTy(), tbl) => CheckLedgerVarRef(LookupLedgerOrKernel(name, tbl));
}

#[k::function(total, internal)]
pub fn CheckLedgerVarRef(found: Term<OptLedger>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckLedgerVarRef;
    use OptLedgerCtor::*;
    use ExprCheckResCtor::*;
    clvr_none: NoLed() => EcErr("unbound variable");
    clvr_some: SomeLed(t, _) => CheckLedgerVarIsValue(t);
}

#[k::function(total, internal)]
pub fn CheckLedgerVarIsValue(t: Term<CType>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckLedgerVarIsValue;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;
    clviv_counter: TCounter() => EcOk(Uint64Type(), false, 0);
    #[k::equation(owise)]
    clviv_other: t => CheckLedgerVarIsValuePlain(t);
}

#[k::function(total, internal)]
pub fn CheckLedgerVarIsValuePlain(t: Term<CType>) -> Term<ExprCheckRes> {
    if IsValueType(t) {
        ExprCheckResCtor::EcOk(t, false, 0)
    } else {
        ExprCheckResCtor::EcErr("ledger ADT cannot be used as a plain value (call a method)")
    }
}

// ============================================================================
// Tuples & Bytes literals (with `...spread`)
// ============================================================================

#[k::function(total, internal)]
pub fn WrapTupleExprRes(res: Term<TypeListOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for WrapTupleExprRes;
    use TypeListOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    wter_err: ErrTyList(msg) => EcErr(msg);
    wter_ok: OkTyList(ts) => EcOk(TTuple(ts), false, 0);
}

#[k::function(total, internal)]
pub fn CheckTupleArgPairList(
    es: Term<TupleArgPairList>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeListOrErr>;

k::equations! {
    for CheckTupleArgPairList;
    use crate::syntax::exprs::TupleArgPairListSyntax::*;
    ctae_cons: (TapCons(h, t), env, genv, in_ctor, tbl) =>
        AppendTypeListOrErr(
            CheckOneTupleArg(h, env, genv, in_ctor, tbl),
            CheckTupleArgPairList(t, env, genv, in_ctor, tbl),
        );
    ctae_pair: (TapPair(h, last), env, genv, in_ctor, tbl) =>
        AppendTypeListOrErr(
            CheckOneTupleArg(h, env, genv, in_ctor, tbl),
            CheckOneTupleArg(last, env, genv, in_ctor, tbl),
        );
}

#[k::function(total, internal)]
pub fn CheckOneTupleArg(
    a: Term<TupleArg>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeListOrErr>;

k::equations! {
    for CheckOneTupleArg;
    use crate::syntax::exprs::TupleArgSyntax::*;
    cota_spread: (SpreadArg(e), env, genv, in_ctor, tbl) =>
        ExtractTupleSpreadTypes(CheckExpr(e, env, genv, in_ctor, tbl));
    #[k::equation(owise)]
    cota_single: (e, env, genv, in_ctor, tbl) =>
        WrapSingleExprTypeList(CheckExpr(e, env, genv, in_ctor, tbl));
}

#[k::function(total, internal)]
pub fn WrapSingleExprTypeList(res: Term<ExprCheckRes>) -> Term<TypeListOrErr>;

k::equations! {
    for WrapSingleExprTypeList;
    use ExprCheckResCtor::*;
    use TypeListOrErrCtor::*;
    use CTypeListCtor::*;
    wsetl_err: EcErr(msg) => ErrTyList(msg);
    wsetl_ok: EcOk(t, _, _) => OkTyList(TyCons(t, TyNil()));
}

#[k::function(total, internal)]
pub fn ExtractTupleSpreadTypes(res: Term<ExprCheckRes>) -> Term<TypeListOrErr>;

k::equations! {
    for ExtractTupleSpreadTypes;
    use ExprCheckResCtor::*;
    use TypeListOrErrCtor::*;
    etst_err: EcErr(msg) => ErrTyList(msg);
    etst_ok: EcOk(ty, _, _) => SpreadTypeToList(PeelNewType(ty));
}

#[k::function(total, internal)]
pub fn SpreadTypeToList(ty: Term<CType>) -> Term<TypeListOrErr>;

k::equations! {
    for SpreadTypeToList;
    use CTypeCtor::*;
    use TypeListOrErrCtor::*;
    sttl_vec: TVector(n, e) => OkTyList(RepeatType(n, e));
    sttl_tup: TTuple(ts) => OkTyList(ts);
    #[k::equation(owise)]
    sttl_err: _ => ErrTyList("spread in tuple/vector requires Vector or Tuple");
}

#[k::function(total, internal)]
pub fn AppendTypeListOrErr(a: Term<TypeListOrErr>, b: Term<TypeListOrErr>) -> Term<TypeListOrErr>;

k::equations! {
    for AppendTypeListOrErr;
    use TypeListOrErrCtor::*;
    atloe_ea: (ErrTyList(msg), _) => ErrTyList(msg);
    atloe_eb: (OkTyList(_), ErrTyList(msg)) => ErrTyList(msg);
    atloe_ok: (OkTyList(ts1), OkTyList(ts2)) => OkTyList(TypeListAppend(ts1, ts2));
}

#[k::function(total, internal)]
pub fn WrapBytesLitRes(res: Term<IntOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for WrapBytesLitRes;
    use IntOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    wblr_err: ErrInt(msg) => EcErr(msg);
    wblr_ok: OkInt(n) => EcOk(TBytes(n), false, 0);
}

#[k::function(total, internal)]
pub fn CheckBytesArgPairList(
    es: Term<TupleArgPairList>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<IntOrErr>;

k::equations! {
    for CheckBytesArgPairList;
    use crate::syntax::exprs::TupleArgPairListSyntax::*;
    cbae_cons: (TapCons(h, t), env, genv, in_ctor, tbl) =>
        AddIntOrErr(
            CheckOneBytesArg(h, env, genv, in_ctor, tbl),
            CheckBytesArgPairList(t, env, genv, in_ctor, tbl),
        );
    cbae_pair: (TapPair(h, last), env, genv, in_ctor, tbl) =>
        AddIntOrErr(
            CheckOneBytesArg(h, env, genv, in_ctor, tbl),
            CheckOneBytesArg(last, env, genv, in_ctor, tbl),
        );
}

#[k::function(total, internal)]
pub fn AddIntOrErr(a: Term<IntOrErr>, b: Term<IntOrErr>) -> Term<IntOrErr>;

k::equations! {
    for AddIntOrErr;
    use IntOrErrCtor::*;
    aioe_ea: (ErrInt(msg), _) => ErrInt(msg);
    aioe_eb: (OkInt(_), ErrInt(msg)) => ErrInt(msg);
    aioe_ok: (OkInt(x), OkInt(y)) => OkInt(x + y);
}

#[k::function(total, internal)]
pub fn CheckOneBytesArg(
    a: Term<TupleArg>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<IntOrErr>;

k::equations! {
    for CheckOneBytesArg;
    use crate::syntax::exprs::TupleArgSyntax::*;
    coba_spread: (SpreadArg(e), env, genv, in_ctor, tbl) =>
        CheckBytesSpread(CheckExpr(e, env, genv, in_ctor, tbl));
    #[k::equation(owise)]
    coba_single: (e, env, genv, in_ctor, tbl) =>
        CheckBytesSingle(CheckExpr(e, env, genv, in_ctor, tbl));
}

#[k::function(total, internal)]
pub fn CheckBytesSingle(res: Term<ExprCheckRes>) -> Term<IntOrErr>;

k::equations! {
    for CheckBytesSingle;
    use ExprCheckResCtor::*;
    use IntOrErrCtor::*;
    use CTypeCtor::*;
    cbs_err: EcErr(msg) => ErrInt(msg);
    cbs_ok: EcOk(t, is_lit, lv) => CheckBytesSingleFits(t, is_lit, lv);
}

#[k::function(total, internal)]
pub fn CheckBytesSingleFits(t: Term<CType>, is_lit: Term<Bool>, lv: Term<Int>) -> Term<IntOrErr> {
    if ExprFitsType(t, is_lit, lv, CTypeCtor::TUint(255)) {
        IntOrErrCtor::OkInt(1)
    } else {
        IntOrErrCtor::ErrInt("Bytes literal element must be Uint<8>")
    }
}

#[k::function(total, internal)]
pub fn CheckBytesSpread(res: Term<ExprCheckRes>) -> Term<IntOrErr>;

k::equations! {
    for CheckBytesSpread;
    use ExprCheckResCtor::*;
    use IntOrErrCtor::*;
    cbsp_err: EcErr(msg) => ErrInt(msg);
    cbsp_ok: EcOk(ty, _, _) => CheckBytesSpreadTy(PeelNewType(ty));
}

#[k::function(total, internal)]
pub fn CheckBytesSpreadTy(ty: Term<CType>) -> Term<IntOrErr>;

k::equations! {
    for CheckBytesSpreadTy;
    use CTypeCtor::*;
    use IntOrErrCtor::*;
    cbst_bytes: TBytes(n) => OkInt(n);
    cbst_vec: TVector(n, TUint(m)) => CheckBytesSpreadVec(n, m);
    #[k::equation(owise)]
    cbst_err: _ => ErrInt("Bytes spread requires Bytes<n> or Vector<n, Uint<8>>");
}

#[k::function(total, internal)]
pub fn CheckBytesSpreadVec(n: Term<Int>, m: Term<Int>) -> Term<IntOrErr> {
    if m <= 255 {
        IntOrErrCtor::OkInt(n)
    } else {
        IntOrErrCtor::ErrInt("Bytes spread vector elements must fit in Uint<8>")
    }
}

// ============================================================================
// Struct literal & Field/Enum access checking
// ============================================================================

#[k::function(total, internal)]
pub fn CheckStructLitEmpty(ty: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStructLitEmpty;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use CFieldTyListCtor::*;
    csle_err: ErrTy(msg) => EcErr(msg);
    csle_ok: OkTy(TStruct(n, FtNil())) => EcOk(TStruct(n, FtNil()), false, 0);
    csle_nonempty: OkTy(TStruct(_, FtCons(_, _, _))) => EcErr("missing required struct fields");
    #[k::equation(owise)]
    csle_not_struct: _ => EcErr("type is not a struct");
}

#[k::function(total, internal)]
pub fn CheckStructLit(
    ty: Term<TypeOrErr>,
    fs: Term<StructArgElems>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStructLit;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    csl_err: (ErrTy(msg), _, _, _, _, _) => EcErr(msg);
    csl_ok: (OkTy(TStruct(name, fts)), fs, env, genv, in_ctor, tbl) =>
        FinishStructLitCheck(
            TStruct(name, fts),
            fts,
            CheckStructArgElems(
                fs,
                TStruct(name, fts),
                fts,
                StructLitAccCtor::SlaOk(CNameListCtor::NmNil(), 0, false, false, false),
                true,
                env,
                genv,
                in_ctor,
                tbl,
            ),
        );
    #[k::equation(owise)]
    csl_not_struct: (_, _, _, _, _, _) => EcErr("type is not a struct");
}

#[k::function(total, internal)]
pub fn FinishStructLitCheck(
    sty: Term<CType>,
    fts: Term<CFieldTyList>,
    acc: Term<StructLitAcc>,
) -> Term<ExprCheckRes>;

k::equations! {
    for FinishStructLitCheck;
    use StructLitAccCtor::*;
    use ExprCheckResCtor::*;
    fslc_err: (_, _, SlaErr(msg)) => EcErr(msg);
    fslc_ok: (sty, fts, SlaOk(seen, _, _, _, has_spread)) =>
        FinishStructLitAllPresent(sty, fts, seen, has_spread);
}

#[k::function(total, internal)]
pub fn FinishStructLitAllPresent(
    sty: Term<CType>,
    fts: Term<CFieldTyList>,
    seen: Term<CNameList>,
    has_spread: Term<Bool>,
) -> Term<ExprCheckRes> {
    if has_spread || AllFieldsInList(fts, seen) {
        ExprCheckResCtor::EcOk(sty, false, 0)
    } else {
        ExprCheckResCtor::EcErr("missing field in struct literal")
    }
}

#[k::function(total, internal)]
pub fn AllFieldsInList(fts: Term<CFieldTyList>, seen: Term<CNameList>) -> Term<Bool>;

k::equations! {
    for AllFieldsInList;
    use CFieldTyListCtor::*;
    afil_nil: (FtNil(), _) => true;
    afil_cons: (FtCons(n, _, t), seen) => NameInList(n, seen) && AllFieldsInList(t, seen);
}

#[k::function(total, internal)]
pub fn FieldTyGetAt(fts: Term<CFieldTyList>, idx: Term<Int>) -> Term<OptType>;

k::equations! {
    for FieldTyGetAt;
    use CFieldTyListCtor::*;
    use OptTypeCtor::*;
    ftga_zero: (FtCons(_, ty, _), 0) => SomeTy(ty);
    #[k::requires(i > 0)]
    ftga_succ: (FtCons(_, _, t), i) => FieldTyGetAt(t, i - 1);
    #[k::equation(owise)]
    ftga_oob: (_, _) => NoTy();
}

#[k::function(total, internal)]
pub fn FieldNameGetAt(fts: Term<CFieldTyList>, idx: Term<Int>) -> Term<String>;

k::equations! {
    for FieldNameGetAt;
    use CFieldTyListCtor::*;
    fnga_zero: (FtCons(n, _, _), 0) => n;
    #[k::requires(i > 0)]
    fnga_succ: (FtCons(_, _, t), i) => FieldNameGetAt(t, i - 1);
    #[k::equation(owise)]
    fnga_oob: (_, _) => "";
}

#[k::function(total, internal)]
pub fn CheckStructArgElems(
    es: Term<StructArgElems>,
    sty: Term<CType>,
    fts: Term<CFieldTyList>,
    acc: Term<StructLitAcc>,
    is_first: Term<Bool>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StructLitAcc>;

k::equations! {
    for CheckStructArgElems;
    use crate::syntax::exprs::StructArgElemsSyntax::*;
    csae_cons: (Cons(h, t), sty, fts, acc, first, env, genv, in_ctor, tbl) =>
        CheckStructArgElems(
            t,
            sty,
            fts,
            CheckOneStructArg(h, sty, fts, acc, first, env, genv, in_ctor, tbl),
            false,
            env,
            genv,
            in_ctor,
            tbl,
        );
    #[k::equation(owise)]
    csae_single: (a, sty, fts, acc, first, env, genv, in_ctor, tbl) =>
        CheckOneStructArg(a, sty, fts, acc, first, env, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn CheckOneStructArg(
    a: Term<StructArg>,
    sty: Term<CType>,
    fts: Term<CFieldTyList>,
    acc: Term<StructLitAcc>,
    is_first: Term<Bool>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StructLitAcc>;

k::equations! {
    for CheckOneStructArg;
    use StructLitAccCtor::*;

    cosa_err: (_, _, _, SlaErr(msg), _, _, _, _, _) => SlaErr(msg);
    cosa_ok: (a, sty, fts, SlaOk(seen, idx, has_named, has_pos, has_spread), first, env, genv, in_ctor, tbl) =>
        CheckOneStructArgOk(a, sty, fts, seen, idx, has_named, has_pos, has_spread, first, env, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn CheckOneStructArgOk(
    a: Term<StructArg>,
    sty: Term<CType>,
    fts: Term<CFieldTyList>,
    seen: Term<CNameList>,
    idx: Term<Int>,
    has_named: Term<Bool>,
    has_pos: Term<Bool>,
    has_spread: Term<Bool>,
    is_first: Term<Bool>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<StructLitAcc>;

k::equations! {
    for CheckOneStructArgOk;
    use crate::syntax::exprs::StructArgSyntax::*;
    use crate::syntax::exprs::TupleArgSyntax::*;

    cosao_spread: (SpreadArg(e), sty, _, _, _, _, _, _, first, env, genv, in_ctor, tbl) =>
        CheckStructSpreadArg(first, CheckExpr(e, env, genv, in_ctor, tbl), sty);
    cosao_named: (SaNamed(id, e), _, fts, seen, idx, _, has_pos, has_spread, _, env, genv, in_ctor, tbl) =>
        CheckStructNamedArg(
            IdToStr(id),
            FieldTyLookup(IdToStr(id), fts),
            CheckExpr(e, env, genv, in_ctor, tbl),
            seen,
            idx,
            has_pos,
            has_spread,
        );
    #[k::equation(owise)]
    cosao_pos: (e, _, fts, seen, idx, has_named, _, _, _, env, genv, in_ctor, tbl) =>
        CheckStructPosArg(
            fts,
            FieldTyGetAt(fts, idx),
            CheckExpr(e, env, genv, in_ctor, tbl),
            seen,
            idx,
            has_named,
        );
}

#[k::function(total, internal)]
pub fn CheckStructSpreadArg(
    is_first: Term<Bool>,
    res: Term<ExprCheckRes>,
    sty: Term<CType>,
) -> Term<StructLitAcc>;

k::equations! {
    for CheckStructSpreadArg;
    use ExprCheckResCtor::*;
    use StructLitAccCtor::*;
    cssa_err: (_, EcErr(msg), _) => SlaErr(msg);
    cssa_ok: (first, EcOk(ty, _, _), sty) => CheckStructSpreadValid(first, ty, sty);
}

#[k::function(total, internal)]
pub fn CheckStructSpreadValid(
    is_first: Term<Bool>,
    ty: Term<CType>,
    sty: Term<CType>,
) -> Term<StructLitAcc> {
    if !is_first {
        StructLitAccCtor::SlaErr("spread in struct literal must be the first element")
    } else if !IsSubType(ty, sty) {
        StructLitAccCtor::SlaErr("struct spread expression type mismatch")
    } else {
        StructLitAccCtor::SlaOk(CNameListCtor::NmNil(), 0, true, false, true)
    }
}

#[k::function(total, internal)]
pub fn CheckStructNamedArg(
    fname: Term<String>,
    expected: Term<OptType>,
    val: Term<ExprCheckRes>,
    seen: Term<CNameList>,
    idx: Term<Int>,
    has_pos: Term<Bool>,
    has_spread: Term<Bool>,
) -> Term<StructLitAcc>;

k::equations! {
    for CheckStructNamedArg;
    use OptTypeCtor::*;
    use ExprCheckResCtor::*;
    use StructLitAccCtor::*;
    csna_none: (_, NoTy(), _, _, _, _, _) => SlaErr("unknown field in struct literal");
    csna_err: (_, SomeTy(_), EcErr(msg), _, _, _, _) => SlaErr(msg);
    csna_ok: (fname, SomeTy(ety), EcOk(vty, is_lit, lv), seen, idx, has_pos, has_spread) =>
        CheckStructNamedValid(fname, ety, vty, is_lit, lv, seen, idx, has_pos, has_spread);
}

#[k::function(total, internal)]
pub fn CheckStructNamedValid(
    fname: Term<String>,
    ety: Term<CType>,
    vty: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    seen: Term<CNameList>,
    idx: Term<Int>,
    has_pos: Term<Bool>,
    has_spread: Term<Bool>,
) -> Term<StructLitAcc> {
    if has_pos {
        StructLitAccCtor::SlaErr("cannot mix positional and named fields in struct literal")
    } else if NameInList(fname, seen) {
        StructLitAccCtor::SlaErr("duplicate field in struct literal")
    } else if !ExprFitsType(vty, is_lit, lv, ety) {
        StructLitAccCtor::SlaErr("struct field value type mismatch")
    } else {
        StructLitAccCtor::SlaOk(CNameListCtor::NmCons(fname, seen), idx, true, false, has_spread)
    }
}

#[k::function(total, internal)]
pub fn CheckStructPosArg(
    fts: Term<CFieldTyList>,
    expected: Term<OptType>,
    val: Term<ExprCheckRes>,
    seen: Term<CNameList>,
    idx: Term<Int>,
    has_named: Term<Bool>,
) -> Term<StructLitAcc>;

k::equations! {
    for CheckStructPosArg;
    use OptTypeCtor::*;
    use ExprCheckResCtor::*;
    use StructLitAccCtor::*;
    cspa_none: (_, NoTy(), _, _, _, _) => SlaErr("too many positional fields in struct literal");
    cspa_err: (_, SomeTy(_), EcErr(msg), _, _, _) => SlaErr(msg);
    cspa_ok: (fts, SomeTy(ety), EcOk(vty, is_lit, lv), seen, idx, has_named) =>
        CheckStructPosValid(FieldNameGetAt(fts, idx), ety, vty, is_lit, lv, seen, idx, has_named);
}

#[k::function(total, internal)]
pub fn CheckStructPosValid(
    fname: Term<String>,
    ety: Term<CType>,
    vty: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    seen: Term<CNameList>,
    idx: Term<Int>,
    has_named: Term<Bool>,
) -> Term<StructLitAcc> {
    if has_named {
        StructLitAccCtor::SlaErr("cannot mix positional and named/spread fields in struct literal")
    } else if !ExprFitsType(vty, is_lit, lv, ety) {
        StructLitAccCtor::SlaErr("positional struct field type mismatch")
    } else {
        StructLitAccCtor::SlaOk(CNameListCtor::NmCons(fname, seen), idx + 1, false, true, false)
    }
}

#[k::function(total, internal)]
pub fn CheckFieldAccess(
    base: Term<CompactExpr>,
    field: Term<String>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckFieldAccess;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use DeclTableCtor::*;

    cfa_var: (VarRef(id), field, env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)) =>
        CheckFieldAccessVar(
            IdToStr(id),
            field,
            LookupTyEnv(IdToStr(id), env),
            LookupTypeDecl(IdToStr(id), td),
            env,
            genv,
            in_ctor,
            Decls(td, m, l, c, w, cr, std),
        );
    #[k::equation(owise)]
    cfa_expr: (base, field, env, genv, in_ctor, tbl) =>
        CheckStructFieldOn(CheckExpr(base, env, genv, in_ctor, tbl), field);
}

#[k::function(total, internal)]
pub fn CheckFieldAccessVar(
    name: Term<String>,
    field: Term<String>,
    local: Term<OptType>,
    tdecl: Term<OptTypeDecl>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckFieldAccessVar;
    use OptTypeCtor::*;
    use OptTypeDeclCtor::*;
    cfav_enum: (_, field, NoTy(), SomeEnumTd(ename, _, vs), _, _, _, _) =>
        CheckEnumVariant(ename, vs, field);
    #[k::equation(owise)]
    cfav_struct: (name, field, local, _, _, _, _, tbl) =>
        CheckStructFieldOn(CheckVarRef(name, local, tbl), field);
}

#[k::function(total, internal)]
pub fn CheckEnumVariant(
    ename: Term<String>,
    vs: Term<CNameList>,
    variant: Term<String>,
) -> Term<ExprCheckRes> {
    if NameInList(variant, vs) {
        ExprCheckResCtor::EcOk(CTypeCtor::TEnum(ename, vs), false, 0)
    } else {
        ExprCheckResCtor::EcErr("unknown enum variant")
    }
}

#[k::function(total, internal)]
pub fn CheckStructFieldOn(base: Term<ExprCheckRes>, field: Term<String>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStructFieldOn;
    use ExprCheckResCtor::*;
    csfo_err: (EcErr(msg), _) => EcErr(msg);
    csfo_ok: (EcOk(ty, _, _), field) => CheckStructFieldInType(PeelNewType(ty), field);
}

#[k::function(total, internal)]
pub fn CheckStructFieldInType(ty: Term<CType>, field: Term<String>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStructFieldInType;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;
    csfit_struct: (TStruct(_, fts), field) => WrapOptFieldType(FieldTyLookup(field, fts));
    #[k::equation(owise)]
    csfit_err: (_, _) => EcErr("field access requires a struct or enum");
}

#[k::function(total, internal)]
pub fn WrapOptFieldType(found: Term<OptType>) -> Term<ExprCheckRes>;

k::equations! {
    for WrapOptFieldType;
    use OptTypeCtor::*;
    use ExprCheckResCtor::*;
    woft_no: NoTy() => EcErr("unknown struct field");
    woft_yes: SomeTy(t) => EcOk(t, false, 0);
}

// ============================================================================
// Pad, Slice, Map, Fold, Index, MethodCall, Call, GenericCall
// ============================================================================

#[k::function(total, internal)]
pub fn CheckPadExpr(len: Term<IntOrErr>, str_len: Term<Int>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckPadExpr;
    use IntOrErrCtor::*;
    use ExprCheckResCtor::*;
    cpe_err: (ErrInt(msg), _) => EcErr(msg);
    cpe_ok: (OkInt(n), slen) => CheckPadBounds(n, slen);
}

#[k::function(total, internal)]
pub fn CheckPadBounds(n: Term<Int>, slen: Term<Int>) -> Term<ExprCheckRes> {
    if n < 0 || slen > n {
        ExprCheckResCtor::EcErr("pad length is smaller than string byte length")
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TBytes(n), false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckSliceExpr(
    len: Term<IntOrErr>,
    base: Term<ExprCheckRes>,
    start: Term<ExprCheckRes>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckSliceExpr;
    use IntOrErrCtor::*;
    use ExprCheckResCtor::*;
    cse_el: (ErrInt(msg), _, _) => EcErr(msg);
    cse_eb: (OkInt(_), EcErr(msg), _) => EcErr(msg);
    cse_es: (OkInt(_), EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    cse_ok: (OkInt(k), EcOk(bty, _, _), EcOk(_, is_lit, start_v)) =>
        CheckSliceValid(k, PeelNewType(bty), is_lit, start_v);
}

#[k::function(total, internal)]
pub fn CheckSliceValid(
    k: Term<Int>,
    bty: Term<CType>,
    is_lit: Term<Bool>,
    start: Term<Int>,
) -> Term<ExprCheckRes> {
    if !is_lit || start < 0 || k < 0 {
        ExprCheckResCtor::EcErr("slice requires non-negative constant start index and length")
    } else {
        CheckSliceOnType(bty, start, k)
    }
}

#[k::function(total, internal)]
pub fn CheckSliceOnType(bty: Term<CType>, start: Term<Int>, k: Term<Int>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckSliceOnType;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;
    csot_vec: (TVector(n, elem), s, k) => CheckSliceVec(n, elem, s, k);
    csot_tup: (TTuple(ts), s, k) => CheckSliceTup(ts, s, k);
    csot_bytes: (TBytes(n), s, k) => CheckSliceBytes(n, s, k);
    #[k::equation(owise)]
    csot_err: (_, _, _) => EcErr("slice target must be Vector, Tuple, or Bytes");
}

#[k::function(total, internal)]
pub fn CheckSliceVec(
    n: Term<Int>,
    elem: Term<CType>,
    s: Term<Int>,
    k: Term<Int>,
) -> Term<ExprCheckRes> {
    if s + k > n {
        ExprCheckResCtor::EcErr("slice range out of vector bounds")
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TVector(k, elem), false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckSliceTup(ts: Term<CTypeList>, s: Term<Int>, k: Term<Int>) -> Term<ExprCheckRes> {
    if s + k > TypeListLen(ts) {
        ExprCheckResCtor::EcErr("slice range out of tuple bounds")
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TTuple(TypeListSlice(ts, s, k)), false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckSliceBytes(n: Term<Int>, s: Term<Int>, k: Term<Int>) -> Term<ExprCheckRes> {
    if s + k > n {
        ExprCheckResCtor::EcErr("slice range out of Bytes bounds")
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TBytes(k), false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckVecListElems(
    es: Term<ExprPairList>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<VecElemsRes>;

k::equations! {
    for CheckVecListElems;
    use crate::syntax::exprs::ExprPairListSyntax::*;
    cvle_cons: (EpCons(h, t), env, genv, in_ctor, tbl) =>
        CombineVecElems(
            ExtractVecLenElem(CheckExpr(h, env, genv, in_ctor, tbl)),
            CheckVecListElems(t, env, genv, in_ctor, tbl),
        );
    cvle_pair: (EpPair(h, last), env, genv, in_ctor, tbl) =>
        CombineVecElems(
            ExtractVecLenElem(CheckExpr(h, env, genv, in_ctor, tbl)),
            ExtractVecLenElem(CheckExpr(last, env, genv, in_ctor, tbl)),
        );
}

#[k::function(total, internal)]
pub fn ExtractVecLenElem(res: Term<ExprCheckRes>) -> Term<VecElemsRes>;

k::equations! {
    for ExtractVecLenElem;
    use ExprCheckResCtor::*;
    use VecElemsResCtor::*;
    evle_err: EcErr(msg) => VeErr(msg);
    evle_ok: EcOk(ty, _, _) => ExtractVecLenElemTy(PeelNewType(ty));
}

#[k::function(total, internal)]
pub fn ExtractVecLenElemTy(ty: Term<CType>) -> Term<VecElemsRes>;

k::equations! {
    for ExtractVecLenElemTy;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    use VecElemsResCtor::*;
    evlet_vec: TVector(n, elem) => VeOk(n, TyCons(elem, TyNil()));
    evlet_tup: TTuple(ts) => WrapTupleAsVecElem(TypeListLen(ts), JoinTypeList(ts));
    #[k::equation(owise)]
    evlet_err: _ => VeErr("map/fold expects Vector or uniform Tuple arguments");
}

#[k::function(total, internal)]
pub fn WrapTupleAsVecElem(n: Term<Int>, elem: Term<TypeOrErr>) -> Term<VecElemsRes>;

k::equations! {
    for WrapTupleAsVecElem;
    use TypeOrErrCtor::*;
    use CTypeListCtor::*;
    use VecElemsResCtor::*;
    wtave_err: (_, ErrTy(msg)) => VeErr(msg);
    wtave_ok: (n, OkTy(et)) => VeOk(n, TyCons(et, TyNil()));
}

#[k::function(total, internal)]
pub fn CombineVecElems(h: Term<VecElemsRes>, t: Term<VecElemsRes>) -> Term<VecElemsRes>;

k::equations! {
    for CombineVecElems;
    use VecElemsResCtor::*;
    cve_eh: (VeErr(msg), _) => VeErr(msg);
    cve_et: (VeOk(_, _), VeErr(msg)) => VeErr(msg);
    cve_ok: (VeOk(n1, ts1), VeOk(n2, ts2)) => CombineVecElemsMatch(n1, ts1, n2, ts2);
}

#[k::function(total, internal)]
pub fn CombineVecElemsMatch(
    n1: Term<Int>,
    ts1: Term<CTypeList>,
    n2: Term<Int>,
    ts2: Term<CTypeList>,
) -> Term<VecElemsRes> {
    if n1 != n2 {
        VecElemsResCtor::VeErr("map/fold vector arguments must have equal length")
    } else {
        VecElemsResCtor::VeOk(n1, TypeListAppend(ts1, ts2))
    }
}

#[k::function(total, internal)]
pub fn CheckMapExpr(
    fun: Term<FunExpr>,
    vecs: Term<VecElemsRes>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckMapExpr;
    use VecElemsResCtor::*;
    use ExprCheckResCtor::*;
    cme_err: (_, VeErr(msg), _, _, _, _) => EcErr(msg);
    cme_ok: (fun, VeOk(n, elem_tys), env, genv, in_ctor, tbl) =>
        WrapMapResult(n, CheckFunCall(fun, elem_tys, env, genv, in_ctor, tbl));
}

#[k::function(total, internal)]
pub fn WrapMapResult(n: Term<Int>, ret: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for WrapMapResult;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    wmr_err: (_, ErrTy(msg)) => EcErr(msg);
    wmr_ok: (n, OkTy(r)) => EcOk(TVector(n, r), false, 0);
}

#[k::function(total, internal)]
pub fn CheckFoldExpr(
    fun: Term<FunExpr>,
    init: Term<ExprCheckRes>,
    vecs: Term<VecElemsRes>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckFoldExpr;
    use ExprCheckResCtor::*;
    use VecElemsResCtor::*;
    cfold_ei: (_, EcErr(msg), _, _, _, _, _) => EcErr(msg);
    cfold_ev: (_, EcOk(_, _, _), VeErr(msg), _, _, _, _) => EcErr(msg);
    cfold_ok: (fun, EcOk(ity, _, _), VeOk(_, elem_tys), env, genv, in_ctor, tbl) =>
        CheckFoldFixpoint(
            fun,
            ity,
            elem_tys,
            CheckFunCall(fun, CTypeListCtor::TyCons(ity, elem_tys), env, genv, in_ctor, tbl),
            env,
            genv,
            in_ctor,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn CheckFoldFixpoint(
    fun: Term<FunExpr>,
    ity: Term<CType>,
    elem_tys: Term<CTypeList>,
    step1: Term<TypeOrErr>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckFoldFixpoint;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    cff_err: (_, _, _, ErrTy(msg), _, _, _, _) => EcErr(msg);
    cff_ok: (fun, ity, elem_tys, OkTy(r1), env, genv, in_ctor, tbl) =>
        CheckFoldFixpointStep(fun, ity, r1, elem_tys, env, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn CheckFoldFixpointStep(
    fun: Term<FunExpr>,
    ity: Term<CType>,
    r1: Term<CType>,
    elem_tys: Term<CTypeList>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes> {
    if IsSubType(r1, ity) {
        ExprCheckResCtor::EcOk(ity, false, 0)
    } else {
        CheckFoldJoined(fun, JoinTypes(ity, r1), elem_tys, env, genv, in_ctor, tbl)
    }
}

#[k::function(total, internal)]
pub fn CheckFoldJoined(
    fun: Term<FunExpr>,
    joined: Term<TypeOrErr>,
    elem_tys: Term<CTypeList>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckFoldJoined;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    cfj_err: (_, ErrTy(msg), _, _, _, _, _) => EcErr(msg);
    cfj_ok: (fun, OkTy(jt), elem_tys, env, genv, in_ctor, tbl) =>
        CheckFoldFinal(
            jt,
            CheckFunCall(fun, CTypeListCtor::TyCons(jt, elem_tys), env, genv, in_ctor, tbl),
        );
}

#[k::function(total, internal)]
pub fn CheckFoldFinal(jt: Term<CType>, step2: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckFoldFinal;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    cff2_err: (_, ErrTy(msg)) => EcErr(msg);
    cff2_ok: (jt, OkTy(r2)) => CheckFoldFinalCompat(jt, r2);
}

#[k::function(total, internal)]
pub fn CheckFoldFinalCompat(jt: Term<CType>, r2: Term<CType>) -> Term<ExprCheckRes> {
    if IsSubType(r2, jt) {
        ExprCheckResCtor::EcOk(jt, false, 0)
    } else {
        // Widen once more (e.g. Uint<8> -> Uint<16> -> Uint<17>) if still widening uints.
        WrapTypeOrErrAsExpr(JoinTypes(jt, r2))
    }
}

#[k::function(total, internal)]
pub fn WrapTypeOrErrAsExpr(res: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for WrapTypeOrErrAsExpr;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    wtoae_err: ErrTy(msg) => EcErr(msg);
    wtoae_ok: OkTy(t) => EcOk(t, false, 0);
}

#[k::function(total, internal)]
pub fn CheckFunCall(
    fun: Term<FunExpr>,
    arg_tys: Term<CTypeList>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for CheckFunCall;
    use crate::syntax::exprs::FunExprSyntax::*;
    use TypeListOrErrCtor::*;
    use DeclTableCtor::*;

    cfc_ref: (FnRef(id), arg_tys, _, genv, in_ctor, tbl) =>
        ExprResToTypeOrErr(CheckCall(IdToStr(id), OkTyList(arg_tys), genv, in_ctor, tbl));
    cfc_gref: (FnGenericRef(id, ga), arg_tys, _, genv, in_ctor, tbl) =>
        ExprResToTypeOrErr(CheckGenericCall(IdToStr(id), ga, OkTyList(arg_tys), genv, in_ctor, tbl));
    cfc_ae: (FnArrowExpr(ps, body), arg_tys, env, genv, in_ctor, tbl) =>
        CheckArrowExpr(
            BindArrowParams(ps, arg_tys, env, CNameListCtor::NmNil(), genv, tbl),
            body,
            genv,
            in_ctor,
            tbl,
        );
    cfc_ate: (FnArrowTypedExpr(ps, ret, body), arg_tys, env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)) =>
        CheckArrowTypedExpr(
            BindArrowParams(ps, arg_tys, env, CNameListCtor::NmNil(), genv, Decls(td, m, l, c, w, cr, std)),
            ResolveValueType(ret, genv, td, std),
            body,
            genv,
            in_ctor,
            Decls(td, m, l, c, w, cr, std),
        );
    cfc_ab: (FnArrowBlock(ps, body), arg_tys, env, genv, in_ctor, tbl) =>
        CheckArrowBlockUntyped(
            BindArrowParams(ps, arg_tys, env, CNameListCtor::NmNil(), genv, tbl),
            body,
            genv,
            in_ctor,
            tbl,
        );
    cfc_atb: (FnArrowTypedBlock(ps, ret, body), arg_tys, env, genv, in_ctor, Decls(td, m, l, c, w, cr, std)) =>
        CheckArrowTypedBlock(
            BindArrowParams(ps, arg_tys, env, CNameListCtor::NmNil(), genv, Decls(td, m, l, c, w, cr, std)),
            ResolveValueType(ret, genv, td, std),
            body,
            genv,
            in_ctor,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn ExprResToTypeOrErr(res: Term<ExprCheckRes>) -> Term<TypeOrErr>;

k::equations! {
    for ExprResToTypeOrErr;
    use ExprCheckResCtor::*;
    use TypeOrErrCtor::*;
    ertoe_err: EcErr(msg) => ErrTy(msg);
    ertoe_ok: EcOk(t, _, _) => OkTy(t);
}

#[k::function(total, internal)]
pub fn BindArrowParams(
    ps: Term<ArrowParamGroup>,
    args: Term<CTypeList>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindArrowParams;
    use crate::syntax::exprs::ArrowParamGroupSyntax::*;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;
    bap_empty: (EmptyArrowParams(), TyNil(), env, locals, _, _) => ScOk(env, locals, false);
    bap_nonempty: (ArrowParams(es), args, env, locals, genv, tbl) =>
        BindArrowParamElems(es, args, env, locals, genv, tbl);
    #[k::equation(owise)]
    bap_arity: (_, _, _, _, _, _) => ScErr("arrow function parameter count mismatch");
}

#[k::function(total, internal)]
pub fn BindArrowParamElems(
    es: Term<ArrowParamElems>,
    args: Term<CTypeList>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindArrowParamElems;
    use crate::syntax::exprs::ArrowParamElemsSyntax::*;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;
    bape_cc: (Cons(p, pt), TyCons(a, at), env, locals, genv, tbl) =>
        BindArrowParamThen(BindOneArrowParam(p, a, env, locals, genv, tbl), pt, at, genv, tbl);
    bape_cn: (Cons(_, _), TyNil(), _, _, _, _) => ScErr("arrow function has too many parameters");
    #[k::equation(owise)]
    bape_single: (p, args, env, locals, genv, tbl) =>
        BindArrowParamLast(p, args, env, locals, genv, tbl);
}

#[k::function(total, internal)]
pub fn BindArrowParamThen(
    res: Term<StmtCheckRes>,
    pt: Term<ArrowParamElems>,
    at: Term<CTypeList>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindArrowParamThen;
    use StmtCheckResCtor::*;
    bapt_err: (ScErr(msg), _, _, _, _) => ScErr(msg);
    bapt_ok: (ScOk(env, locals, _), pt, at, genv, tbl) =>
        BindArrowParamElems(pt, at, env, locals, genv, tbl);
}

#[k::function(total, internal)]
pub fn BindArrowParamLast(
    p: Term<ArrowParam>,
    args: Term<CTypeList>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindArrowParamLast;
    use CTypeListCtor::*;
    use StmtCheckResCtor::*;
    bapl_ok: (p, TyCons(a, TyNil()), env, locals, genv, tbl) =>
        BindOneArrowParam(p, a, env, locals, genv, tbl);
    #[k::equation(owise)]
    bapl_err: (_, _, _, _, _, _) => ScErr("arrow function parameter count mismatch");
}

#[k::function(total, internal)]
pub fn BindOneArrowParam(
    p: Term<ArrowParam>,
    arg_ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindOneArrowParam;
    use crate::syntax::exprs::ArrowParamSyntax::*;
    use DeclTableCtor::*;
    boap_untyped: (ApUntyped(id), arg_ty, env, locals, _, _) =>
        BindIdLocal(IdToStr(id), arg_ty, env, locals);
    boap_typed: (ApTyped(id, ty), arg_ty, env, locals, genv, Decls(td, _, _, _, _, _, std)) =>
        BindOneArrowParamTyped(
            IdToStr(id),
            ResolveValueType(ty, genv, td, std),
            arg_ty,
            env,
            locals,
        );
}

#[k::function(total, internal)]
pub fn BindOneArrowParamTyped(
    name: Term<String>,
    decl_ty: Term<TypeOrErr>,
    arg_ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes>;

k::equations! {
    for BindOneArrowParamTyped;
    use TypeOrErrCtor::*;
    use StmtCheckResCtor::*;
    boapt_err: (_, ErrTy(msg), _, _, _) => ScErr(msg);
    boapt_ok: (name, OkTy(dt), arg_ty, env, locals) =>
        BindOneArrowParamCheck(name, dt, arg_ty, env, locals);
}

#[k::function(total, internal)]
pub fn BindOneArrowParamCheck(
    name: Term<String>,
    dt: Term<CType>,
    arg_ty: Term<CType>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
) -> Term<StmtCheckRes> {
    if IsSubType(arg_ty, dt) {
        BindIdLocal(name, dt, env, locals)
    } else {
        StmtCheckResCtor::ScErr("arrow parameter type mismatch")
    }
}

#[k::function(total, internal)]
pub fn CheckArrowExpr(
    bound: Term<StmtCheckRes>,
    body: Term<CompactExpr>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for CheckArrowExpr;
    use StmtCheckResCtor::*;
    use TypeOrErrCtor::*;
    cae_err: (ScErr(msg), _, _, _, _) => ErrTy(msg);
    cae_ok: (ScOk(env, _, _), body, genv, in_ctor, tbl) =>
        ExprResToTypeOrErr(CheckExpr(body, env, genv, in_ctor, tbl));
}

#[k::function(total, internal)]
pub fn CheckArrowTypedExpr(
    bound: Term<StmtCheckRes>,
    ret: Term<TypeOrErr>,
    body: Term<CompactExpr>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for CheckArrowTypedExpr;
    use StmtCheckResCtor::*;
    use TypeOrErrCtor::*;
    cate_eb: (ScErr(msg), _, _, _, _, _) => ErrTy(msg);
    cate_er: (ScOk(_, _, _), ErrTy(msg), _, _, _, _) => ErrTy(msg);
    cate_ok: (ScOk(env, _, _), OkTy(rty), body, genv, in_ctor, tbl) =>
        CheckArrowExprMatchesRet(CheckExpr(body, env, genv, in_ctor, tbl), rty);
}

#[k::function(total, internal)]
pub fn CheckArrowExprMatchesRet(res: Term<ExprCheckRes>, rty: Term<CType>) -> Term<TypeOrErr>;

k::equations! {
    for CheckArrowExprMatchesRet;
    use ExprCheckResCtor::*;
    use TypeOrErrCtor::*;
    caemr_err: (EcErr(msg), _) => ErrTy(msg);
    caemr_ok: (EcOk(t, is_lit, lv), rty) => CheckArrowExprMatchesRetCheck(t, is_lit, lv, rty);
}

#[k::function(total, internal)]
pub fn CheckArrowExprMatchesRetCheck(
    t: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
    rty: Term<CType>,
) -> Term<TypeOrErr> {
    if ExprFitsType(t, is_lit, lv, rty) {
        TypeOrErrCtor::OkTy(rty)
    } else {
        TypeOrErrCtor::ErrTy("arrow body type does not match return annotation")
    }
}

#[k::function(total, internal)]
pub fn CheckArrowBlockUntyped(
    bound: Term<StmtCheckRes>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for CheckArrowBlockUntyped;
    use StmtCheckResCtor::*;
    use TypeOrErrCtor::*;
    cabu_err: (ScErr(msg), _, _, _, _) => ErrTy(msg);
    cabu_ok: (ScOk(env, locals, _), body, genv, in_ctor, tbl) =>
        InferArrowBlockRet(body, env, locals, genv, in_ctor, tbl);
}

/// Infer the return type of an unannotated arrow block `{ stmts; return e; }`.
#[k::function(total, internal)]
pub fn InferArrowBlockRet(
    body: Term<CompactBlock>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for InferArrowBlockRet;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use TypeOrErrCtor::*;
    iabr_empty: (EmptyBlock(), _, _, _, _, _) => OkTy(CTypeCtor::TTuple(CTypeListCtor::TyNil()));
    iabr_nonempty: (Block(seq), env, locals, genv, in_ctor, tbl) =>
        InferArrowSeqRet(seq, env, locals, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn InferArrowSeqRet(
    seq: Term<StmtSeq>,
    env: Term<TyEnv>,
    locals: Term<CNameList>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for InferArrowSeqRet;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use TypeOrErrCtor::*;
    iasr_ret_single: (ReturnVal(e), env, _, genv, in_ctor, tbl) =>
        ExprResToTypeOrErr(CheckExpr(e, env, genv, in_ctor, tbl));
    iasr_ret_unit: (ReturnUnit(), _, _, _, _, _) =>
        OkTy(CTypeCtor::TTuple(CTypeListCtor::TyNil()));
    iasr_cons: (Cons(h, t), env, locals, genv, in_ctor, tbl) =>
        InferArrowSeqThen(
            CheckStmt(h, env, locals, CTypeCtor::TTuple(CTypeListCtor::TyNil()), genv, in_ctor, tbl),
            t,
            genv,
            in_ctor,
            tbl,
        );
    #[k::equation(owise)]
    iasr_other: (s, env, locals, genv, in_ctor, tbl) =>
        FinishUntypedArrowStmt(
            CheckStmt(s, env, locals, CTypeCtor::TTuple(CTypeListCtor::TyNil()), genv, in_ctor, tbl),
        );
}

#[k::function(total, internal)]
pub fn InferArrowSeqThen(
    first: Term<StmtCheckRes>,
    rest: Term<StmtSeq>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for InferArrowSeqThen;
    use StmtCheckResCtor::*;
    use TypeOrErrCtor::*;
    iast_err: (ScErr(msg), _, _, _, _) => ErrTy(msg);
    iast_ok: (ScOk(env, locals, _), rest, genv, in_ctor, tbl) =>
        InferArrowSeqRet(rest, env, locals, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn FinishUntypedArrowStmt(res: Term<StmtCheckRes>) -> Term<TypeOrErr>;

k::equations! {
    for FinishUntypedArrowStmt;
    use StmtCheckResCtor::*;
    use TypeOrErrCtor::*;
    fuas_err: ScErr(msg) => ErrTy(msg);
    fuas_ok: ScOk(_, _, _) => OkTy(CTypeCtor::TTuple(CTypeListCtor::TyNil()));
}

#[k::function(total, internal)]
pub fn CheckArrowTypedBlock(
    bound: Term<StmtCheckRes>,
    ret: Term<TypeOrErr>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeOrErr>;

k::equations! {
    for CheckArrowTypedBlock;
    use StmtCheckResCtor::*;
    use TypeOrErrCtor::*;
    catb_eb: (ScErr(msg), _, _, _, _, _) => ErrTy(msg);
    catb_er: (ScOk(_, _, _), ErrTy(msg), _, _, _, _) => ErrTy(msg);
    catb_ok: (ScOk(env, locals, _), OkTy(rty), body, genv, in_ctor, tbl) =>
        WrapErrOrOkAsType(
            FinishCircuitBodyCheck(CheckBlock(body, env, locals, rty, genv, in_ctor, tbl), rty),
            rty,
        );
}

#[k::function(total, internal)]
pub fn WrapErrOrOkAsType(res: Term<ErrOrOk>, ty: Term<CType>) -> Term<TypeOrErr>;

k::equations! {
    for WrapErrOrOkAsType;
    use ErrOrOkCtor::*;
    use TypeOrErrCtor::*;
    weoat_err: (ErrMsg(msg), _) => ErrTy(msg);
    weoat_ok: (OkUnit(), t) => OkTy(t);
}

// ============================================================================
// Standard operators, calls, methods, indexing
// ============================================================================

#[k::function(total, internal)]
pub fn CheckAssert(cond: Term<ExprCheckRes>, msg: Term<CompactExpr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckAssert;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    ca_err: (EcErr(m), _) => EcErr(m);
    ca_ok: (EcOk(TBool(), _, _), StrLit(_)) => EcOk(TTuple(TyNil()), false, 0);
    #[k::equation(owise)]
    ca_bad: (_, _) => EcErr("assert requires (Boolean, string literal)");
}

#[k::function(total, internal)]
pub fn CheckDefaultType(res: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckDefaultType;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    cdt_err: ErrTy(msg) => EcErr(msg);
    cdt_ok: OkTy(t) => EcOk(t, false, 0);
}

#[k::function(total, internal)]
pub fn CheckNot(res: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckNot;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cnot_err: EcErr(msg) => EcErr(msg);
    cnot_ok: EcOk(TBool(), _, _) => EcOk(TBool(), false, 0);
    #[k::equation(owise)]
    cnot_bad: _ => EcErr("logical ! requires Boolean operand");
}

#[k::function(total, internal)]
pub fn CheckNeg(res: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckNeg;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cneg_err: EcErr(msg) => EcErr(msg);
    cneg_f: EcOk(TField(), _, _) => EcOk(TField(), false, 0);
    cneg_lit: EcOk(TUint(_), true, _) => EcOk(TField(), false, 0);
    #[k::equation(owise)]
    cneg_bad: _ => EcErr("unary - requires Field operand");
}

#[k::function(total, internal)]
pub fn CheckCast(expr: Term<ExprCheckRes>, dst: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckCast;
    use ExprCheckResCtor::*;
    use TypeOrErrCtor::*;
    cc_ee: (EcErr(msg), _) => EcErr(msg);
    cc_et: (EcOk(_, _, _), ErrTy(msg)) => EcErr(msg);
    cc_ok: (EcOk(src, _, _), OkTy(dt)) => CheckCastAllowed(src, dt);
}

#[k::function(total, internal)]
pub fn CheckCastAllowed(src: Term<CType>, dst: Term<CType>) -> Term<ExprCheckRes> {
    if CanCast(src, dst) {
        ExprCheckResCtor::EcOk(dst, false, 0)
    } else {
        ExprCheckResCtor::EcErr("invalid cast between incompatible types")
    }
}

#[k::function(total, internal)]
pub fn CheckArith(
    a: Term<ExprCheckRes>,
    b: Term<ExprCheckRes>,
    op: Term<Int>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckArith;
    use ExprCheckResCtor::*;
    carith_ea: (EcErr(msg), _, _) => EcErr(msg);
    carith_eb: (EcOk(_, _, _), EcErr(msg), _) => EcErr(msg);
    carith_ok: (EcOk(ta, _, _), EcOk(tb, _, _), op) => CheckArithTypes(PeelNewType(ta), PeelNewType(tb), op);
}

#[k::function(total, internal)]
pub fn CheckArithTypes(a: Term<CType>, b: Term<CType>, op: Term<Int>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckArithTypes;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;

    cat_ff: (TField(), TField(), _) => EcOk(TField(), false, 0);
    cat_fu: (TField(), TUint(_), _) => EcOk(TField(), false, 0);
    cat_uf: (TUint(_), TField(), _) => EcOk(TField(), false, 0);
    cat_uu_add: (TUint(m1), TUint(m2), 0) => CheckUintBound(m1 + m2);
    cat_uu_sub: (TUint(m1), TUint(_), 1) => EcOk(TUint(m1), false, 0);
    cat_uu_mul: (TUint(m1), TUint(m2), 2) => CheckUintBound(m1 * m2);
    #[k::equation(owise)]
    cat_err: (_, _, _) => EcErr("arithmetic requires Field or Uint operands");
}

#[k::function(total, internal)]
pub fn CheckUintBound(max_v: Term<Int>) -> Term<ExprCheckRes> {
    if max_v > MaxUintVal() {
        ExprCheckResCtor::EcErr("Uint arithmetic bound exceeds 248-bit maximum")
    } else {
        ExprCheckResCtor::EcOk(CTypeCtor::TUint(max_v), false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckRel(a: Term<ExprCheckRes>, b: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckRel;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    crel_ea: (EcErr(msg), _) => EcErr(msg);
    crel_eb: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    crel_ok: (EcOk(ta, _, _), EcOk(tb, _, _)) => CheckRelTypes(PeelNewType(ta), PeelNewType(tb));
}

#[k::function(total, internal)]
pub fn CheckRelTypes(a: Term<CType>, b: Term<CType>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckRelTypes;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;
    crt_uu: (TUint(_), TUint(_)) => EcOk(TBool(), false, 0);
    #[k::equation(owise)]
    crt_err: (_, _) => EcErr("relational comparison requires Uint operands");
}

#[k::function(total, internal)]
pub fn CheckEq(a: Term<ExprCheckRes>, b: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckEq;
    use ExprCheckResCtor::*;
    ceq_ea: (EcErr(msg), _) => EcErr(msg);
    ceq_eb: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    ceq_ok: (EcOk(ta, la, va), EcOk(tb, lb, vb)) => CheckEqCompat(ta, la, va, tb, lb, vb);
}

#[k::function(total, internal)]
pub fn CheckEqCompat(
    ta: Term<CType>,
    la: Term<Bool>,
    va: Term<Int>,
    tb: Term<CType>,
    lb: Term<Bool>,
    vb: Term<Int>,
) -> Term<ExprCheckRes> {
    if ExprFitsType(ta, la, va, tb) || ExprFitsType(tb, lb, vb, ta) {
        ExprCheckResCtor::EcOk(CTypeCtor::TBool(), false, 0)
    } else {
        CheckEqJoin(JoinTypes(ta, tb))
    }
}

#[k::function(total, internal)]
pub fn CheckEqJoin(res: Term<TypeOrErr>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckEqJoin;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cej_err: ErrTy(_) => EcErr("equality operands have incompatible types");
    cej_ok: OkTy(_) => EcOk(TBool(), false, 0);
}

#[k::function(total, internal)]
pub fn CheckLogic(a: Term<ExprCheckRes>, b: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckLogic;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    cl_ea: (EcErr(msg), _) => EcErr(msg);
    cl_eb: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    cl_ok: (EcOk(TBool(), _, _), EcOk(TBool(), _, _)) => EcOk(TBool(), false, 0);
    #[k::equation(owise)]
    cl_bad: (_, _) => EcErr("logical &&/|| requires Boolean operands");
}

#[k::function(total, internal)]
pub fn CheckTernary(
    c: Term<ExprCheckRes>,
    t: Term<ExprCheckRes>,
    f: Term<ExprCheckRes>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckTernary;
    use ExprCheckResCtor::*;
    use CTypeCtor::*;
    ct_ec: (EcErr(msg), _, _) => EcErr(msg);
    ct_et: (EcOk(_, _, _), EcErr(msg), _) => EcErr(msg);
    ct_ef: (EcOk(_, _, _), EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    ct_ok: (EcOk(TBool(), _, _), EcOk(tt, lt, vt), EcOk(ft, lf, vf)) =>
        CheckTernaryBranches(tt, lt, vt, ft, lf, vf);
    #[k::equation(owise)]
    ct_bad_cond: (_, _, _) => EcErr("ternary condition must be Boolean");
}

#[k::function(total, internal)]
pub fn CheckTernaryBranches(
    tt: Term<CType>,
    lt: Term<Bool>,
    vt: Term<Int>,
    ft: Term<CType>,
    lf: Term<Bool>,
    vf: Term<Int>,
) -> Term<ExprCheckRes> {
    if ExprFitsType(tt, lt, vt, ft) {
        ExprCheckResCtor::EcOk(ft, false, 0)
    } else if ExprFitsType(ft, lf, vf, tt) {
        ExprCheckResCtor::EcOk(tt, false, 0)
    } else {
        WrapTypeOrErrAsExpr(JoinTypes(tt, ft))
    }
}

#[k::function(total, internal)]
pub fn CheckIndex(base: Term<ExprCheckRes>, idx: Term<ExprCheckRes>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckIndex;
    use ExprCheckResCtor::*;
    ci_eb: (EcErr(msg), _) => EcErr(msg);
    ci_ei: (EcOk(_, _, _), EcErr(msg)) => EcErr(msg);
    ci_ok: (EcOk(bt, _, _), EcOk(it, is_lit, lv)) =>
        CheckIndexOn(PeelNewType(bt), PeelNewType(it), is_lit, lv);
}

#[k::function(total, internal)]
pub fn CheckIndexOn(
    bt: Term<CType>,
    it: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckIndexOn;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;
    cidx_vec: (TVector(len, elem), it, is_lit, lv) => CheckVecIndex(len, elem, it, is_lit, lv);
    cidx_tup: (TTuple(ts), _, is_lit, lv) => CheckTupIndex(ts, is_lit, lv);
    cidx_bytes: (TBytes(len), it, is_lit, lv) => CheckVecIndex(len, TUint(255), it, is_lit, lv);
    #[k::equation(owise)]
    cidx_err: (_, _, _, _) => EcErr("indexing requires Vector, Tuple, or Bytes");
}

#[k::function(total, internal)]
pub fn CheckVecIndex(
    len: Term<Int>,
    elem: Term<CType>,
    it: Term<CType>,
    is_lit: Term<Bool>,
    lv: Term<Int>,
) -> Term<ExprCheckRes> {
    if is_lit {
        if lv < 0 || lv >= len {
            ExprCheckResCtor::EcErr("vector/bytes index out of bounds")
        } else {
            ExprCheckResCtor::EcOk(elem, false, 0)
        }
    } else {
        CheckVecDynamicIndex(len, elem, it)
    }
}

#[k::function(total, internal)]
pub fn CheckVecDynamicIndex(
    len: Term<Int>,
    elem: Term<CType>,
    it: Term<CType>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckVecDynamicIndex;
    use CTypeCtor::*;
    use ExprCheckResCtor::*;
    cvdi_uint: (len, elem, TUint(max_v)) => CheckVecDynamicBound(len, elem, max_v);
    #[k::equation(owise)]
    cvdi_err: (_, _, _) => EcErr("index must be a compile-time integer constant or bounded Uint");
}

#[k::function(total, internal)]
pub fn CheckVecDynamicBound(
    len: Term<Int>,
    elem: Term<CType>,
    max_v: Term<Int>,
) -> Term<ExprCheckRes> {
    if max_v >= 0 && max_v < len {
        ExprCheckResCtor::EcOk(elem, false, 0)
    } else {
        ExprCheckResCtor::EcErr("vector/bytes index out of bounds")
    }
}

#[k::function(total, internal)]
pub fn CheckTupIndex(ts: Term<CTypeList>, is_lit: Term<Bool>, lv: Term<Int>) -> Term<ExprCheckRes> {
    if !is_lit {
        ExprCheckResCtor::EcErr("tuple index must be a compile-time integer constant")
    } else {
        WrapTypeOrErrAsExpr(TypeListGet(ts, lv))
    }
}

#[k::function(total, internal)]
pub fn CheckArgGroup(
    args: Term<ArgGroup>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeListOrErr>;

k::equations! {
    for CheckArgGroup;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use TypeListOrErrCtor::*;
    use CTypeListCtor::*;
    cag_empty: (EmptyArgs(), _, _, _, _) => OkTyList(TyNil());
    cag_one: (OneArg(e), env, genv, in_ctor, tbl) =>
        ConsExprTypeRes(CheckExpr(e, env, genv, in_ctor, tbl), OkTyList(TyNil()));
    cag_many: (ManyArgs(es), env, genv, in_ctor, tbl) =>
        CheckExprList(es, env, genv, in_ctor, tbl);
}

#[k::function(total, internal)]
pub fn CheckExprList(
    es: Term<ExprPairList>,
    env: Term<TyEnv>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<TypeListOrErr>;

k::equations! {
    for CheckExprList;
    use crate::syntax::exprs::ExprPairListSyntax::*;
    use TypeListOrErrCtor::*;
    use CTypeListCtor::*;
    cel_cons: (EpCons(h, t), env, genv, in_ctor, tbl) =>
        ConsExprTypeRes(
            CheckExpr(h, env, genv, in_ctor, tbl),
            CheckExprList(t, env, genv, in_ctor, tbl),
        );
    cel_pair: (EpPair(h, last), env, genv, in_ctor, tbl) =>
        ConsExprTypeRes(
            CheckExpr(h, env, genv, in_ctor, tbl),
            ConsExprTypeRes(CheckExpr(last, env, genv, in_ctor, tbl), OkTyList(TyNil())),
        );
}

#[k::function(total, internal)]
pub fn ConsExprTypeRes(h: Term<ExprCheckRes>, t: Term<TypeListOrErr>) -> Term<TypeListOrErr>;

k::equations! {
    for ConsExprTypeRes;
    use ExprCheckResCtor::*;
    use TypeListOrErrCtor::*;
    use CTypeListCtor::*;
    cetr_eh: (EcErr(msg), _) => ErrTyList(msg);
    cetr_et: (EcOk(_, _, _), ErrTyList(msg)) => ErrTyList(msg);
    cetr_ok: (EcOk(ht, _, _), OkTyList(tt)) => OkTyList(TyCons(ht, tt));
}

#[k::function(total, internal)]
pub fn CheckMethodCall(
    target: Term<LedgerTargetRes>,
    method: Term<String>,
    args: Term<TypeListOrErr>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckMethodCall;
    use LedgerTargetResCtor::*;
    use TypeListOrErrCtor::*;
    use DeclTableCtor::*;
    use ExprCheckResCtor::*;

    cmc_err_t: (LtErr(msg), _, _, _, _) => EcErr(msg);
    cmc_not: (LtNot(), _, _, _, _) => EcErr("method call target must be a ledger field or kernel");
    cmc_err_a: (LtOk(_, _), _, ErrTyList(msg), _, _) => EcErr(msg);
    cmc_ok: (LtOk(adt, sealed), m, OkTyList(arg_tys), in_ctor, Decls(_, _, _, _, _, _, std)) =>
        FinishLedgerMethodCheck(CheckLedgerMethodSig(adt, m, arg_tys, std), sealed, in_ctor);
}

#[k::function(total, internal)]
pub fn FinishLedgerMethodCheck(
    res: Term<LedgerOpRes>,
    sealed: Term<Bool>,
    in_ctor: Term<Bool>,
) -> Term<ExprCheckRes>;

k::equations! {
    for FinishLedgerMethodCheck;
    use LedgerOpResCtor::*;
    use ExprCheckResCtor::*;
    flmc_err: (LopErr(msg), _, _) => EcErr(msg);
    flmc_ok: (LopOk(ret, mutates, is_adt), sealed, in_ctor) =>
        FinishLedgerMethodValid(ret, mutates, is_adt, sealed, in_ctor);
}

#[k::function(total, internal)]
pub fn FinishLedgerMethodValid(
    ret: Term<CType>,
    mutates: Term<Bool>,
    is_adt: Term<Bool>,
    sealed: Term<Bool>,
    in_ctor: Term<Bool>,
) -> Term<ExprCheckRes> {
    if mutates && sealed && !in_ctor {
        ExprCheckResCtor::EcErr("cannot mutate sealed ledger field outside constructor")
    } else if is_adt {
        ExprCheckResCtor::EcErr("ledger ADT value cannot be used directly (chain a method call)")
    } else {
        ExprCheckResCtor::EcOk(ret, false, 0)
    }
}

#[k::function(total, internal)]
pub fn CheckCall(
    name: Term<String>,
    args: Term<TypeListOrErr>,
    _genv: Term<GenericEnv>,
    _in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckCall;
    use TypeListOrErrCtor::*;
    use DeclTableCtor::*;
    use ExprCheckResCtor::*;
    ccall_err: (_, ErrTyList(msg), _, _, _) => EcErr(msg);
    ccall_ok: (name, OkTyList(arg_tys), _, _, Decls(td, m, l, c, wits, cirs, std)) =>
        CheckCallFound(
            LookupCircuit(name, cirs),
            LookupWitness(name, wits),
            arg_tys,
            td,
            std,
        );
}

#[k::function(total, internal)]
pub fn CheckCallFound(
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    arg_tys: Term<CTypeList>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckCallFound;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use ExprCheckResCtor::*;

    ccf_cir: (SomeCir(_, _, gps, ps, ret, _, cg), _, arg_tys, td, std) =>
        CheckNonGenericCallable(gps, ps, ret, cg, arg_tys, td, std);
    ccf_wit: (NoCir(), SomeWit(gps, ps, ret, cg), arg_tys, td, std) =>
        CheckNonGenericCallable(gps, ps, ret, cg, arg_tys, td, std);
    #[k::equation(owise)]
    ccf_none: (_, _, _, _, _) => EcErr("unknown circuit or witness");
}

#[k::function(total, internal)]
pub fn CheckNonGenericCallable(
    gps: Term<GParamList>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    cg: Term<GenericEnv>,
    arg_tys: Term<CTypeList>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes> {
    if !GParamIsEmpty(gps) {
        ExprCheckResCtor::EcErr("generic circuit or witness requires type/size arguments")
    } else {
        CheckCallableResolved(
            ResolveParams(ps, cg, td, std),
            ResolveValueType(ret, cg, td, std),
            arg_tys,
        )
    }
}

#[k::function(total, internal)]
pub fn CheckCallableResolved(
    ps: Term<ParamSigListOrErr>,
    ret: Term<TypeOrErr>,
    arg_tys: Term<CTypeList>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckCallableResolved;
    use ParamSigListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use ExprCheckResCtor::*;
    ccr_ep: (ErrPs(msg), _, _) => EcErr(msg);
    ccr_er: (OkPs(_), ErrTy(msg), _) => EcErr(msg);
    ccr_ok: (OkPs(params), OkTy(rty), arg_tys) => CheckArgsMatchParams(arg_tys, params, rty);
}

#[k::function(total, internal)]
pub fn CheckArgsMatchParams(
    args: Term<CTypeList>,
    params: Term<ParamSigList>,
    ret: Term<CType>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckArgsMatchParams;
    use CTypeListCtor::*;
    use ParamSigListCtor::*;
    use ExprCheckResCtor::*;
    camp_nil: (TyNil(), PsNil(), ret) => EcOk(ret, false, 0);
    camp_cons: (TyCons(a, at), PsCons(_, p, pt), ret) =>
        CheckOneArgMatchesParam(a, p, at, pt, ret);
    #[k::equation(owise)]
    camp_arity: (_, _, _) => EcErr("call argument count mismatch");
}

#[k::function(total, internal)]
pub fn CheckOneArgMatchesParam(
    a: Term<CType>,
    p: Term<CType>,
    at: Term<CTypeList>,
    pt: Term<ParamSigList>,
    ret: Term<CType>,
) -> Term<ExprCheckRes> {
    if IsSubType(a, p) {
        CheckArgsMatchParams(at, pt, ret)
    } else {
        ExprCheckResCtor::EcErr("call argument type mismatch")
    }
}

#[k::function(total, internal)]
pub fn CheckGenericCall(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    args: Term<TypeListOrErr>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckGenericCall;
    use TypeListOrErrCtor::*;
    use DeclTableCtor::*;
    use ExprCheckResCtor::*;
    cgc_err: (_, _, ErrTyList(msg), _, _, _) => EcErr(msg);
    cgc_ok: (name, ga, OkTyList(arg_tys), genv, in_ctor, Decls(td, m, l, c, wits, cirs, std)) =>
        CheckGenericCallDispatch(
            name,
            ga,
            arg_tys,
            genv,
            in_ctor,
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn CheckGenericCallDispatch(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    arg_tys: Term<CTypeList>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckGenericCallDispatch;
    use DeclTableCtor::*;
    cgcd_go: (name, ga, arg_tys, genv, in_ctor, Decls(td, m, l, c, wits, cirs, std)) =>
        CheckGenericCallOrStdlib(
            name,
            ga,
            arg_tys,
            genv,
            in_ctor,
            std,
            LookupCircuit(name, cirs),
            LookupWitness(name, wits),
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn CheckGenericCallOrStdlib(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    arg_tys: Term<CTypeList>,
    genv: Term<GenericEnv>,
    in_ctor: Term<Bool>,
    std: Term<Bool>,
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckGenericCallOrStdlib;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use DeclTableCtor::*;

    cgcos_cir: (_, ga, arg_tys, genv, _, std, SomeCir(_, _, gps, ps, ret, body, cg), _, Decls(td, m, l, c, w, cr, s)) =>
        CheckGenericCircuitCall(
            BindGenericArgs(gps, ga, genv, cg, td, std, 32),
            ps,
            ret,
            body,
            arg_tys,
            Decls(td, m, l, c, w, cr, s),
        );
    cgcos_wit: (_, ga, arg_tys, genv, _, std, NoCir(), SomeWit(gps, ps, ret, cg), Decls(td, _, _, _, _, _, _)) =>
        CheckGenericWitnessCall(
            BindGenericArgs(gps, ga, genv, cg, td, std, 32),
            ps,
            ret,
            arg_tys,
            td,
            std,
        );
    #[k::equation(owise)]
    cgcos_std: (name, ga, arg_tys, genv, _, std, _, _, Decls(td, _, _, _, _, _, _)) =>
        CheckStdlibGenericCall(name, ga, arg_tys, genv, td, std);
}

#[k::function(total, internal)]
pub fn CheckGenericCircuitCall(
    bound: Term<GenericEnvOrErr>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    body: Term<CompactBlock>,
    arg_tys: Term<CTypeList>,
    tbl: Term<DeclTable>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckGenericCircuitCall;
    use GenericEnvOrErrCtor::*;
    use DeclTableCtor::*;
    use ExprCheckResCtor::*;
    cgcc_err: (ErrGEnv(msg), _, _, _, _, _) => EcErr(msg);
    cgcc_ok: (OkGEnv(inst_env), ps, ret, body, arg_tys, Decls(td, m, l, c, w, cr, std)) =>
        CheckGenericCircuitCallAndBody(
            CheckCallableResolved(
                ResolveParams(ps, inst_env, td, std),
                ResolveValueType(ret, inst_env, td, std),
                arg_tys,
            ),
            TypeCheckCircuitResolved(ps, ret, body, inst_env, Decls(td, m, l, c, w, cr, std)),
        );
}

#[k::function(total, internal)]
pub fn CheckGenericCircuitCallAndBody(
    call_res: Term<ExprCheckRes>,
    body_res: Term<ErrOrOk>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckGenericCircuitCallAndBody;
    use ExprCheckResCtor::*;
    use ErrOrOkCtor::*;
    cgccab_ec: (EcErr(msg), _) => EcErr(msg);
    cgccab_eb: (EcOk(_, _, _), ErrMsg(msg)) => EcErr(msg);
    cgccab_ok: (EcOk(t, l, v), OkUnit()) => EcOk(t, l, v);
}

#[k::function(total, internal)]
pub fn CheckGenericWitnessCall(
    bound: Term<GenericEnvOrErr>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    arg_tys: Term<CTypeList>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckGenericWitnessCall;
    use GenericEnvOrErrCtor::*;
    use ExprCheckResCtor::*;
    cgwc_err: (ErrGEnv(msg), _, _, _, _, _) => EcErr(msg);
    cgwc_ok: (OkGEnv(inst_env), ps, ret, arg_tys, td, std) =>
        CheckCallableResolved(
            ResolveParams(ps, inst_env, td, std),
            ResolveValueType(ret, inst_env, td, std),
            arg_tys,
        );
}

#[k::function(total, internal)]
pub fn CheckStdlibGenericCall(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    arg_tys: Term<CTypeList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes> {
    if !std {
        ExprCheckResCtor::EcErr("unknown generic circuit or witness")
    } else if name.eq::<String>("some") {
        CheckStdlibSome(gargs, arg_tys, genv, td, std)
    } else if name.eq::<String>("none") {
        CheckStdlibNone(gargs, arg_tys, genv, td, std)
    } else if name.eq::<String>("left") {
        CheckStdlibEither(true, gargs, arg_tys, genv, td, std)
    } else if name.eq::<String>("right") {
        CheckStdlibEither(false, gargs, arg_tys, genv, td, std)
    } else {
        ExprCheckResCtor::EcErr("unknown generic circuit or witness")
    }
}

#[k::function(total, internal)]
pub fn CheckStdlibSome(
    gargs: Term<GenericArgList>,
    arg_tys: Term<CTypeList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStdlibSome;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use ExprCheckResCtor::*;
    css_many: (GArgs(Cons(_, _)), _, _, _, _) => EcErr("some expects 1 type argument");
    #[k::equation(owise)]
    css_one: (GArgs(a), arg_tys, genv, td, std) =>
        CheckStdlibSomeArg(ResolveGenericArgAsValueType(a, genv, td, std, 32), arg_tys);
}

#[k::function(total, internal)]
pub fn CheckStdlibSomeArg(ty: Term<TypeOrErr>, arg_tys: Term<CTypeList>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStdlibSomeArg;
    use TypeOrErrCtor::*;
    use CTypeListCtor::*;
    use ExprCheckResCtor::*;
    cstd_some_err: (ErrTy(msg), _) => EcErr(msg);
    cstd_some_ok: (OkTy(t), TyCons(a, TyNil())) => CheckStdlibSomeMatch(a, t);
    #[k::equation(owise)]
    cstd_some_arity: (_, _) => EcErr("some<T> expects 1 argument");
}

#[k::function(total, internal)]
pub fn CheckStdlibSomeMatch(a: Term<CType>, t: Term<CType>) -> Term<ExprCheckRes> {
    if IsSubType(a, t) {
        ExprCheckResCtor::EcOk(StdlibMaybeType(t), false, 0)
    } else {
        ExprCheckResCtor::EcErr("some<T> argument type mismatch")
    }
}

#[k::function(total, internal)]
pub fn CheckStdlibNone(
    gargs: Term<GenericArgList>,
    arg_tys: Term<CTypeList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStdlibNone;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use ExprCheckResCtor::*;
    csn_many: (GArgs(Cons(_, _)), _, _, _, _) => EcErr("none expects 1 type argument");
    #[k::equation(owise)]
    csn_one: (GArgs(a), arg_tys, genv, td, std) =>
        CheckStdlibNoneArg(ResolveGenericArgAsValueType(a, genv, td, std, 32), arg_tys);
}

#[k::function(total, internal)]
pub fn CheckStdlibNoneArg(ty: Term<TypeOrErr>, arg_tys: Term<CTypeList>) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStdlibNoneArg;
    use TypeOrErrCtor::*;
    use CTypeListCtor::*;
    use ExprCheckResCtor::*;
    cstd_none_err: (ErrTy(msg), _) => EcErr(msg);
    cstd_none_ok: (OkTy(t), TyNil()) => EcOk(StdlibMaybeType(t), false, 0);
    #[k::equation(owise)]
    cstd_none_arity: (_, _) => EcErr("none<T> expects 0 arguments");
}

#[k::function(total, internal)]
pub fn CheckStdlibEither(
    is_left: Term<Bool>,
    gargs: Term<GenericArgList>,
    arg_tys: Term<CTypeList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStdlibEither;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use ExprCheckResCtor::*;
    csei_cons: (il, GArgs(Cons(a, rest)), arg_tys, genv, td, std) =>
        CheckStdlibEitherTail(il, a, rest, arg_tys, genv, td, std);
    #[k::equation(owise)]
    csei_one: (_, _, _, _, _, _) => EcErr("left/right expects 2 type arguments");
}

#[k::function(total, internal)]
pub fn CheckStdlibEitherTail(
    is_left: Term<Bool>,
    a: Term<crate::syntax::types::GenericArg>,
    rest: Term<crate::syntax::types::GenericArgElems>,
    arg_tys: Term<CTypeList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStdlibEitherTail;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use ExprCheckResCtor::*;
    cseit_many: (_, _, Cons(_, _), _, _, _, _) => EcErr("left/right expects 2 type arguments");
    #[k::equation(owise)]
    cseit_ok: (il, a, b, arg_tys, genv, td, std) =>
        CheckStdlibEitherArgs(
            il,
            ResolveGenericArgAsValueType(a, genv, td, std, 32),
            ResolveGenericArgAsValueType(b, genv, td, std, 32),
            arg_tys,
        );
}

#[k::function(total, internal)]
pub fn CheckStdlibEitherArgs(
    is_left: Term<Bool>,
    ta: Term<TypeOrErr>,
    tb: Term<TypeOrErr>,
    arg_tys: Term<CTypeList>,
) -> Term<ExprCheckRes>;

k::equations! {
    for CheckStdlibEitherArgs;
    use TypeOrErrCtor::*;
    use CTypeListCtor::*;
    use ExprCheckResCtor::*;
    cseia_ea: (_, ErrTy(msg), _, _) => EcErr(msg);
    cseia_eb: (_, OkTy(_), ErrTy(msg), _) => EcErr(msg);
    cseia_ok: (il, OkTy(a), OkTy(b), TyCons(v, TyNil())) => CheckStdlibEitherMatch(il, a, b, v);
    #[k::equation(owise)]
    cseia_arity: (_, _, _, _) => EcErr("left/right expects 1 argument");
}

#[k::function(total, internal)]
pub fn CheckStdlibEitherMatch(
    is_left: Term<Bool>,
    a: Term<CType>,
    b: Term<CType>,
    v: Term<CType>,
) -> Term<ExprCheckRes> {
    if is_left {
        if IsSubType(v, a) {
            ExprCheckResCtor::EcOk(StdlibEitherType(a, b), false, 0)
        } else {
            ExprCheckResCtor::EcErr("left<A, B> argument type mismatch")
        }
    } else if IsSubType(v, b) {
        ExprCheckResCtor::EcOk(StdlibEitherType(a, b), false, 0)
    } else {
        ExprCheckResCtor::EcErr("right<A, B> argument type mismatch")
    }
}

// ============================================================================
// Phase 3: Recursion rejection
// ============================================================================

#[k::function(total, internal)]
pub fn CheckNoRecursion(tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckNoRecursion;
    use DeclTableCtor::*;
    cnr_go: Decls(_, _, _, _, _, cirs, _) => CheckNoRecCircuits(cirs, cirs);
}

#[k::function(total, internal)]
pub fn CheckNoRecCircuits(cur: Term<CircuitEnv>, all: Term<CircuitEnv>) -> Term<ErrOrOk>;

k::equations! {
    for CheckNoRecCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    cnrc_nil: (CirNil(), _) => OkUnit();
    cnrc_cons: (CirCons(name, _, _, _, _, _, body, _, rest), all) =>
        ThenCheckErr(
            CheckRecBlock(body, CNameListCtor::NmCons(name, CNameListCtor::NmNil()), all),
            CheckNoRecCircuits(rest, all),
        );
}

#[k::function(total, internal)]
pub fn CheckRecBlock(
    blk: Term<CompactBlock>,
    stack: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecBlock;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use ErrOrOkCtor::*;
    crb_empty: (EmptyBlock(), _, _) => OkUnit();
    crb_go: (Block(seq), stack, all) => CheckRecStmtSeq(seq, stack, all);
}

#[k::function(total, internal)]
pub fn CheckRecStmtSeq(
    seq: Term<StmtSeq>,
    stack: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecStmtSeq;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    crss_cons: (Cons(h, t), stack, all) =>
        ThenCheckErr(CheckRecStmt(h, stack, all), CheckRecStmtSeq(t, stack, all));
    #[k::equation(owise)]
    crss_single: (s, stack, all) => CheckRecStmt(s, stack, all);
}

#[k::function(total, internal)]
pub fn CheckRecStmt(
    s: Term<CompactStmt>,
    stack: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecStmt;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use ErrOrOkCtor::*;

    crs_ci: (ConstInfer(_, e), st, all) => CheckRecExpr(e, st, all);
    crs_ct: (ConstTyped(_, _, e), st, all) => CheckRecExpr(e, st, all);
    crs_ru: (ReturnUnit(), _, _) => OkUnit();
    crs_rv: (ReturnVal(e), st, all) => CheckRecExpr(e, st, all);
    crs_as: (AssignStmt(t, e), st, all) =>
        ThenCheckErr(CheckRecExpr(t, st, all), CheckRecExpr(e, st, all));
    crs_aa: (AddAssignStmt(t, e), st, all) =>
        ThenCheckErr(CheckRecExpr(t, st, all), CheckRecExpr(e, st, all));
    crs_sa: (SubAssignStmt(t, e), st, all) =>
        ThenCheckErr(CheckRecExpr(t, st, all), CheckRecExpr(e, st, all));
    crs_fr: (ForRangeStmt(_, _, _, b), st, all) => CheckRecStmt(b, st, all);
    crs_fe: (ForEachStmt(_, iter, b), st, all) =>
        ThenCheckErr(CheckRecExpr(iter, st, all), CheckRecStmt(b, st, all));
    crs_ex: (ExprStmt(e), st, all) => CheckRecExpr(e, st, all);
    crs_bk: (BlockStmt(b), st, all) => CheckRecBlock(b, st, all);
    crs_if: (IfOnly(c, t), st, all) =>
        ThenCheckErr(CheckRecExpr(c, st, all), CheckRecStmt(t, st, all));
    crs_ife: (IfElse(c, t, e), st, all) =>
        ThenCheckErr(
            CheckRecExpr(c, st, all),
            ThenCheckErr(CheckRecStmt(t, st, all), CheckRecStmt(e, st, all)),
        );
}

#[k::function(total, internal)]
pub fn CheckRecExpr(
    e: Term<CompactExpr>,
    stack: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use ErrOrOkCtor::*;

    cre_call: (Call(id, args), st, all) =>
        ThenCheckErr(CheckRecArgGroup(args, st, all), CheckRecCallee(IdToStr(id), st, all));
    cre_gcall: (GenericCall(id, _, args), st, all) =>
        ThenCheckErr(CheckRecArgGroup(args, st, all), CheckRecCallee(IdToStr(id), st, all));
    cre_meth: (MethodCall(b, _, args), st, all) =>
        ThenCheckErr(CheckRecExpr(b, st, all), CheckRecArgGroup(args, st, all));
    cre_field: (FieldAccess(b, _), st, all) => CheckRecExpr(b, st, all);
    cre_not: (Not(x), st, all) => CheckRecExpr(x, st, all);
    cre_neg: (Neg(x), st, all) => CheckRecExpr(x, st, all);
    cre_cast: (Cast(x, _), st, all) => CheckRecExpr(x, st, all);
    cre_disc: (DiscloseExpr(x), st, all) => CheckRecExpr(x, st, all);
    cre_assert: (AssertExpr(c, _), st, all) => CheckRecExpr(c, st, all);
    cre_slice: (SliceExpr(_, b, s), st, all) =>
        ThenCheckErr(CheckRecExpr(b, st, all), CheckRecExpr(s, st, all));
    cre_map_one: (MapOne(fun, vec), st, all) =>
        ThenCheckErr(CheckRecFun(fun, st, all), CheckRecExpr(vec, st, all));
    cre_map_many: (MapMany(fun, vecs), st, all) =>
        ThenCheckErr(CheckRecFun(fun, st, all), CheckRecExprPairList(vecs, st, all));
    cre_fold_one: (FoldOne(fun, init, vec), st, all) =>
        ThenCheckErr(
            CheckRecFun(fun, st, all),
            ThenCheckErr(CheckRecExpr(init, st, all), CheckRecExpr(vec, st, all)),
        );
    cre_fold_many: (FoldMany(fun, init, vecs), st, all) =>
        ThenCheckErr(
            CheckRecFun(fun, st, all),
            ThenCheckErr(CheckRecExpr(init, st, all), CheckRecExprPairList(vecs, st, all)),
        );
    cre_add: (Add(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_sub: (Sub(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_mul: (Mul(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_lt: (Lt(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_le: (Le(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_gt: (Gt(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_ge: (Ge(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_eq: (Eq(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_neq: (Neq(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_and: (And(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_or: (Or(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_idx: (Index(a, b), st, all) => ThenCheckErr(CheckRecExpr(a, st, all), CheckRecExpr(b, st, all));
    cre_tern: (Ternary(c, t, f), st, all) =>
        ThenCheckErr(
            CheckRecExpr(c, st, all),
            ThenCheckErr(CheckRecExpr(t, st, all), CheckRecExpr(f, st, all)),
        );
    cre_tup_one: (TupleOne(a), st, all) => CheckRecOneTupleArg(a, st, all);
    cre_tup_many: (TupleMany(es), st, all) => CheckRecTupleArgs(es, st, all);
    cre_bytes_one: (BytesOne(a), st, all) => CheckRecOneTupleArg(a, st, all);
    cre_bytes_many: (BytesMany(es), st, all) => CheckRecTupleArgs(es, st, all);
    cre_slit: (StructLit(_, fs), st, all) => CheckRecStructArgs(fs, st, all);
    cre_gslit: (GenericStructLit(_, _, fs), st, all) => CheckRecStructArgs(fs, st, all);
    #[k::equation(owise)]
    cre_leaf: (_, _, _) => OkUnit();
}

#[k::function(total, internal)]
pub fn CheckRecFun(fun: Term<FunExpr>, st: Term<CNameList>, all: Term<CircuitEnv>) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecFun;
    use crate::syntax::exprs::FunExprSyntax::*;
    crf_ref: (FnRef(id), st, all) => CheckRecCallee(IdToStr(id), st, all);
    crf_gref: (FnGenericRef(id, _), st, all) => CheckRecCallee(IdToStr(id), st, all);
    crf_ae: (FnArrowExpr(_, b), st, all) => CheckRecExpr(b, st, all);
    crf_ate: (FnArrowTypedExpr(_, _, b), st, all) => CheckRecExpr(b, st, all);
    crf_ab: (FnArrowBlock(_, b), st, all) => CheckRecBlock(b, st, all);
    crf_atb: (FnArrowTypedBlock(_, _, b), st, all) => CheckRecBlock(b, st, all);
}

#[k::function(total, internal)]
pub fn CheckRecArgGroup(
    ag: Term<ArgGroup>,
    st: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecArgGroup;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use ErrOrOkCtor::*;
    crag_empty: (EmptyArgs(), _, _) => OkUnit();
    crag_one: (OneArg(e), st, all) => CheckRecExpr(e, st, all);
    crag_many: (ManyArgs(es), st, all) => CheckRecExprPairList(es, st, all);
}

#[k::function(total, internal)]
pub fn CheckRecExprPairList(
    es: Term<ExprPairList>,
    st: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecExprPairList;
    use crate::syntax::exprs::ExprPairListSyntax::*;
    cree_cons: (EpCons(h, t), st, all) =>
        ThenCheckErr(CheckRecExpr(h, st, all), CheckRecExprPairList(t, st, all));
    cree_pair: (EpPair(h, last), st, all) =>
        ThenCheckErr(CheckRecExpr(h, st, all), CheckRecExpr(last, st, all));
}

#[k::function(total, internal)]
pub fn CheckRecTupleArgs(
    es: Term<TupleArgPairList>,
    st: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecTupleArgs;
    use crate::syntax::exprs::TupleArgPairListSyntax::*;
    crta_cons: (TapCons(h, t), st, all) =>
        ThenCheckErr(CheckRecOneTupleArg(h, st, all), CheckRecTupleArgs(t, st, all));
    crta_pair: (TapPair(h, last), st, all) =>
        ThenCheckErr(CheckRecOneTupleArg(h, st, all), CheckRecOneTupleArg(last, st, all));
}

#[k::function(total, internal)]
pub fn CheckRecOneTupleArg(
    a: Term<TupleArg>,
    st: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecOneTupleArg;
    use crate::syntax::exprs::TupleArgSyntax::*;
    crota_sp: (SpreadArg(e), st, all) => CheckRecExpr(e, st, all);
    #[k::equation(owise)]
    crota_ex: (e, st, all) => CheckRecExpr(e, st, all);
}

#[k::function(total, internal)]
pub fn CheckRecStructArgs(
    es: Term<StructArgElems>,
    st: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecStructArgs;
    use crate::syntax::exprs::StructArgElemsSyntax::*;
    crsa_cons: (Cons(h, t), st, all) =>
        ThenCheckErr(CheckRecOneStructArg(h, st, all), CheckRecStructArgs(t, st, all));
    #[k::equation(owise)]
    crsa_single: (a, st, all) => CheckRecOneStructArg(a, st, all);
}

#[k::function(total, internal)]
pub fn CheckRecOneStructArg(
    a: Term<StructArg>,
    st: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecOneStructArg;
    use crate::syntax::exprs::StructArgSyntax::*;
    use crate::syntax::exprs::TupleArgSyntax::*;
    crosa_sp: (SpreadArg(e), st, all) => CheckRecExpr(e, st, all);
    crosa_nm: (SaNamed(_, e), st, all) => CheckRecExpr(e, st, all);
    #[k::equation(owise)]
    crosa_pos: (e, st, all) => CheckRecExpr(e, st, all);
}

#[k::function(total, internal)]
pub fn CheckRecCallee(
    name: Term<String>,
    stack: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk> {
    if NameInList(name, stack) {
        ErrOrOkCtor::ErrMsg("recursive circuit call is forbidden")
    } else {
        CheckRecCalleeLookup(name, LookupCircuit(name, all), stack, all)
    }
}

#[k::function(total, internal)]
pub fn CheckRecCalleeLookup(
    name: Term<String>,
    found: Term<OptCircuit>,
    stack: Term<CNameList>,
    all: Term<CircuitEnv>,
) -> Term<ErrOrOk>;

k::equations! {
    for CheckRecCalleeLookup;
    use OptCircuitCtor::*;
    use ErrOrOkCtor::*;
    crcl_none: (_, NoCir(), _, _) => OkUnit();
    crcl_some: (name, SomeCir(_, _, _, _, _, body, _), st, all) =>
        CheckRecBlock(body, CNameListCtor::NmCons(name, st), all);
}

// ============================================================================
// Phase 4: Purity checking
// ============================================================================

#[k::function(total, internal)]
pub fn MergeEff(a: Term<EffectPair>, b: Term<EffectPair>) -> Term<EffectPair>;

k::equations! {
    for MergeEff;
    use EffectPairCtor::*;
    me_go: (Eff(l1, w1), Eff(l2, w2)) => Eff(l1 || l2, w1 || w2);
}

#[k::function(total, internal)]
pub fn CheckPurityAll(tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckPurityAll;
    use DeclTableCtor::*;
    cpa_go: Decls(td, m, l, c, w, cirs, std) =>
        CheckPurityCircuits(cirs, Decls(td, m, l, c, w, cirs, std));
}

#[k::function(total, internal)]
pub fn CheckPurityCircuits(cirs: Term<CircuitEnv>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckPurityCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    cpc_nil: (CirNil(), _) => OkUnit();
    cpc_pure: (CirCons(_, _, true, _, _, _, body, _, rest), tbl) =>
        ThenCheckErr(
            CheckPureEffect(BlockEffects(body, tbl)),
            CheckPurityCircuits(rest, tbl),
        );
    cpc_impure: (CirCons(_, _, false, _, _, _, _, _, rest), tbl) => CheckPurityCircuits(rest, tbl);
}

#[k::function(total, internal)]
pub fn CheckPureEffect(eff: Term<EffectPair>) -> Term<ErrOrOk>;

k::equations! {
    for CheckPureEffect;
    use EffectPairCtor::*;
    use ErrOrOkCtor::*;
    cpure_ok: Eff(false, false) => OkUnit();
    cpure_led: Eff(true, _) => ErrMsg("pure circuit cannot access ledger state");
    cpure_wit: Eff(false, true) => ErrMsg("pure circuit cannot call witness");
}

#[k::function(total, internal)]
pub fn BlockEffects(blk: Term<CompactBlock>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for BlockEffects;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use EffectPairCtor::*;
    be_empty: (EmptyBlock(), _) => Eff(false, false);
    be_go: (Block(seq), tbl) => StmtSeqEffects(seq, tbl);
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
    se_as: (AssignStmt(t, e), tbl) =>
        MergeEff(Eff(true, false), MergeEff(ExprEffects(t, tbl), ExprEffects(e, tbl)));
    se_aa: (AddAssignStmt(t, e), tbl) =>
        MergeEff(Eff(true, false), MergeEff(ExprEffects(t, tbl), ExprEffects(e, tbl)));
    se_sa: (SubAssignStmt(t, e), tbl) =>
        MergeEff(Eff(true, false), MergeEff(ExprEffects(t, tbl), ExprEffects(e, tbl)));
    se_fr: (ForRangeStmt(_, _, _, b), tbl) => StmtEffects(b, tbl);
    se_fe: (ForEachStmt(_, iter, b), tbl) => MergeEff(ExprEffects(iter, tbl), StmtEffects(b, tbl));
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

    ee_var: (VarRef(id), tbl) => VarEffects(IdToStr(id), tbl);
    ee_meth: (MethodCall(b, _, args), tbl) =>
        MergeEff(Eff(true, false), MergeEff(ExprEffects(b, tbl), ArgGroupEffects(args, tbl)));
    ee_call: (Call(id, args), tbl) =>
        MergeEff(ArgGroupEffects(args, tbl), CalleeEffects(IdToStr(id), tbl));
    ee_gcall: (GenericCall(id, _, args), tbl) =>
        MergeEff(ArgGroupEffects(args, tbl), CalleeEffects(IdToStr(id), tbl));
    ee_field: (FieldAccess(b, _), tbl) => ExprEffects(b, tbl);
    ee_not: (Not(x), tbl) => ExprEffects(x, tbl);
    ee_neg: (Neg(x), tbl) => ExprEffects(x, tbl);
    ee_cast: (Cast(x, _), tbl) => ExprEffects(x, tbl);
    ee_disc: (DiscloseExpr(x), tbl) => ExprEffects(x, tbl);
    ee_assert: (AssertExpr(c, _), tbl) => ExprEffects(c, tbl);
    ee_slice: (SliceExpr(_, b, s), tbl) => MergeEff(ExprEffects(b, tbl), ExprEffects(s, tbl));
    ee_map_one: (MapOne(fun, vec), tbl) => MergeEff(FunEffects(fun, tbl), ExprEffects(vec, tbl));
    ee_map_many: (MapMany(fun, vecs), tbl) => MergeEff(FunEffects(fun, tbl), ExprPairListEffects(vecs, tbl));
    ee_fold_one: (FoldOne(fun, init, vec), tbl) =>
        MergeEff(FunEffects(fun, tbl), MergeEff(ExprEffects(init, tbl), ExprEffects(vec, tbl)));
    ee_fold_many: (FoldMany(fun, init, vecs), tbl) =>
        MergeEff(FunEffects(fun, tbl), MergeEff(ExprEffects(init, tbl), ExprPairListEffects(vecs, tbl)));
    ee_add: (Add(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_sub: (Sub(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_mul: (Mul(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_lt: (Lt(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_le: (Le(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_gt: (Gt(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_ge: (Ge(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_eq: (Eq(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_neq: (Neq(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_and: (And(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_or: (Or(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_idx: (Index(a, b), tbl) => MergeEff(ExprEffects(a, tbl), ExprEffects(b, tbl));
    ee_tern: (Ternary(c, t, f), tbl) =>
        MergeEff(ExprEffects(c, tbl), MergeEff(ExprEffects(t, tbl), ExprEffects(f, tbl)));
    ee_tup_one: (TupleOne(a), tbl) => OneTupleArgEffects(a, tbl);
    ee_tup_many: (TupleMany(es), tbl) => TupleArgsEffects(es, tbl);
    ee_bytes_one: (BytesOne(a), tbl) => OneTupleArgEffects(a, tbl);
    ee_bytes_many: (BytesMany(es), tbl) => TupleArgsEffects(es, tbl);
    ee_slit: (StructLit(_, fs), tbl) => StructArgsEffects(fs, tbl);
    ee_gslit: (GenericStructLit(_, _, fs), tbl) => StructArgsEffects(fs, tbl);
    #[k::equation(owise)]
    ee_leaf: (_, _) => Eff(false, false);
}

#[k::function(total, internal)]
pub fn VarEffects(name: Term<String>, tbl: Term<DeclTable>) -> Term<EffectPair> {
    if crate::semantics::decls_env::IsOptLedSome(LookupLedgerOrKernel(name, tbl)) {
        EffectPairCtor::Eff(true, false)
    } else {
        EffectPairCtor::Eff(false, false)
    }
}

#[k::function(total, internal)]
pub fn FunEffects(fun: Term<FunExpr>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for FunEffects;
    use crate::syntax::exprs::FunExprSyntax::*;
    fe_ref: (FnRef(id), tbl) => CalleeEffects(IdToStr(id), tbl);
    fe_gref: (FnGenericRef(id, _), tbl) => CalleeEffects(IdToStr(id), tbl);
    fe_ae: (FnArrowExpr(_, b), tbl) => ExprEffects(b, tbl);
    fe_ate: (FnArrowTypedExpr(_, _, b), tbl) => ExprEffects(b, tbl);
    fe_ab: (FnArrowBlock(_, b), tbl) => BlockEffects(b, tbl);
    fe_atb: (FnArrowTypedBlock(_, _, b), tbl) => BlockEffects(b, tbl);
}

#[k::function(total, internal)]
pub fn ArgGroupEffects(ag: Term<ArgGroup>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for ArgGroupEffects;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use EffectPairCtor::*;
    age_empty: (EmptyArgs(), _) => Eff(false, false);
    age_one: (OneArg(e), tbl) => ExprEffects(e, tbl);
    age_many: (ManyArgs(es), tbl) => ExprPairListEffects(es, tbl);
}

#[k::function(total, internal)]
pub fn ExprPairListEffects(es: Term<ExprPairList>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for ExprPairListEffects;
    use crate::syntax::exprs::ExprPairListSyntax::*;
    eee_cons: (EpCons(h, t), tbl) => MergeEff(ExprEffects(h, tbl), ExprPairListEffects(t, tbl));
    eee_pair: (EpPair(h, last), tbl) => MergeEff(ExprEffects(h, tbl), ExprEffects(last, tbl));
}

#[k::function(total, internal)]
pub fn TupleArgsEffects(es: Term<TupleArgPairList>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for TupleArgsEffects;
    use crate::syntax::exprs::TupleArgPairListSyntax::*;
    tae_cons: (TapCons(h, t), tbl) => MergeEff(OneTupleArgEffects(h, tbl), TupleArgsEffects(t, tbl));
    tae_pair: (TapPair(h, last), tbl) => MergeEff(OneTupleArgEffects(h, tbl), OneTupleArgEffects(last, tbl));
}

#[k::function(total, internal)]
pub fn OneTupleArgEffects(a: Term<TupleArg>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for OneTupleArgEffects;
    use crate::syntax::exprs::TupleArgSyntax::*;
    otae_sp: (SpreadArg(e), tbl) => ExprEffects(e, tbl);
    #[k::equation(owise)]
    otae_ex: (e, tbl) => ExprEffects(e, tbl);
}

#[k::function(total, internal)]
pub fn StructArgsEffects(es: Term<StructArgElems>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for StructArgsEffects;
    use crate::syntax::exprs::StructArgElemsSyntax::*;
    sae_cons: (Cons(h, t), tbl) => MergeEff(OneStructArgEffects(h, tbl), StructArgsEffects(t, tbl));
    #[k::equation(owise)]
    sae_single: (a, tbl) => OneStructArgEffects(a, tbl);
}

#[k::function(total, internal)]
pub fn OneStructArgEffects(a: Term<StructArg>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for OneStructArgEffects;
    use crate::syntax::exprs::StructArgSyntax::*;
    use crate::syntax::exprs::TupleArgSyntax::*;
    osae_sp: (SpreadArg(e), tbl) => ExprEffects(e, tbl);
    osae_nm: (SaNamed(_, e), tbl) => ExprEffects(e, tbl);
    #[k::equation(owise)]
    osae_pos: (e, tbl) => ExprEffects(e, tbl);
}

#[k::function(total, internal)]
pub fn CalleeEffects(name: Term<String>, tbl: Term<DeclTable>) -> Term<EffectPair>;

k::equations! {
    for CalleeEffects;
    use DeclTableCtor::*;
    ce_go: (name, Decls(td, m, l, c, wits, cirs, std)) =>
        CalleeEffectsFound(
            LookupCircuit(name, cirs),
            LookupWitness(name, wits),
            Decls(td, m, l, c, wits, cirs, std),
        );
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
    cef_wit: (NoCir(), SomeWit(_, _, _, _), _) => Eff(false, true);
    cef_cir: (SomeCir(_, _, _, _, _, body, _), _, tbl) => BlockEffects(body, tbl);
    #[k::equation(owise)]
    cef_none: (_, _, _) => Eff(false, false);
}
