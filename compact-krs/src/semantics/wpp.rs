//! Witness Protection Pass (WPP) for Midnight Compact (M2.2).
//!
//! Tracks private data taint across a 3-level lattice (`#tClean` < `#tParam` < `#tWitness`):
//! - Constructor & exported circuit parameters enter with `#tParam`.
//! - `witness` function calls return `#tWitness`.
//! - `disclose(e)` checks `e` for nested leaks and returns `#tClean`.
//! - Ledger operations (including chained `Map.lookup` keys) reject any tainted argument
//!   OR tainted control guard, except `kernel.claimContractCall`'s 3rd `comm` argument
//!   which declares `(discloses nothing)`.
//! - Exported circuit return values reject `#tWitness` (while allowing `#tParam`).

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::check::ThenCheckErr;
use crate::semantics::decls_env::{
    CircuitEnv, CircuitEnvCtor, CtorOpt, CtorOptCtor, DeclTable, DeclTableCtor, LookupCircuit,
    LookupWitness, OptCircuit, OptCircuitCtor, OptWitness, OptWitnessCtor,
};
use crate::semantics::values::{ErrOrOk, ErrOrOkCtor, IdToStr};
use crate::syntax::decls::{Param, ParamElems, ParamGroup};
use crate::syntax::exprs::{
    ArgGroup, ArrowParam, ArrowParamElems, ArrowParamGroup, CompactExpr, ExprPairList, FunExpr,
    StructArg, StructArgElems, TupleArg, TupleArgPairList,
};
use crate::syntax::stmts::{
    CompactBlock, CompactPat, CompactStmt, PatElems, StmtSeq, StructPatElems, StructPatField,
};

k::sorts! {
    TaintLevel: KResult;
    TaintEnv: KResult;
    TaintList: KResult;
    WppExprRes: KResult;
    WppListRes: KResult;
    WppStmtRes: KResult;
}

#[k::constructors(sort = TaintLevel, result = k::KResult, internal)]
pub enum TaintLevelCtor {
    #[k::syntax("#tClean")]
    TClean(),
    #[k::syntax("#tParam")]
    TParam(),
    #[k::syntax("#tWitness")]
    TWitness(),
}

#[k::constructors(sort = TaintEnv, result = k::KResult, internal)]
pub enum TaintEnvCtor {
    #[k::syntax("#tnvNil")]
    TnvNil(),
    #[k::syntax("#tnvCons ( {name} , {lvl} , {tail} )")]
    TnvCons { name: String, lvl: TaintLevel, tail: TaintEnv },
}

#[k::constructors(sort = TaintList, result = k::KResult, internal)]
pub enum TaintListCtor {
    #[k::syntax("#tlNil")]
    TlNil(),
    #[k::syntax("#tlCons ( {head} , {tail} )")]
    TlCons { head: TaintLevel, tail: TaintList },
}

#[k::constructors(sort = WppExprRes, result = k::KResult, internal)]
pub enum WppExprResCtor {
    #[k::syntax("#weOk ( {taint} )")]
    WeOk { taint: TaintLevel },
    #[k::syntax("#weErr ( {msg} )")]
    WeErr { msg: String },
}

#[k::constructors(sort = WppListRes, result = k::KResult, internal)]
pub enum WppListResCtor {
    #[k::syntax("#wlOk ( {taints} )")]
    WlOk { taints: TaintList },
    #[k::syntax("#wlErr ( {msg} )")]
    WlErr { msg: String },
}

#[k::constructors(sort = WppStmtRes, result = k::KResult, internal)]
pub enum WppStmtResCtor {
    #[k::syntax("#wsOk ( {env} , {ret_taint} )")]
    WsOk { env: TaintEnv, ret_taint: TaintLevel },
    #[k::syntax("#wsErr ( {msg} )")]
    WsErr { msg: String },
}

// ============================================================================
// Taint lattice & environment helpers
// ============================================================================

#[k::function(total, internal)]
pub fn MergeTaint(a: Term<TaintLevel>, b: Term<TaintLevel>) -> Term<TaintLevel>;

k::equations! {
    for MergeTaint;
    use TaintLevelCtor::*;
    mt_cl: (TClean(), x) => x;
    mt_cr: (x, TClean()) => x;
    mt_wl: (TWitness(), _) => TWitness();
    mt_wr: (_, TWitness()) => TWitness();
    mt_pp: (TParam(), TParam()) => TParam();
}

#[k::function(total, internal)]
pub fn IsTainted(t: Term<TaintLevel>) -> Term<Bool>;

k::equations! {
    for IsTainted;
    use TaintLevelCtor::*;
    it_clean: TClean() => false;
    #[k::equation(owise)]
    it_other: _ => true;
}

#[k::function(total, internal)]
pub fn IsWitnessTainted(t: Term<TaintLevel>) -> Term<Bool>;

k::equations! {
    for IsWitnessTainted;
    use TaintLevelCtor::*;
    iwt_wit: TWitness() => true;
    #[k::equation(owise)]
    iwt_other: _ => false;
}

#[k::function(total, internal)]
pub fn LookupTaint(name: Term<String>, env: Term<TaintEnv>) -> Term<TaintLevel>;

k::equations! {
    for LookupTaint;
    use TaintEnvCtor::*;
    use TaintLevelCtor::*;
    lt_nil: (_, TnvNil()) => TClean();
    lt_cons: (n, TnvCons(k, lvl, t)) => LookupTaintStep(n, k, lvl, t);
}

#[k::function(total, internal)]
pub fn LookupTaintStep(
    n: Term<String>,
    k: Term<String>,
    lvl: Term<TaintLevel>,
    t: Term<TaintEnv>,
) -> Term<TaintLevel> {
    if n.eq::<String>(k) {
        lvl
    } else {
        LookupTaint(n, t)
    }
}

#[k::function(total, internal)]
pub fn BindParamGroupTaints(ps: Term<ParamGroup>, lvl: Term<TaintLevel>) -> Term<TaintEnv>;

k::equations! {
    for BindParamGroupTaints;
    use crate::syntax::decls::ParamGroupSyntax::*;
    use TaintEnvCtor::*;
    bpgt_empty: (EmptyParams(), _) => TnvNil();
    bpgt_args: (Params(es), lvl) => BindParamElemsTaints(es, lvl);
}

#[k::function(total, internal)]
pub fn BindParamElemsTaints(es: Term<ParamElems>, lvl: Term<TaintLevel>) -> Term<TaintEnv>;

k::equations! {
    for BindParamElemsTaints;
    use crate::syntax::decls::ParamElemsSyntax::*;
    use TaintEnvCtor::*;
    bpet_cons: (Cons(p, t), lvl) => BindOneParamTaint(p, lvl, BindParamElemsTaints(t, lvl));
    #[k::equation(owise)]
    bpet_single: (p, lvl) => BindOneParamTaint(p, lvl, TnvNil());
}

#[k::function(total, internal)]
pub fn BindOneParamTaint(
    p: Term<Param>,
    lvl: Term<TaintLevel>,
    tail: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for BindOneParamTaint;
    use crate::syntax::decls::ParamSyntax::*;
    use TaintEnvCtor::*;
    bopt_go: (ParamDecl(id, _), lvl, tail) => TnvCons(IdToStr(id), lvl, tail);
}

#[k::function(total, internal)]
pub fn ZipParamGroupTaints(ps: Term<ParamGroup>, ts: Term<TaintList>) -> Term<TaintEnv>;

k::equations! {
    for ZipParamGroupTaints;
    use crate::syntax::decls::ParamGroupSyntax::*;
    use TaintEnvCtor::*;
    zpgt_empty: (EmptyParams(), _) => TnvNil();
    zpgt_args: (Params(es), ts) => ZipParamElemsTaints(es, ts);
}

#[k::function(total, internal)]
pub fn ZipParamElemsTaints(es: Term<ParamElems>, ts: Term<TaintList>) -> Term<TaintEnv>;

k::equations! {
    for ZipParamElemsTaints;
    use crate::syntax::decls::ParamElemsSyntax::*;
    use TaintListCtor::*;
    use TaintEnvCtor::*;
    zpet_cc: (Cons(p, pt), TlCons(h, tt)) => BindOneParamTaint(p, h, ZipParamElemsTaints(pt, tt));
    zpet_cnil: (Cons(_, _), TlNil()) => TnvNil();
    #[k::equation(owise)]
    zpet_single: (p, ts) => ZipParamLastTaint(p, ts);
}

#[k::function(total, internal)]
pub fn ZipParamLastTaint(p: Term<Param>, ts: Term<TaintList>) -> Term<TaintEnv>;

k::equations! {
    for ZipParamLastTaint;
    use TaintListCtor::*;
    use TaintEnvCtor::*;
    zplt_ok: (p, TlCons(h, _)) => BindOneParamTaint(p, h, TnvNil());
    #[k::equation(owise)]
    zplt_nil: (_, _) => TnvNil();
}

#[k::function(total, internal)]
pub fn BindPatTaint(pat: Term<CompactPat>, lvl: Term<TaintLevel>, env: Term<TaintEnv>) -> Term<TaintEnv>;

k::equations! {
    for BindPatTaint;
    use crate::syntax::stmts::CompactPatSyntax::*;
    use TaintEnvCtor::*;
    bpt_id: (PatId(id), lvl, env) => TnvCons(IdToStr(id), lvl, env);
    bpt_tup: (PatTuple(es), lvl, env) => BindPatElemsTaint(es, lvl, env);
    bpt_st: (PatStruct(fs), lvl, env) => BindStructPatTaint(fs, lvl, env);
}

#[k::function(total, internal)]
pub fn BindPatElemsTaint(
    es: Term<PatElems>,
    lvl: Term<TaintLevel>,
    env: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for BindPatElemsTaint;
    use crate::syntax::stmts::PatElemsSyntax::*;
    bpet2_cons: (Cons(h, t), lvl, env) => BindPatElemsTaint(t, lvl, BindPatTaint(h, lvl, env));
    #[k::equation(owise)]
    bpet2_single: (p, lvl, env) => BindPatTaint(p, lvl, env);
}

#[k::function(total, internal)]
pub fn BindStructPatTaint(
    fs: Term<StructPatElems>,
    lvl: Term<TaintLevel>,
    env: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for BindStructPatTaint;
    use crate::syntax::stmts::StructPatElemsSyntax::*;
    bspt_cons: (Cons(h, t), lvl, env) =>
        BindStructPatTaint(t, lvl, BindOneStructPatTaint(h, lvl, env));
    #[k::equation(owise)]
    bspt_single: (f, lvl, env) => BindOneStructPatTaint(f, lvl, env);
}

#[k::function(total, internal)]
pub fn BindOneStructPatTaint(
    f: Term<StructPatField>,
    lvl: Term<TaintLevel>,
    env: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for BindOneStructPatTaint;
    use crate::syntax::stmts::StructPatFieldSyntax::*;
    use TaintEnvCtor::*;
    bospt_short: (SpShort(id), lvl, env) => TnvCons(IdToStr(id), lvl, env);
    bospt_bind: (SpBind(_, pat), lvl, env) => BindPatTaint(pat, lvl, env);
}

#[k::function(total, internal)]
pub fn ZipArrowParamsTaints(
    ps: Term<ArrowParamGroup>,
    ts: Term<TaintList>,
    outer: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for ZipArrowParamsTaints;
    use crate::syntax::exprs::ArrowParamGroupSyntax::*;
    zapt_empty: (EmptyArrowParams(), _, outer) => outer;
    zapt_args: (ArrowParams(es), ts, outer) => ZipArrowParamElemsTaints(es, ts, outer);
}

#[k::function(total, internal)]
pub fn ZipArrowParamElemsTaints(
    es: Term<ArrowParamElems>,
    ts: Term<TaintList>,
    outer: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for ZipArrowParamElemsTaints;
    use crate::syntax::exprs::ArrowParamElemsSyntax::*;
    use TaintListCtor::*;
    zapet_cc: (Cons(p, pt), TlCons(h, tt), outer) =>
        BindOneArrowParamTaint(p, h, ZipArrowParamElemsTaints(pt, tt, outer));
    zapet_cnil: (Cons(_, _), TlNil(), outer) => outer;
    #[k::equation(owise)]
    zapet_single: (p, ts, outer) => ZipArrowParamLastTaint(p, ts, outer);
}

#[k::function(total, internal)]
pub fn ZipArrowParamLastTaint(
    p: Term<ArrowParam>,
    ts: Term<TaintList>,
    outer: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for ZipArrowParamLastTaint;
    use TaintListCtor::*;
    zaplt_ok: (p, TlCons(h, _), outer) => BindOneArrowParamTaint(p, h, outer);
    #[k::equation(owise)]
    zaplt_nil: (_, _, outer) => outer;
}

#[k::function(total, internal)]
pub fn BindOneArrowParamTaint(
    p: Term<ArrowParam>,
    lvl: Term<TaintLevel>,
    tail: Term<TaintEnv>,
) -> Term<TaintEnv>;

k::equations! {
    for BindOneArrowParamTaint;
    use crate::syntax::exprs::ArrowParamSyntax::*;
    use TaintEnvCtor::*;
    boapt_u: (ApUntyped(id), lvl, tail) => TnvCons(IdToStr(id), lvl, tail);
    boapt_t: (ApTyped(id, _), lvl, tail) => TnvCons(IdToStr(id), lvl, tail);
}

#[k::function(total, internal)]
pub fn AnyTaintedInList(ts: Term<TaintList>) -> Term<Bool>;

k::equations! {
    for AnyTaintedInList;
    use TaintListCtor::*;
    atil_nil: TlNil() => false;
    atil_cons: TlCons(h, t) => IsTainted(h) || AnyTaintedInList(t);
}

#[k::function(total, internal)]
pub fn AnyTaintedSkipIdx(ts: Term<TaintList>, idx: Term<Int>, skip: Term<Int>) -> Term<Bool>;

k::equations! {
    for AnyTaintedSkipIdx;
    use TaintListCtor::*;
    atsi_nil: (TlNil(), _, _) => false;
    atsi_cons: (TlCons(h, t), i, skip) =>
        ((i != skip) && IsTainted(h)) || AnyTaintedSkipIdx(t, i + 1, skip);
}

#[k::function(total, internal)]
pub fn FoldTaintList(ts: Term<TaintList>) -> Term<TaintLevel>;

k::equations! {
    for FoldTaintList;
    use TaintListCtor::*;
    use TaintLevelCtor::*;
    ftl_nil: TlNil() => TClean();
    ftl_cons: TlCons(h, t) => MergeTaint(h, FoldTaintList(t));
}

// ============================================================================
// Top-level WPP entry point
// ============================================================================

#[k::function(total, internal)]
pub fn CheckWppAll(tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckWppAll;
    use DeclTableCtor::*;
    cwa_go: Decls(td, m, l, ctor, w, c, std) =>
        ThenCheckErr(
            CheckWppCtor(ctor, Decls(td, m, l, ctor, w, c, std)),
            CheckWppCircuits(c, Decls(td, m, l, ctor, w, c, std)),
        );
}

#[k::function(total, internal)]
pub fn CheckWppCtor(ctor: Term<CtorOpt>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckWppCtor;
    use CtorOptCtor::*;
    use ErrOrOkCtor::*;
    use TaintLevelCtor::*;
    cwct_none: (NoCtor(), _) => OkUnit();
    cwct_some: (SomeCtor(ps, body), tbl) =>
        FinishCtorWpp(WppBlock(body, BindParamGroupTaints(ps, TParam()), TClean(), tbl));
}

#[k::function(total, internal)]
pub fn FinishCtorWpp(res: Term<WppStmtRes>) -> Term<ErrOrOk>;

k::equations! {
    for FinishCtorWpp;
    use WppStmtResCtor::*;
    use ErrOrOkCtor::*;
    fcw_err: WsErr(msg) => ErrMsg(msg);
    fcw_ok: WsOk(_, _) => OkUnit();
}

#[k::function(total, internal)]
pub fn CheckWppCircuits(cirs: Term<CircuitEnv>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckWppCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    use TaintLevelCtor::*;
    cwc_nil: (CirNil(), _) => OkUnit();
    cwc_exp: (CirCons(_, true, _, _, ps, _, body, _, rest), tbl) =>
        ThenCheckErr(
            FinishExportedWpp(WppBlock(body, BindParamGroupTaints(ps, TParam()), TClean(), tbl)),
            CheckWppCircuits(rest, tbl),
        );
    cwc_priv: (CirCons(_, false, _, _, _, _, _, _, rest), tbl) => CheckWppCircuits(rest, tbl);
}

#[k::function(total, internal)]
pub fn FinishExportedWpp(res: Term<WppStmtRes>) -> Term<ErrOrOk>;

k::equations! {
    for FinishExportedWpp;
    use WppStmtResCtor::*;
    use ErrOrOkCtor::*;
    few_err: WsErr(msg) => ErrMsg(msg);
    few_ok: WsOk(_, ret_taint) => CheckExportedReturnTaint(ret_taint);
}

#[k::function(total, internal)]
pub fn CheckExportedReturnTaint(ret_taint: Term<TaintLevel>) -> Term<ErrOrOk> {
    if IsWitnessTainted(ret_taint) {
        ErrOrOkCtor::ErrMsg("witness data returned from exported circuit without disclose")
    } else {
        ErrOrOkCtor::OkUnit()
    }
}

// ============================================================================
// WPP statement analysis
// ============================================================================

#[k::function(total, internal)]
pub fn WppBlock(
    blk: Term<CompactBlock>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppBlock;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use WppStmtResCtor::*;
    use TaintLevelCtor::*;
    wb_empty: (EmptyBlock(), env, _, _) => WsOk(env, TClean());
    wb_nonempty: (Block(seq), env, guard, tbl) => WppStmtSeq(seq, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppStmtSeq(
    seq: Term<StmtSeq>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppStmtSeq;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    wss_cons: (Cons(h, t), env, guard, tbl) =>
        WppStmtThen(WppStmt(h, env, guard, tbl), t, guard, tbl);
    #[k::equation(owise)]
    wss_single: (s, env, guard, tbl) => WppStmt(s, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppStmtThen(
    first: Term<WppStmtRes>,
    rest: Term<StmtSeq>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppStmtThen;
    use WppStmtResCtor::*;
    wst_err: (WsErr(msg), _, _, _) => WsErr(msg);
    wst_ok: (WsOk(env, r1), rest, guard, tbl) =>
        MergeWppSeqRet(r1, WppStmtSeq(rest, env, guard, tbl));
}

#[k::function(total, internal)]
pub fn MergeWppSeqRet(r1: Term<TaintLevel>, second: Term<WppStmtRes>) -> Term<WppStmtRes>;

k::equations! {
    for MergeWppSeqRet;
    use WppStmtResCtor::*;
    mwsr_err: (_, WsErr(msg)) => WsErr(msg);
    mwsr_ok: (r1, WsOk(env, r2)) => WsOk(env, MergeTaint(r1, r2));
}

#[k::function(total, internal)]
pub fn WppStmt(
    stmt: Term<CompactStmt>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppStmt;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use WppStmtResCtor::*;
    use TaintLevelCtor::*;

    ws_ci: (ConstInfer(pat, init), env, guard, tbl) =>
        WppConst(pat, WppExpr(init, env, guard, tbl), env);
    ws_ct: (ConstTyped(pat, _, init), env, guard, tbl) =>
        WppConst(pat, WppExpr(init, env, guard, tbl), env);
    ws_ru: (ReturnUnit(), env, _, _) => WsOk(env, TClean());
    ws_rv: (ReturnVal(e), env, guard, tbl) =>
        WppReturn(WppExpr(e, env, guard, tbl), env, guard);
    ws_as: (AssignStmt(target, rhs), env, guard, tbl) =>
        WppLedgerWriteWithTarget(
            WppLedgerChainBase(target, env, guard, tbl),
            WppExpr(rhs, env, guard, tbl),
            env,
            guard,
        );
    ws_aa: (AddAssignStmt(target, rhs), env, guard, tbl) =>
        WppLedgerWriteWithTarget(
            WppLedgerChainBase(target, env, guard, tbl),
            WppExpr(rhs, env, guard, tbl),
            env,
            guard,
        );
    ws_sa: (SubAssignStmt(target, rhs), env, guard, tbl) =>
        WppLedgerWriteWithTarget(
            WppLedgerChainBase(target, env, guard, tbl),
            WppExpr(rhs, env, guard, tbl),
            env,
            guard,
        );
    ws_fr: (ForRangeStmt(id, _, _, body), env, guard, tbl) =>
        WppRestoreScope(
            WppStmt(body, TaintEnvCtor::TnvCons(IdToStr(id), TClean(), env), guard, tbl),
            env,
        );
    ws_fe: (ForEachStmt(id, iter, body), env, guard, tbl) =>
        WppForEach(IdToStr(id), WppExpr(iter, env, guard, tbl), body, env, guard, tbl);
    ws_ex: (ExprStmt(e), env, guard, tbl) => WppExprStmt(WppExpr(e, env, guard, tbl), env);
    ws_bk: (BlockStmt(b), env, guard, tbl) =>
        WppRestoreScope(WppBlock(b, env, guard, tbl), env);
    ws_if: (IfOnly(c, t), env, guard, tbl) =>
        WppIfOnly(WppExpr(c, env, guard, tbl), t, env, guard, tbl);
    ws_ife: (IfElse(c, t, e), env, guard, tbl) =>
        WppIfElse(WppExpr(c, env, guard, tbl), t, e, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppConst(
    pat: Term<CompactPat>,
    init: Term<WppExprRes>,
    env: Term<TaintEnv>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppConst;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    use TaintLevelCtor::*;
    wc_err: (_, WeErr(msg), _) => WsErr(msg);
    wc_ok: (pat, WeOk(t), env) => WsOk(BindPatTaint(pat, t, env), TClean());
}

#[k::function(total, internal)]
pub fn WppReturn(
    val: Term<WppExprRes>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppReturn;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    wr_err: (WeErr(msg), _, _) => WsErr(msg);
    wr_ok: (WeOk(t), env, guard) => WsOk(env, MergeTaint(t, guard));
}

#[k::function(total, internal)]
pub fn WppLedgerWriteWithTarget(
    base_res: Term<WppExprRes>,
    rhs: Term<WppExprRes>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppLedgerWriteWithTarget;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    wlwwt_eb: (WeErr(msg), _, _, _) => WsErr(msg);
    wlwwt_er: (WeOk(_), WeErr(msg), _, _) => WsErr(msg);
    wlwwt_ok: (WeOk(_), WeOk(t), env, guard) => CheckLedgerLeak(t, guard, env);
}

#[k::function(total, internal)]
pub fn CheckLedgerLeak(
    val_taint: Term<TaintLevel>,
    guard: Term<TaintLevel>,
    env: Term<TaintEnv>,
) -> Term<WppStmtRes> {
    if IsTainted(guard) {
        WppStmtResCtor::WsErr("ledger operation guarded by undisclosed condition")
    } else if IsTainted(val_taint) {
        WppStmtResCtor::WsErr("undisclosed data flowing into ledger operation")
    } else {
        WppStmtResCtor::WsOk(env, TaintLevelCtor::TClean())
    }
}

#[k::function(total, internal)]
pub fn WppForEach(
    name: Term<String>,
    iter: Term<WppExprRes>,
    body: Term<CompactStmt>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppForEach;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    wfe_err: (_, WeErr(msg), _, _, _, _) => WsErr(msg);
    wfe_ok: (name, WeOk(it), body, env, guard, tbl) =>
        WppRestoreScope(
            WppStmt(body, TaintEnvCtor::TnvCons(name, it, env), guard, tbl),
            env,
        );
}

#[k::function(total, internal)]
pub fn WppExprStmt(res: Term<WppExprRes>, env: Term<TaintEnv>) -> Term<WppStmtRes>;

k::equations! {
    for WppExprStmt;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    use TaintLevelCtor::*;
    wes_err: (WeErr(msg), _) => WsErr(msg);
    wes_ok: (WeOk(_), env) => WsOk(env, TClean());
}

#[k::function(total, internal)]
pub fn WppRestoreScope(res: Term<WppStmtRes>, outer_env: Term<TaintEnv>) -> Term<WppStmtRes>;

k::equations! {
    for WppRestoreScope;
    use WppStmtResCtor::*;
    wrs_err: (WsErr(msg), _) => WsErr(msg);
    wrs_ok: (WsOk(_, rt), env) => WsOk(env, rt);
}

#[k::function(total, internal)]
pub fn WppIfOnly(
    cond: Term<WppExprRes>,
    then_s: Term<CompactStmt>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppIfOnly;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    wio_err: (WeErr(msg), _, _, _, _) => WsErr(msg);
    wio_ok: (WeOk(ct), then_s, env, guard, tbl) =>
        WppRestoreScope(WppStmt(then_s, env, MergeTaint(guard, ct), tbl), env);
}

#[k::function(total, internal)]
pub fn WppIfElse(
    cond: Term<WppExprRes>,
    then_s: Term<CompactStmt>,
    else_s: Term<CompactStmt>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppIfElse;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    wie_err: (WeErr(msg), _, _, _, _, _) => WsErr(msg);
    wie_ok: (WeOk(ct), then_s, else_s, env, guard, tbl) =>
        CombineWppIfElse(
            WppStmt(then_s, env, MergeTaint(guard, ct), tbl),
            WppStmt(else_s, env, MergeTaint(guard, ct), tbl),
            env,
        );
}

#[k::function(total, internal)]
pub fn CombineWppIfElse(
    r1: Term<WppStmtRes>,
    r2: Term<WppStmtRes>,
    env: Term<TaintEnv>,
) -> Term<WppStmtRes>;

k::equations! {
    for CombineWppIfElse;
    use WppStmtResCtor::*;
    cwie_e1: (WsErr(msg), _, _) => WsErr(msg);
    cwie_e2: (WsOk(_, _), WsErr(msg), _) => WsErr(msg);
    cwie_ok: (WsOk(_, t1), WsOk(_, t2), env) => WsOk(env, MergeTaint(t1, t2));
}

// ============================================================================
// WPP expression analysis
// ============================================================================

#[k::function(total, internal)]
pub fn WppLedgerChainBase(
    base: Term<CompactExpr>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppLedgerChainBase;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use WppExprResCtor::*;
    use TaintLevelCtor::*;
    wlcb_var: (VarRef(_), _, _, _) => WeOk(TClean());
    wlcb_meth: (MethodCall(inner, m, args), env, guard, tbl) =>
        WppLedgerMethodCall(
            WppLedgerChainBase(inner, env, guard, tbl),
            IdToStr(m),
            WppExprList(args, env, guard, tbl),
            guard,
        );
    #[k::equation(owise)]
    wlcb_other: (e, env, guard, tbl) => WppExpr(e, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppExpr(
    e: Term<CompactExpr>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use WppExprResCtor::*;
    use TaintLevelCtor::*;

    we_nat: (NatLit(_), _, _, _) => WeOk(TClean());
    we_true: (true, _, _, _) => WeOk(TClean());
    we_false: (false, _, _, _) => WeOk(TClean());
    we_str: (StrLit(_), _, _, _) => WeOk(TClean());
    we_pad: (PadExpr(_, _), _, _, _) => WeOk(TClean());
    we_def: (DefaultExpr(_), _, _, _) => WeOk(TClean());
    we_var: (VarRef(id), env, _, _) => WeOk(LookupTaint(IdToStr(id), env));
    we_disclose: (DiscloseExpr(x), env, guard, tbl) =>
        WppClearTaint(WppExpr(x, env, guard, tbl));
    we_assert: (AssertExpr(c, _), env, guard, tbl) =>
        WppClearTaint(WppExpr(c, env, guard, tbl));
    we_not: (Not(x), env, guard, tbl) => WppExpr(x, env, guard, tbl);
    we_neg: (Neg(x), env, guard, tbl) => WppExpr(x, env, guard, tbl);
    we_cast: (Cast(x, _), env, guard, tbl) => WppExpr(x, env, guard, tbl);
    we_field: (FieldAccess(b, _), env, guard, tbl) => WppExpr(b, env, guard, tbl);
    we_slice: (SliceExpr(_, b, s), env, guard, tbl) =>
        WppBin(WppExpr(b, env, guard, tbl), WppExpr(s, env, guard, tbl));
    we_add: (Add(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_sub: (Sub(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_mul: (Mul(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_eq: (Eq(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_neq: (Neq(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_lt: (Lt(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_le: (Le(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_gt: (Gt(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_ge: (Ge(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_and: (And(a, b), env, guard, tbl) =>
        WppShortCircuit(WppExpr(a, env, guard, tbl), b, env, guard, tbl);
    we_or: (Or(a, b), env, guard, tbl) =>
        WppShortCircuit(WppExpr(a, env, guard, tbl), b, env, guard, tbl);
    we_tern: (Ternary(c, t, f), env, guard, tbl) =>
        WppTernary(WppExpr(c, env, guard, tbl), t, f, env, guard, tbl);
    we_idx: (Index(a, b), env, guard, tbl) =>
        WppBin(WppExpr(a, env, guard, tbl), WppExpr(b, env, guard, tbl));
    we_tup_empty: (TupleEmpty(), _, _, _) => WeOk(TClean());
    we_tup_one: (TupleOne(a), env, guard, tbl) => WppOneTupleArg(a, env, guard, tbl);
    we_tup_many: (TupleMany(es), env, guard, tbl) =>
        WppFoldList(WppTupleArgPairList(es, env, guard, tbl));
    we_bytes_empty: (BytesEmpty(), _, _, _) => WeOk(TClean());
    we_bytes_one: (BytesOne(a), env, guard, tbl) => WppOneTupleArg(a, env, guard, tbl);
    we_bytes_many: (BytesMany(es), env, guard, tbl) =>
        WppFoldList(WppTupleArgPairList(es, env, guard, tbl));
    we_slit_empty: (StructLitEmpty(_), _, _, _) => WeOk(TClean());
    we_slit: (StructLit(_, fs), env, guard, tbl) =>
        WppFoldList(WppStructArgElems(fs, env, guard, tbl));
    we_gslit_empty: (GenericStructLitEmpty(_, _), _, _, _) => WeOk(TClean());
    we_gslit: (GenericStructLit(_, _, fs), env, guard, tbl) =>
        WppFoldList(WppStructArgElems(fs, env, guard, tbl));
    we_map_one: (MapOne(fun, vec), env, guard, tbl) =>
        WppMapExpr(
            fun,
            ConsWppTaint(WppExpr(vec, env, guard, tbl), WppListResCtor::WlOk(TaintListCtor::TlNil())),
            env,
            guard,
            tbl,
        );
    we_map_many: (MapMany(fun, vecs), env, guard, tbl) =>
        WppMapExpr(fun, WppExprPairList(vecs, env, guard, tbl), env, guard, tbl);
    we_fold_one: (FoldOne(fun, init, vec), env, guard, tbl) =>
        WppFoldExpr(
            fun,
            WppExpr(init, env, guard, tbl),
            ConsWppTaint(WppExpr(vec, env, guard, tbl), WppListResCtor::WlOk(TaintListCtor::TlNil())),
            env,
            guard,
            tbl,
        );
    we_fold_many: (FoldMany(fun, init, vecs), env, guard, tbl) =>
        WppFoldExpr(
            fun,
            WppExpr(init, env, guard, tbl),
            WppExprPairList(vecs, env, guard, tbl),
            env,
            guard,
            tbl,
        );
    we_call: (Call(id, args), env, guard, tbl) =>
        WppCall(IdToStr(id), WppExprList(args, env, guard, tbl), guard, tbl);
    we_gcall: (GenericCall(id, _, args), env, guard, tbl) =>
        WppCall(IdToStr(id), WppExprList(args, env, guard, tbl), guard, tbl);
    we_meth: (MethodCall(base, m, args), env, guard, tbl) =>
        WppLedgerMethodCall(
            WppLedgerChainBase(base, env, guard, tbl),
            IdToStr(m),
            WppExprList(args, env, guard, tbl),
            guard,
        );
}

#[k::function(total, internal)]
pub fn WppClearTaint(res: Term<WppExprRes>) -> Term<WppExprRes>;

k::equations! {
    for WppClearTaint;
    use WppExprResCtor::*;
    use TaintLevelCtor::*;
    wct_err: WeErr(msg) => WeErr(msg);
    wct_ok: WeOk(_) => WeOk(TClean());
}

#[k::function(total, internal)]
pub fn WppBin(a: Term<WppExprRes>, b: Term<WppExprRes>) -> Term<WppExprRes>;

k::equations! {
    for WppBin;
    use WppExprResCtor::*;
    wb_ea: (WeErr(msg), _) => WeErr(msg);
    wb_eb: (WeOk(_), WeErr(msg)) => WeErr(msg);
    wb_ok: (WeOk(ta), WeOk(tb)) => WeOk(MergeTaint(ta, tb));
}

#[k::function(total, internal)]
pub fn WppShortCircuit(
    lhs: Term<WppExprRes>,
    rhs: Term<CompactExpr>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppShortCircuit;
    use WppExprResCtor::*;
    wsc_err: (WeErr(msg), _, _, _, _) => WeErr(msg);
    wsc_ok: (WeOk(lt), rhs, env, guard, tbl) =>
        WppBin(WeOk(lt), WppExpr(rhs, env, MergeTaint(guard, lt), tbl));
}

#[k::function(total, internal)]
pub fn WppTernary(
    cond: Term<WppExprRes>,
    t: Term<CompactExpr>,
    f: Term<CompactExpr>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppTernary;
    use WppExprResCtor::*;
    wt_err: (WeErr(msg), _, _, _, _, _) => WeErr(msg);
    wt_ok: (WeOk(ct), t, f, env, guard, tbl) =>
        WppBin(
            WeOk(ct),
            WppBin(
                WppExpr(t, env, MergeTaint(guard, ct), tbl),
                WppExpr(f, env, MergeTaint(guard, ct), tbl),
            ),
        );
}

#[k::function(total, internal)]
pub fn WppExprList(
    es: Term<ArgGroup>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppListRes>;

k::equations! {
    for WppExprList;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use WppListResCtor::*;
    use TaintListCtor::*;
    wel_empty: (EmptyArgs(), _, _, _) => WlOk(TlNil());
    wel_one: (OneArg(x), env, guard, tbl) =>
        ConsWppTaint(WppExpr(x, env, guard, tbl), WlOk(TlNil()));
    wel_many: (ManyArgs(xs), env, guard, tbl) => WppExprPairList(xs, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppExprPairList(
    es: Term<ExprPairList>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppListRes>;

k::equations! {
    for WppExprPairList;
    use crate::syntax::exprs::ExprPairListSyntax::*;
    use WppListResCtor::*;
    use TaintListCtor::*;
    wee_cons: (EpCons(h, t), env, guard, tbl) =>
        ConsWppTaint(WppExpr(h, env, guard, tbl), WppExprPairList(t, env, guard, tbl));
    wee_pair: (EpPair(h, last), env, guard, tbl) =>
        ConsWppTaint(
            WppExpr(h, env, guard, tbl),
            ConsWppTaint(WppExpr(last, env, guard, tbl), WlOk(TlNil())),
        );
}

#[k::function(total, internal)]
pub fn WppTupleArgPairList(
    es: Term<TupleArgPairList>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppListRes>;

k::equations! {
    for WppTupleArgPairList;
    use crate::syntax::exprs::TupleArgPairListSyntax::*;
    use WppListResCtor::*;
    use TaintListCtor::*;
    wtae_cons: (TapCons(h, t), env, guard, tbl) =>
        ConsWppTaint(WppOneTupleArg(h, env, guard, tbl), WppTupleArgPairList(t, env, guard, tbl));
    wtae_pair: (TapPair(h, last), env, guard, tbl) =>
        ConsWppTaint(
            WppOneTupleArg(h, env, guard, tbl),
            ConsWppTaint(WppOneTupleArg(last, env, guard, tbl), WlOk(TlNil())),
        );
}

#[k::function(total, internal)]
pub fn WppOneTupleArg(
    a: Term<TupleArg>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppOneTupleArg;
    use crate::syntax::exprs::TupleArgSyntax::*;
    wota_sp: (SpreadArg(e), env, guard, tbl) => WppExpr(e, env, guard, tbl);
    #[k::equation(owise)]
    wota_ex: (e, env, guard, tbl) => WppExpr(e, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppStructArgElems(
    es: Term<StructArgElems>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppListRes>;

k::equations! {
    for WppStructArgElems;
    use crate::syntax::exprs::StructArgElemsSyntax::*;
    use WppListResCtor::*;
    use TaintListCtor::*;
    wsae_cons: (Cons(h, t), env, guard, tbl) =>
        ConsWppTaint(WppOneStructArg(h, env, guard, tbl), WppStructArgElems(t, env, guard, tbl));
    #[k::equation(owise)]
    wsae_single: (a, env, guard, tbl) =>
        ConsWppTaint(WppOneStructArg(a, env, guard, tbl), WlOk(TlNil()));
}

#[k::function(total, internal)]
pub fn WppOneStructArg(
    a: Term<StructArg>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppOneStructArg;
    use crate::syntax::exprs::StructArgSyntax::*;
    use crate::syntax::exprs::TupleArgSyntax::*;
    wosa_sp: (SpreadArg(e), env, guard, tbl) => WppExpr(e, env, guard, tbl);
    wosa_nm: (SaNamed(_, e), env, guard, tbl) => WppExpr(e, env, guard, tbl);
    #[k::equation(owise)]
    wosa_pos: (e, env, guard, tbl) => WppExpr(e, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn ConsWppTaint(h: Term<WppExprRes>, t: Term<WppListRes>) -> Term<WppListRes>;

k::equations! {
    for ConsWppTaint;
    use WppExprResCtor::*;
    use WppListResCtor::*;
    use TaintListCtor::*;
    cwt_eh: (WeErr(msg), _) => WlErr(msg);
    cwt_et: (WeOk(_), WlErr(msg)) => WlErr(msg);
    cwt_ok: (WeOk(ht), WlOk(tt)) => WlOk(TlCons(ht, tt));
}

#[k::function(total, internal)]
pub fn WppFoldList(res: Term<WppListRes>) -> Term<WppExprRes>;

k::equations! {
    for WppFoldList;
    use WppListResCtor::*;
    use WppExprResCtor::*;
    wfl_err: WlErr(msg) => WeErr(msg);
    wfl_ok: WlOk(ts) => WeOk(FoldTaintList(ts));
}

#[k::function(total, internal)]
pub fn WppMapExpr(
    fun: Term<FunExpr>,
    vecs: Term<WppListRes>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppMapExpr;
    use WppListResCtor::*;
    use WppExprResCtor::*;
    wme_err: (_, WlErr(msg), _, _, _) => WeErr(msg);
    wme_ok: (fun, WlOk(ts), env, guard, tbl) => WppFunCall(fun, ts, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppFoldExpr(
    fun: Term<FunExpr>,
    init: Term<WppExprRes>,
    vecs: Term<WppListRes>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppFoldExpr;
    use WppExprResCtor::*;
    use WppListResCtor::*;
    use TaintListCtor::*;
    wfold_ei: (_, WeErr(msg), _, _, _, _) => WeErr(msg);
    wfold_ev: (_, WeOk(_), WlErr(msg), _, _, _) => WeErr(msg);
    wfold_ok: (fun, WeOk(it), WlOk(ts), env, guard, tbl) =>
        WppFoldFixpoint(
            fun,
            it,
            WppFunCall(fun, TlCons(it, ts), env, guard, tbl),
            ts,
            env,
            guard,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn WppFoldFixpoint(
    fun: Term<FunExpr>,
    it: Term<TaintLevel>,
    step1: Term<WppExprRes>,
    ts: Term<TaintList>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppFoldFixpoint;
    use WppExprResCtor::*;
    use TaintListCtor::*;
    wff_err: (_, _, WeErr(msg), _, _, _, _) => WeErr(msg);
    wff_ok: (fun, it, WeOk(r1), ts, env, guard, tbl) =>
        WppBin(
            WeOk(MergeTaint(it, r1)),
            WppFunCall(fun, TlCons(MergeTaint(it, r1), ts), env, guard, tbl),
        );
}

#[k::function(total, internal)]
pub fn WppFunCall(
    fun: Term<FunExpr>,
    ts: Term<TaintList>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppFunCall;
    use crate::syntax::exprs::FunExprSyntax::*;
    use WppListResCtor::*;
    wfc_ref: (FnRef(id), ts, _, guard, tbl) => WppCall(IdToStr(id), WlOk(ts), guard, tbl);
    wfc_gref: (FnGenericRef(id, _), ts, _, guard, tbl) => WppCall(IdToStr(id), WlOk(ts), guard, tbl);
    wfc_ae: (FnArrowExpr(ps, body), ts, env, guard, tbl) =>
        WppExpr(body, ZipArrowParamsTaints(ps, ts, env), guard, tbl);
    wfc_ate: (FnArrowTypedExpr(ps, _, body), ts, env, guard, tbl) =>
        WppExpr(body, ZipArrowParamsTaints(ps, ts, env), guard, tbl);
    wfc_ab: (FnArrowBlock(ps, body), ts, env, guard, tbl) =>
        WppStmtToExpr(WppBlock(body, ZipArrowParamsTaints(ps, ts, env), guard, tbl));
    wfc_atb: (FnArrowTypedBlock(ps, _, body), ts, env, guard, tbl) =>
        WppStmtToExpr(WppBlock(body, ZipArrowParamsTaints(ps, ts, env), guard, tbl));
}

#[k::function(total, internal)]
pub fn WppLedgerMethodCall(
    base: Term<WppExprRes>,
    method: Term<String>,
    args: Term<WppListRes>,
    guard: Term<TaintLevel>,
) -> Term<WppExprRes>;

k::equations! {
    for WppLedgerMethodCall;
    use WppExprResCtor::*;
    use WppListResCtor::*;
    wlmc_eb: (WeErr(msg), _, _, _) => WeErr(msg);
    wlmc_ea: (WeOk(_), _, WlErr(msg), _) => WeErr(msg);
    wlmc_ok: (WeOk(_), m, WlOk(ts), guard) => WppLedgerMethodCheck(m, ts, guard);
}

#[k::function(total, internal)]
pub fn WppLedgerMethodCheck(
    m: Term<String>,
    ts: Term<TaintList>,
    guard: Term<TaintLevel>,
) -> Term<WppExprRes> {
    if IsTainted(guard) {
        WppExprResCtor::WeErr("ledger operation guarded by undisclosed condition")
    } else if m.eq::<String>("claimContractCall") {
        // 3rd argument (`comm`, index 2) has `(discloses nothing)`.
        if AnyTaintedSkipIdx(ts, 0, 2) {
            WppExprResCtor::WeErr("undisclosed data flowing into ledger operation")
        } else {
            WppExprResCtor::WeOk(TaintLevelCtor::TClean())
        }
    } else if AnyTaintedInList(ts) {
        WppExprResCtor::WeErr("undisclosed data flowing into ledger operation")
    } else {
        WppExprResCtor::WeOk(TaintLevelCtor::TClean())
    }
}

#[k::function(total, internal)]
pub fn WppCall(
    name: Term<String>,
    args: Term<WppListRes>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppCall;
    use WppListResCtor::*;
    use WppExprResCtor::*;
    use DeclTableCtor::*;

    wcall_err: (_, WlErr(msg), _, _) => WeErr(msg);
    wcall_ok: (name, WlOk(ts), guard, Decls(td, m, l, c, w, cirs, std)) =>
        WppCallFound(
            LookupCircuit(name, cirs),
            LookupWitness(name, w),
            ts,
            guard,
            Decls(td, m, l, c, w, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn WppCallFound(
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    ts: Term<TaintList>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppExprRes>;

k::equations! {
    for WppCallFound;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use WppExprResCtor::*;
    use TaintLevelCtor::*;

    wcf_wit: (NoCir(), SomeWit(_, _, _, _), _, _, _) => WeOk(TWitness());
    wcf_cir: (SomeCir(_, _, _, ps, _, body, _), _, ts, guard, tbl) =>
        WppStmtToExpr(WppBlock(body, ZipParamGroupTaints(ps, ts), guard, tbl));
    #[k::equation(owise)]
    wcf_std: (_, _, ts, _, _) => WeOk(FoldTaintList(ts));
}

#[k::function(total, internal)]
pub fn WppStmtToExpr(res: Term<WppStmtRes>) -> Term<WppExprRes>;

k::equations! {
    for WppStmtToExpr;
    use WppStmtResCtor::*;
    use WppExprResCtor::*;
    wste_err: WsErr(msg) => WeErr(msg);
    wste_ok: WsOk(_, rt) => WeOk(rt);
}
