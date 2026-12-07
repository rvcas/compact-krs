//! Witness Protection Pass (WPP) for Midnight Compact (M2.1).
//!
//! Tracks private data taint across a 3-level lattice (`#tClean` < `#tParam` < `#tWitness`):
//! - Exported circuit parameters enter with `#tParam`.
//! - `witness` function calls return `#tWitness`.
//! - `disclose(e)` checks `e` for nested leaks and returns `#tClean`.
//! - Ledger operations reject any tainted argument (`!= #tClean`) OR tainted control guard (`!= #tClean`).
//! - Exported circuit return values reject `#tWitness` (while allowing `#tParam`, matching upstream Compact).

use k::builtin::string::String;
use k::builtin::Bool;
use k::{KResult, Term};

use crate::semantics::check::{
    CircuitEnv, CircuitEnvCtor, DeclTable, DeclTableCtor, LookupCircuit, LookupWitness,
    OptCircuit, OptCircuitCtor, OptWitness, OptWitnessCtor, ParamSigList, ParamSigListCtor,
    ThenCheckErr,
};
use crate::semantics::values::{ErrOrOk, ErrOrOkCtor, IdToStr};
use crate::syntax::exprs::{ArgGroup, CompactExpr, ExprElems};
use crate::syntax::stmts::{CompactBlock, CompactStmt, StmtSeq};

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
// Taint lattice operations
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
pub fn BindParamTaints(ps: Term<ParamSigList>, lvl: Term<TaintLevel>) -> Term<TaintEnv>;

k::equations! {
    for BindParamTaints;
    use ParamSigListCtor::*;
    use TaintEnvCtor::*;
    bpt_nil: (PsNil(), _) => TnvNil();
    bpt_cons: (PsCons(n, _, t), lvl) => TnvCons(n, lvl, BindParamTaints(t, lvl));
}

#[k::function(total, internal)]
pub fn ZipParamTaints(ps: Term<ParamSigList>, ts: Term<TaintList>) -> Term<TaintEnv>;

k::equations! {
    for ZipParamTaints;
    use ParamSigListCtor::*;
    use TaintListCtor::*;
    use TaintEnvCtor::*;
    zpt_nil: (PsNil(), _) => TnvNil();
    zpt_cons: (PsCons(n, _, pt), TlCons(h, tt)) => TnvCons(n, h, ZipParamTaints(pt, tt));
    #[k::equation(owise)]
    zpt_other: (_, _) => TnvNil();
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
    cwa_go: Decls(l, w, c) => CheckWppCircuits(c, Decls(l, w, c));
}

#[k::function(total, internal)]
pub fn CheckWppCircuits(cirs: Term<CircuitEnv>, tbl: Term<DeclTable>) -> Term<ErrOrOk>;

k::equations! {
    for CheckWppCircuits;
    use CircuitEnvCtor::*;
    use ErrOrOkCtor::*;
    use TaintLevelCtor::*;
    cwc_nil: (CirNil(), _) => OkUnit();
    cwc_exp: (CirCons(_, true, _, params, _, body, rest), tbl) =>
        ThenCheckErr(
            FinishExportedWpp(WppBlock(body, BindParamTaints(params, TParam()), TClean(), tbl)),
            CheckWppCircuits(rest, tbl),
        );
    cwc_priv: (CirCons(_, false, _, _, _, _, rest), tbl) => CheckWppCircuits(rest, tbl);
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

    ws_ci: (ConstInfer(name, init), env, guard, tbl) =>
        WppConst(IdToStr(name), WppExpr(init, env, guard, tbl), env);
    ws_ct: (ConstTyped(name, _, init), env, guard, tbl) =>
        WppConst(IdToStr(name), WppExpr(init, env, guard, tbl), env);
    ws_ru: (ReturnUnit(), env, _, _) => WsOk(env, TClean());
    ws_rv: (ReturnVal(e), env, guard, tbl) =>
        WppReturn(WppExpr(e, env, guard, tbl), env, guard);
    ws_as: (AssignStmt(_, rhs), env, guard, tbl) =>
        WppLedgerWrite(WppExpr(rhs, env, guard, tbl), env, guard);
    ws_aa: (AddAssignStmt(_, rhs), env, guard, tbl) =>
        WppLedgerWrite(WppExpr(rhs, env, guard, tbl), env, guard);
    ws_sa: (SubAssignStmt(_, rhs), env, guard, tbl) =>
        WppLedgerWrite(WppExpr(rhs, env, guard, tbl), env, guard);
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
    name: Term<String>,
    init: Term<WppExprRes>,
    env: Term<TaintEnv>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppConst;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    use TaintEnvCtor::*;
    use TaintLevelCtor::*;
    wc_err: (_, WeErr(msg), _) => WsErr(msg);
    wc_ok: (name, WeOk(t), env) => WsOk(TnvCons(name, t, env), TClean());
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
pub fn WppLedgerWrite(
    rhs: Term<WppExprRes>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
) -> Term<WppStmtRes>;

k::equations! {
    for WppLedgerWrite;
    use WppExprResCtor::*;
    use WppStmtResCtor::*;
    wlw_err: (WeErr(msg), _, _) => WsErr(msg);
    wlw_ok: (WeOk(t), env, guard) => CheckLedgerLeak(t, guard, env);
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
    we_def: (DefaultExpr(_), _, _, _) => WeOk(TClean());
    we_var: (VarRef(id), env, _, _) => WeOk(LookupTaint(IdToStr(id), env));
    we_disclose: (DiscloseExpr(x), env, guard, tbl) =>
        WppClearTaint(WppExpr(x, env, guard, tbl));
    we_assert: (AssertExpr(c, _), env, guard, tbl) =>
        WppClearTaint(WppExpr(c, env, guard, tbl));
    we_not: (Not(x), env, guard, tbl) => WppExpr(x, env, guard, tbl);
    we_neg: (Neg(x), env, guard, tbl) => WppExpr(x, env, guard, tbl);
    we_cast: (Cast(x, _), env, guard, tbl) => WppExpr(x, env, guard, tbl);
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
    we_tup: (TupleLit(es), env, guard, tbl) =>
        WppFoldList(WppExprElems(es, env, guard, tbl));
    we_call: (Call(id, args), env, guard, tbl) =>
        WppCall(IdToStr(id), WppExprList(args, env, guard, tbl), guard, tbl);
    we_meth: (MethodCall(_, _, args), env, guard, tbl) =>
        WppLedgerMethod(WppExprList(args, env, guard, tbl), guard);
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
    wel_nonempty: (Args(xs), env, guard, tbl) => WppExprElems(xs, env, guard, tbl);
}

#[k::function(total, internal)]
pub fn WppExprElems(
    es: Term<ExprElems>,
    env: Term<TaintEnv>,
    guard: Term<TaintLevel>,
    tbl: Term<DeclTable>,
) -> Term<WppListRes>;

k::equations! {
    for WppExprElems;
    use crate::syntax::exprs::ExprElemsSyntax::*;
    use WppListResCtor::*;
    use TaintListCtor::*;
    wee_cons: (Cons(h, t), env, guard, tbl) =>
        ConsWppTaint(WppExpr(h, env, guard, tbl), WppExprElems(t, env, guard, tbl));
    #[k::equation(owise)]
    wee_single: (e, env, guard, tbl) => ConsWppTaint(WppExpr(e, env, guard, tbl), WlOk(TlNil()));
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
pub fn WppLedgerMethod(args: Term<WppListRes>, guard: Term<TaintLevel>) -> Term<WppExprRes>;

k::equations! {
    for WppLedgerMethod;
    use WppListResCtor::*;
    use WppExprResCtor::*;
    wlm_err: (WlErr(msg), _) => WeErr(msg);
    wlm_ok: (WlOk(ts), guard) => WppLedgerMethodCheck(ts, guard);
}

#[k::function(total, internal)]
pub fn WppLedgerMethodCheck(ts: Term<TaintList>, guard: Term<TaintLevel>) -> Term<WppExprRes> {
    if IsTainted(guard) {
        WppExprResCtor::WeErr("ledger operation guarded by undisclosed condition")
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
    wcall_ok: (name, WlOk(ts), guard, Decls(l, w, c)) =>
        WppCallFound(LookupCircuit(name, c), LookupWitness(name, w), ts, guard, Decls(l, w, c));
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

    wcf_wit: (NoCir(), SomeWit(_, _), _, _, _) => WeOk(TWitness());
    wcf_cir: (SomeCir(_, _, params, _, body), _, ts, guard, tbl) =>
        WppStmtToExpr(WppBlock(body, ZipParamTaints(params, ts), guard, tbl));
    #[k::equation(owise)]
    wcf_none: (_, _, _, _, _) => WeOk(TClean());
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
