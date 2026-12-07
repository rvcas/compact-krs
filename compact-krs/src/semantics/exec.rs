//! Operational execution semantics for Midnight Compact (M2.1 `.compact-test`).
//!
//! Executes an exported entry circuit on typed test arguments and an ordered witness event
//! queue, with short-circuiting control flow (`if`, `&&`, `||`, `?:`), BLS12-381 `Fr`
//! field arithmetic, exact `Uint` range/underflow checks, runtime `as` casts, `assert`,
//! `disclose`, `default<T>`, tuple/vector indexing, helper circuit calls, and simple
//! in-memory ledger state (`Cell` / `Counter`).

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::check::{
    DeclTable, DeclTableCtor, LedgerEnv, LedgerEnvCtor, LookupCircuit, LookupLedger,
    LookupWitness, OptCircuit, OptCircuitCtor, OptType, OptTypeCtor, OptWitness, OptWitnessCtor,
    ParamSigList, ParamSigListCtor,
};
use crate::semantics::values::{
    CIntList, CIntListCtor, CType, CTypeCtor, CTypeList, CTypeListCtor, CVal, CValCtor, CValList,
    CValListCtor, DefaultVal, EvalCast, FrAdd, FrMod, FrMul, FrNeg, FrPrime, FrSub, IdToStr,
    IntListGet, IntListLen, ParseNat, ParseStrBytes, ResolveValueType, TypeOrErr, TypeOrErrCtor,
    ValEq, ValListGet, ValListLen, ValListOrErr, ValListOrErrCtor, ValOrErr, ValOrErrCtor,
};
use crate::syntax::envelope::{
    TestArgGroup, TestByteElems, TestVal, TestValElems, WitnessEventElems,
    WitnessEventSyntaxSort, WitnessGroup,
};
use crate::syntax::exprs::{ArgGroup, CompactExpr, ExprElems};
use crate::syntax::stmts::{CompactBlock, CompactStmt, StmtSeq};

k::sorts! {
    ValEnv: KResult;
    ValEnvOrErr: KResult;
    OptVal: KResult;
    LedgerState: KResult;
    WitnessQueue: KResult;
    WitnessQueueOrErr: KResult;
    IntListOrErr: KResult;

    ExecExprRes: KResult;
    ExecListRes: KResult;
    ExecStmtRes: KResult;
}

#[k::constructors(sort = ValEnv, result = k::KResult, internal)]
pub enum ValEnvCtor {
    #[k::syntax("#venvNil")]
    VEnvNil(),
    #[k::syntax("#venvCons ( {name} , {val} , {tail} )")]
    VEnvCons { name: String, val: CVal, tail: ValEnv },
}

#[k::constructors(sort = ValEnvOrErr, result = k::KResult, internal)]
pub enum ValEnvOrErrCtor {
    #[k::syntax("#okVEnv ( {env} )")]
    OkVEnv { env: ValEnv },
    #[k::syntax("#errVEnv ( {msg} )")]
    ErrVEnv { msg: String },
}

#[k::constructors(sort = OptVal, result = k::KResult, internal)]
pub enum OptValCtor {
    #[k::syntax("#noVal")]
    NoVal(),
    #[k::syntax("#someVal ( {val} )")]
    SomeVal { val: CVal },
}

#[k::constructors(sort = LedgerState, result = k::KResult, internal)]
pub enum LedgerStateCtor {
    #[k::syntax("#lstNil")]
    LstNil(),
    #[k::syntax("#lstCons ( {name} , {val} , {tail} )")]
    LstCons { name: String, val: CVal, tail: LedgerState },
}

#[k::constructors(sort = WitnessQueue, result = k::KResult, internal)]
pub enum WitnessQueueCtor {
    #[k::syntax("#wqNil")]
    WqNil(),
    #[k::syntax("#wqCons ( {name} , {val} , {tail} )")]
    WqCons { name: String, val: CVal, tail: WitnessQueue },
}

#[k::constructors(sort = WitnessQueueOrErr, result = k::KResult, internal)]
pub enum WitnessQueueOrErrCtor {
    #[k::syntax("#okWq ( {wq} )")]
    OkWq { wq: WitnessQueue },
    #[k::syntax("#errWq ( {msg} )")]
    ErrWq { msg: String },
}

#[k::constructors(sort = IntListOrErr, result = k::KResult, internal)]
pub enum IntListOrErrCtor {
    #[k::syntax("#okIntList ( {bs} )")]
    OkIntList { bs: CIntList },
    #[k::syntax("#errIntList ( {msg} )")]
    ErrIntList { msg: String },
}

#[k::constructors(sort = ExecExprRes, result = k::KResult, internal)]
pub enum ExecExprResCtor {
    #[k::syntax("#exOk ( {val} , {lst} , {wq} )")]
    ExOk { val: CVal, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#exErr ( {msg} )")]
    ExErr { msg: String },
}

#[k::constructors(sort = ExecListRes, result = k::KResult, internal)]
pub enum ExecListResCtor {
    #[k::syntax("#exlOk ( {vals} , {lst} , {wq} )")]
    ExlOk { vals: CValList, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#exlErr ( {msg} )")]
    ExlErr { msg: String },
}

#[k::constructors(sort = ExecStmtRes, result = k::KResult, internal)]
pub enum ExecStmtResCtor {
    #[k::syntax("#exsCont ( {env} , {lst} , {wq} )")]
    ExsCont { env: ValEnv, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#exsRet ( {val} , {lst} , {wq} )")]
    ExsRet { val: CVal, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#exsErr ( {msg} )")]
    ExsErr { msg: String },
}

// ============================================================================
// Runtime environment & ledger state helpers
// ============================================================================

#[k::function(total, internal)]
pub fn LookupValEnv(name: Term<String>, env: Term<ValEnv>) -> Term<OptVal>;

k::equations! {
    for LookupValEnv;
    use ValEnvCtor::*;
    use OptValCtor::*;
    lve_nil: (_, VEnvNil()) => NoVal();
    lve_cons: (n, VEnvCons(k, v, t)) => LookupValEnvStep(n, k, v, t);
}

#[k::function(total, internal)]
pub fn LookupValEnvStep(
    n: Term<String>,
    k: Term<String>,
    v: Term<CVal>,
    t: Term<ValEnv>,
) -> Term<OptVal> {
    if n.eq::<String>(k) {
        OptValCtor::SomeVal(v)
    } else {
        LookupValEnv(n, t)
    }
}

#[k::function(total, internal)]
pub fn InitLedgerState(leds: Term<LedgerEnv>) -> Term<LedgerState>;

k::equations! {
    for InitLedgerState;
    use LedgerEnvCtor::*;
    use LedgerStateCtor::*;
    ils_nil: LedNil() => LstNil();
    ils_cons: LedCons(n, ty, t) => LstCons(n, DefaultVal(ty), InitLedgerState(t));
}

#[k::function(total, internal)]
pub fn LookupLedgerState(name: Term<String>, lst: Term<LedgerState>) -> Term<OptVal>;

k::equations! {
    for LookupLedgerState;
    use LedgerStateCtor::*;
    use OptValCtor::*;
    lls_nil: (_, LstNil()) => NoVal();
    lls_cons: (n, LstCons(k, v, t)) => LookupLedgerStateStep(n, k, v, t);
}

#[k::function(total, internal)]
pub fn LookupLedgerStateStep(
    n: Term<String>,
    k: Term<String>,
    v: Term<CVal>,
    t: Term<LedgerState>,
) -> Term<OptVal> {
    if n.eq::<String>(k) {
        OptValCtor::SomeVal(v)
    } else {
        LookupLedgerState(n, t)
    }
}

#[k::function(total, internal)]
pub fn SetLedgerState(
    name: Term<String>,
    val: Term<CVal>,
    lst: Term<LedgerState>,
) -> Term<LedgerState>;

k::equations! {
    for SetLedgerState;
    use LedgerStateCtor::*;
    sls_nil: (n, v, LstNil()) => LstCons(n, v, LstNil());
    sls_cons: (n, v, LstCons(k, old, t)) => SetLedgerStateStep(n, v, k, old, t);
}

#[k::function(total, internal)]
pub fn SetLedgerStateStep(
    n: Term<String>,
    v: Term<CVal>,
    k: Term<String>,
    old: Term<CVal>,
    t: Term<LedgerState>,
) -> Term<LedgerState> {
    if n.eq::<String>(k) {
        LedgerStateCtor::LstCons(k, v, t)
    } else {
        LedgerStateCtor::LstCons(k, old, SetLedgerState(n, v, t))
    }
}

// ============================================================================
// Coercion of runtime values to expected Compact types
// ============================================================================

#[k::function(total, internal)]
pub fn CoerceVal(val: Term<CVal>, ty: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for CoerceVal;
    use CValCtor::*;
    use CTypeCtor::*;
    use ValOrErrCtor::*;

    cv_f_f: (VField(x), TField()) => OkVal(VField(x));
    cv_u_f: (VUint(x), TField()) => OkVal(VField(FrMod(x)));
    cv_u_u: (VUint(x), TUint(m)) => CoerceUintRange(x, m);
    cv_b_b: (VBool(b), TBool()) => OkVal(VBool(b));
    cv_bs_bs: (VBytes(bs), TBytes(n)) => CoerceBytesLen(bs, n);
    cv_tup_tup: (VTuple(vs), TTuple(ts)) => WrapCoercedList(CoerceValListTuple(vs, ts));
    cv_tup_vec: (VTuple(vs), TVector(n, e)) => CoerceValListVec(vs, n, e);
    #[k::equation(owise)]
    cv_err: (_, _) => ErrVal("runtime value type mismatch");
}

#[k::function(total, internal)]
pub fn CoerceUintRange(x: Term<Int>, max_val: Term<Int>) -> Term<ValOrErr> {
    if x >= 0 && x <= max_val {
        ValOrErrCtor::OkVal(CValCtor::VUint(x))
    } else {
        ValOrErrCtor::ErrVal("Uint value out of range")
    }
}

#[k::function(total, internal)]
pub fn CoerceBytesLen(bs: Term<CIntList>, n: Term<Int>) -> Term<ValOrErr> {
    if IntListLen(bs) == n {
        ValOrErrCtor::OkVal(CValCtor::VBytes(bs))
    } else {
        ValOrErrCtor::ErrVal("Bytes length mismatch")
    }
}

#[k::function(total, internal)]
pub fn WrapCoercedList(res: Term<ValListOrErr>) -> Term<ValOrErr>;

k::equations! {
    for WrapCoercedList;
    use ValListOrErrCtor::*;
    use ValOrErrCtor::*;
    use CValCtor::*;
    wcl_err: ErrValList(msg) => ErrVal(msg);
    wcl_ok: OkValList(vs) => OkVal(VTuple(vs));
}

#[k::function(total, internal)]
pub fn CoerceValListTuple(vs: Term<CValList>, ts: Term<CTypeList>) -> Term<ValListOrErr>;

k::equations! {
    for CoerceValListTuple;
    use CValListCtor::*;
    use CTypeListCtor::*;
    use ValListOrErrCtor::*;
    cvlt_nil: (ValNil(), TyNil()) => OkValList(ValNil());
    cvlt_cons: (ValCons(h, vt), TyCons(ty, tt)) =>
        crate::semantics::values::ConsValOrErr(CoerceVal(h, ty), CoerceValListTuple(vt, tt));
    #[k::equation(owise)]
    cvlt_err: (_, _) => ErrValList("tuple length mismatch");
}

#[k::function(total, internal)]
pub fn CoerceValListVec(vs: Term<CValList>, n: Term<Int>, e: Term<CType>) -> Term<ValOrErr> {
    if ValListLen(vs) != n {
        ValOrErrCtor::ErrVal("vector length mismatch")
    } else {
        WrapCoercedList(CoerceValListUniform(vs, e))
    }
}

#[k::function(total, internal)]
pub fn CoerceValListUniform(vs: Term<CValList>, e: Term<CType>) -> Term<ValListOrErr>;

k::equations! {
    for CoerceValListUniform;
    use CValListCtor::*;
    use ValListOrErrCtor::*;
    cvlu_nil: (ValNil(), _) => OkValList(ValNil());
    cvlu_cons: (ValCons(h, t), e) =>
        crate::semantics::values::ConsValOrErr(CoerceVal(h, e), CoerceValListUniform(t, e));
}

// ============================================================================
// Converting `.compact-test` `TestVal` & `WitnessEventList` into runtime values
// ============================================================================

#[k::function(total, internal)]
pub fn ConvertTestVal(tv: Term<TestVal>, ty: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for ConvertTestVal;
    use crate::syntax::envelope::TestValSyntax::*;
    use CTypeCtor::*;
    use CValCtor::*;
    use ValOrErrCtor::*;

    ctv_true: (true, TBool()) => OkVal(VBool(true));
    ctv_false: (false, TBool()) => OkVal(VBool(false));
    ctv_nat_f: (TvNat(n), TField()) => CheckFieldVal(ParseNat(n), false);
    ctv_neg_f: (TvNegNat(n), TField()) => CheckFieldVal(ParseNat(n), true);
    ctv_nat_u: (TvNat(n), TUint(m)) => CoerceUintRange(ParseNat(n), m);
    ctv_bytes_empty: (TvEmptyBytes(), TBytes(len)) => CoerceBytesLen(CIntListCtor::IntNil(), len);
    ctv_bytes: (TvBytes(bl), TBytes(len)) => FinishTestBytes(EvalTestByteElems(bl), len);
    ctv_str: (TvStr(s), TBytes(len)) => CoerceBytesLen(ParseStrBytes(s), len);
    ctv_tup_empty_tup: (TvEmptyTuple(), TTuple(CTypeListCtor::TyNil())) =>
        OkVal(VTuple(CValListCtor::ValNil()));
    ctv_tup_empty_vec: (TvEmptyTuple(), TVector(n, _)) =>
        CheckTestVecLen(CValListCtor::ValNil(), n);
    ctv_tup_tup: (TvTuple(es), TTuple(CTypeListCtor::TyCons(ty, tt))) =>
        WrapCoercedList(ConvertTestValElemsTuple(es, ty, tt));
    ctv_tup_vec: (TvTuple(es), TVector(n, e)) =>
        FinishTestVec(ConvertTestValElemsUniform(es, e), n);
    #[k::equation(owise)]
    ctv_err: (_, _) => ErrVal("test input value does not match parameter type");
}

#[k::function(total, internal)]
pub fn CheckFieldVal(v: Term<Int>, neg: Term<Bool>) -> Term<ValOrErr> {
    if v < 0 || v >= FrPrime() {
        ValOrErrCtor::ErrVal("Field input exceeds BLS12-381 Fr modulus")
    } else if neg {
        ValOrErrCtor::OkVal(CValCtor::VField(FrNeg(v)))
    } else {
        ValOrErrCtor::OkVal(CValCtor::VField(v))
    }
}

#[k::function(total, internal)]
pub fn FinishTestBytes(res: Term<IntListOrErr>, expected_len: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for FinishTestBytes;
    use IntListOrErrCtor::*;
    use ValOrErrCtor::*;
    ftb_err: (ErrIntList(msg), _) => ErrVal(msg);
    ftb_ok: (OkIntList(bs), len) => CoerceBytesLen(bs, len);
}

#[k::function(total, internal)]
pub fn EvalTestByteElems(es: Term<TestByteElems>) -> Term<IntListOrErr>;

k::equations! {
    for EvalTestByteElems;
    use crate::syntax::envelope::TestByteElemsSyntax::*;
    use IntListOrErrCtor::*;
    use CIntListCtor::*;
    etbe_cons: Cons(h, t) => ConsTestByte(ParseNat(h), EvalTestByteElems(t));
    #[k::equation(owise)]
    etbe_single: n => ConsTestByte(ParseNat(n), OkIntList(IntNil()));
}

#[k::function(total, internal)]
pub fn ConsTestByte(b: Term<Int>, rest: Term<IntListOrErr>) -> Term<IntListOrErr>;

k::equations! {
    for ConsTestByte;
    use IntListOrErrCtor::*;
    ctb_err: (_, ErrIntList(msg)) => ErrIntList(msg);
    ctb_ok: (b, OkIntList(bs)) => CheckTestByte(b, bs);
}

#[k::function(total, internal)]
pub fn CheckTestByte(b: Term<Int>, bs: Term<CIntList>) -> Term<IntListOrErr> {
    if b >= 0 && b <= 255 {
        IntListOrErrCtor::OkIntList(CIntListCtor::IntCons(b, bs))
    } else {
        IntListOrErrCtor::ErrIntList("byte literal out of 0..255 range")
    }
}

#[k::function(total, internal)]
pub fn ConvertTestValElemsTuple(
    xs: Term<TestValElems>,
    ty: Term<CType>,
    tt: Term<CTypeList>,
) -> Term<ValListOrErr>;

k::equations! {
    for ConvertTestValElemsTuple;
    use crate::syntax::envelope::TestValElemsSyntax::*;
    use CTypeListCtor::*;
    use CValListCtor::*;
    use ValListOrErrCtor::*;

    ctvet_cc: (Cons(h, rest), ty, TyCons(ty2, tt2)) =>
        crate::semantics::values::ConsValOrErr(
            ConvertTestVal(h, ty),
            ConvertTestValElemsTuple(rest, ty2, tt2),
        );
    ctvet_cn: (Cons(_, _), _, TyNil()) => ErrValList("too many tuple test values");
    #[k::equation(owise)]
    ctvet_single: (v, ty, tt) => ConvertTestValLastTuple(v, ty, tt);
}

#[k::function(total, internal)]
pub fn ConvertTestValLastTuple(
    v: Term<TestVal>,
    ty: Term<CType>,
    tt: Term<CTypeList>,
) -> Term<ValListOrErr>;

k::equations! {
    for ConvertTestValLastTuple;
    use CTypeListCtor::*;
    use CValListCtor::*;
    use ValListOrErrCtor::*;
    ctvlast_ok: (v, ty, TyNil()) =>
        crate::semantics::values::ConsValOrErr(ConvertTestVal(v, ty), OkValList(ValNil()));
    #[k::equation(owise)]
    ctvlast_few: (_, _, _) => ErrValList("too few tuple test values");
}

#[k::function(total, internal)]
pub fn FinishTestVec(res: Term<ValListOrErr>, n: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for FinishTestVec;
    use ValListOrErrCtor::*;
    use ValOrErrCtor::*;
    ftv_err: (ErrValList(msg), _) => ErrVal(msg);
    ftv_ok: (OkValList(vs), n) => CheckTestVecLen(vs, n);
}

#[k::function(total, internal)]
pub fn CheckTestVecLen(vs: Term<CValList>, n: Term<Int>) -> Term<ValOrErr> {
    if ValListLen(vs) == n {
        ValOrErrCtor::OkVal(CValCtor::VTuple(vs))
    } else {
        ValOrErrCtor::ErrVal("vector test value length mismatch")
    }
}

#[k::function(total, internal)]
pub fn ConvertTestValElemsUniform(
    xs: Term<TestValElems>,
    elem_ty: Term<CType>,
) -> Term<ValListOrErr>;

k::equations! {
    for ConvertTestValElemsUniform;
    use crate::syntax::envelope::TestValElemsSyntax::*;
    use CValListCtor::*;
    use ValListOrErrCtor::*;
    ctveu_cons: (Cons(h, t), e) =>
        crate::semantics::values::ConsValOrErr(
            ConvertTestVal(h, e),
            ConvertTestValElemsUniform(t, e),
        );
    #[k::equation(owise)]
    ctveu_single: (v, e) =>
        crate::semantics::values::ConsValOrErr(ConvertTestVal(v, e), OkValList(ValNil()));
}

/// Bind `.compact-test` arguments to circuit parameters.
#[k::function(total, internal)]
pub fn BindTestArgs(args: Term<TestArgGroup>, params: Term<ParamSigList>) -> Term<ValEnvOrErr>;

k::equations! {
    for BindTestArgs;
    use crate::syntax::envelope::TestArgGroupSyntax::*;
    use ParamSigListCtor::*;
    use ValEnvCtor::*;
    use ValEnvOrErrCtor::*;

    bta_empty: (EmptyTestArgs(), PsNil()) => OkVEnv(VEnvNil());
    bta_nonempty: (TestArgs(xs), PsCons(pn, pty, pt)) => BindTestArgElems(xs, pn, pty, pt);
    #[k::equation(owise)]
    bta_arity: (_, _) => ErrVEnv("entry circuit argument count mismatch");
}

#[k::function(total, internal)]
pub fn BindTestArgElems(
    xs: Term<TestValElems>,
    pn: Term<String>,
    pty: Term<CType>,
    pt: Term<ParamSigList>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindTestArgElems;
    use crate::syntax::envelope::TestValElemsSyntax::*;
    use ParamSigListCtor::*;
    use ValEnvOrErrCtor::*;

    btae_cc: (Cons(h, rest), pn, pty, PsCons(pn2, pty2, pt2)) =>
        ConsVEnvOrErr(pn, ConvertTestVal(h, pty), BindTestArgElems(rest, pn2, pty2, pt2));
    btae_cn: (Cons(_, _), _, _, PsNil()) => ErrVEnv("too many entry arguments");
    #[k::equation(owise)]
    btae_single: (v, pn, pty, pt) => BindTestArgLast(v, pn, pty, pt);
}

#[k::function(total, internal)]
pub fn BindTestArgLast(
    v: Term<TestVal>,
    pn: Term<String>,
    pty: Term<CType>,
    pt: Term<ParamSigList>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindTestArgLast;
    use ParamSigListCtor::*;
    use ValEnvCtor::*;
    use ValEnvOrErrCtor::*;
    btal_ok: (v, pn, pty, PsNil()) =>
        ConsVEnvOrErr(pn, ConvertTestVal(v, pty), OkVEnv(VEnvNil()));
    #[k::equation(owise)]
    btal_few: (_, _, _, _) => ErrVEnv("too few entry arguments");
}

#[k::function(total, internal)]
pub fn ConsVEnvOrErr(
    name: Term<String>,
    val: Term<ValOrErr>,
    rest: Term<ValEnvOrErr>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for ConsVEnvOrErr;
    use ValOrErrCtor::*;
    use ValEnvOrErrCtor::*;
    use ValEnvCtor::*;
    cve_ev: (_, ErrVal(msg), _) => ErrVEnv(msg);
    cve_er: (_, OkVal(_), ErrVEnv(msg)) => ErrVEnv(msg);
    cve_ok: (name, OkVal(v), OkVEnv(env)) => OkVEnv(VEnvCons(name, v, env));
}

/// Build the typed `WitnessQueue` from `@witnesses [ ... ]`.
#[k::function(total, internal)]
pub fn BuildWitnessQueue(
    wl: Term<WitnessGroup>,
    tbl: Term<DeclTable>,
) -> Term<WitnessQueueOrErr>;

k::equations! {
    for BuildWitnessQueue;
    use crate::syntax::envelope::WitnessGroupSyntax::*;
    use WitnessQueueCtor::*;
    use WitnessQueueOrErrCtor::*;
    bwq_empty: (EmptyWits(), _) => OkWq(WqNil());
    bwq_nonempty: (Wits(es), tbl) => BuildWitnessQueueElems(es, tbl);
}

#[k::function(total, internal)]
pub fn BuildWitnessQueueElems(
    es: Term<WitnessEventElems>,
    tbl: Term<DeclTable>,
) -> Term<WitnessQueueOrErr>;

k::equations! {
    for BuildWitnessQueueElems;
    use crate::syntax::envelope::WitnessEventElemsSyntax::*;
    use WitnessQueueCtor::*;
    use WitnessQueueOrErrCtor::*;
    bwqe_cons: (Cons(h, t), tbl) =>
        ConsWitnessEvent(h, tbl, BuildWitnessQueueElems(t, tbl));
    #[k::equation(owise)]
    bwqe_single: (ev, tbl) => ConsWitnessEvent(ev, tbl, OkWq(WqNil()));
}

#[k::function(total, internal)]
pub fn ConsWitnessEvent(
    ev: Term<WitnessEventSyntaxSort>,
    tbl: Term<DeclTable>,
    rest: Term<WitnessQueueOrErr>,
) -> Term<WitnessQueueOrErr>;

k::equations! {
    for ConsWitnessEvent;
    use crate::syntax::envelope::WitnessEventSyntax::*;
    use DeclTableCtor::*;
    use WitnessQueueOrErrCtor::*;
    cwe_err: (_, _, ErrWq(msg)) => ErrWq(msg);
    cwe_ok: (WitnessBind(id, tv), Decls(_, wits, _), OkWq(tail)) =>
        ConsWitnessEventLookup(IdToStr(id), LookupWitness(IdToStr(id), wits), tv, tail);
}

#[k::function(total, internal)]
pub fn ConsWitnessEventLookup(
    name: Term<String>,
    found: Term<OptWitness>,
    tv: Term<TestVal>,
    tail: Term<WitnessQueue>,
) -> Term<WitnessQueueOrErr>;

k::equations! {
    for ConsWitnessEventLookup;
    use OptWitnessCtor::*;
    use WitnessQueueOrErrCtor::*;
    cwel_none: (_, NoWit(), _, _) => ErrWq("unknown witness in @witnesses");
    cwel_some: (name, SomeWit(_, ret_ty), tv, tail) =>
        ConsWitnessEventVal(name, ConvertTestVal(tv, ret_ty), tail);
}

#[k::function(total, internal)]
pub fn ConsWitnessEventVal(
    name: Term<String>,
    val: Term<ValOrErr>,
    tail: Term<WitnessQueue>,
) -> Term<WitnessQueueOrErr>;

k::equations! {
    for ConsWitnessEventVal;
    use ValOrErrCtor::*;
    use WitnessQueueCtor::*;
    use WitnessQueueOrErrCtor::*;
    cwev_err: (_, ErrVal(msg), _) => ErrWq(msg);
    cwev_ok: (name, OkVal(v), tail) => OkWq(WqCons(name, v, tail));
}

// ============================================================================
// Entry point execution
// ============================================================================

#[k::function(total, internal)]
pub fn ExecEntry(
    entry: Term<String>,
    args: Term<TestArgGroup>,
    wits: Term<WitnessGroup>,
    tbl: Term<DeclTable>,
) -> Term<ValOrErr>;

k::equations! {
    for ExecEntry;
    use DeclTableCtor::*;
    ee_go: (entry, args, wits, Decls(leds, ws, cirs)) =>
        ExecEntryFound(
            LookupCircuit(entry, cirs),
            args,
            BuildWitnessQueue(wits, Decls(leds, ws, cirs)),
            InitLedgerState(leds),
            Decls(leds, ws, cirs),
        );
}

#[k::function(total, internal)]
pub fn ExecEntryFound(
    cir: Term<OptCircuit>,
    args: Term<TestArgGroup>,
    wq: Term<WitnessQueueOrErr>,
    lst: Term<LedgerState>,
    tbl: Term<DeclTable>,
) -> Term<ValOrErr>;

k::equations! {
    for ExecEntryFound;
    use OptCircuitCtor::*;
    use WitnessQueueOrErrCtor::*;
    use ValOrErrCtor::*;

    eef_none: (NoCir(), _, _, _, _) => ErrVal("unknown entry circuit");
    eef_priv: (SomeCir(false, _, _, _, _), _, _, _, _) => ErrVal("entry circuit is not exported");
    eef_wqerr: (SomeCir(true, _, _, _, _), _, ErrWq(msg), _, _) => ErrVal(msg);
    eef_ok: (SomeCir(true, _, params, ret, body), args, OkWq(wq), lst, tbl) =>
        ExecEntryWithArgs(BindTestArgs(args, params), body, ret, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecEntryWithArgs(
    env_res: Term<ValEnvOrErr>,
    body: Term<CompactBlock>,
    ret: Term<CType>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ValOrErr>;

k::equations! {
    for ExecEntryWithArgs;
    use ValEnvOrErrCtor::*;
    use ValOrErrCtor::*;

    eewa_err: (ErrVEnv(msg), _, _, _, _, _) => ErrVal(msg);
    eewa_ok: (OkVEnv(env), body, ret, lst, wq, tbl) =>
        FinishEntryExec(ExecBlock(body, env, lst, wq, ret, tbl), ret);
}

#[k::function(total, internal)]
pub fn FinishEntryExec(res: Term<ExecStmtRes>, ret: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for FinishEntryExec;
    use ExecStmtResCtor::*;
    use WitnessQueueCtor::*;
    use CValCtor::*;
    use CValListCtor::*;
    use ValOrErrCtor::*;

    fee_err: (ExsErr(msg), _) => ErrVal(msg);
    fee_ret_ok: (ExsRet(v, _, WqNil()), ret) => CoerceVal(v, ret);
    fee_ret_leftover: (ExsRet(_, _, WqCons(_, _, _)), _) =>
        ErrVal("unconsumed witness values in @witnesses");
    fee_cont_ok: (ExsCont(_, _, WqNil()), ret) => CoerceVal(VTuple(ValNil()), ret);
    fee_cont_leftover: (ExsCont(_, _, WqCons(_, _, _)), _) =>
        ErrVal("unconsumed witness values in @witnesses");
}

// ============================================================================
// Statement execution
// ============================================================================

#[k::function(total, internal)]
pub fn ExecBlock(
    blk: Term<CompactBlock>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecBlock;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use ExecStmtResCtor::*;
    eb_empty: (EmptyBlock(), env, lst, wq, _, _) => ExsCont(env, lst, wq);
    eb_nonempty: (Block(seq), env, lst, wq, ret, tbl) =>
        ExecStmtSeq(seq, env, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecStmtSeq(
    seq: Term<StmtSeq>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecStmtSeq;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    ess_cons: (Cons(h, t), env, lst, wq, ret, tbl) =>
        ExecStmtThen(ExecStmt(h, env, lst, wq, ret, tbl), t, ret, tbl);
    #[k::equation(owise)]
    ess_single: (s, env, lst, wq, ret, tbl) => ExecStmt(s, env, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecStmtThen(
    first: Term<ExecStmtRes>,
    rest: Term<StmtSeq>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecStmtThen;
    use ExecStmtResCtor::*;
    est_err: (ExsErr(msg), _, _, _) => ExsErr(msg);
    est_ret: (ExsRet(v, lst, wq), _, _, _) => ExsRet(v, lst, wq);
    est_cont: (ExsCont(env, lst, wq), rest, ret, tbl) => ExecStmtSeq(rest, env, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecStmt(
    stmt: Term<CompactStmt>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecStmt;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use ExecStmtResCtor::*;
    use CValCtor::*;
    use CValListCtor::*;

    es_ci: (ConstInfer(name, init), env, lst, wq, _, tbl) =>
        ExecConstInfer(IdToStr(name), ExecExpr(init, env, lst, wq, tbl), env);
    es_ct: (ConstTyped(name, ty, init), env, lst, wq, _, tbl) =>
        ExecConstTyped(IdToStr(name), ResolveValueType(ty), ExecExpr(init, env, lst, wq, tbl), env);
    es_ru: (ReturnUnit(), _, lst, wq, _, _) => ExsRet(VTuple(ValNil()), lst, wq);
    es_rv: (ReturnVal(e), env, lst, wq, ret, tbl) =>
        ExecReturnVal(ExecExpr(e, env, lst, wq, tbl), ret);
    es_as: (AssignStmt(target, rhs), env, lst, wq, _, tbl) =>
        ExecLedgerAssign(IdToStr(target), ExecExpr(rhs, env, lst, wq, tbl), env, tbl);
    es_aa: (AddAssignStmt(target, rhs), env, lst, wq, _, tbl) =>
        ExecCounterAddSub(IdToStr(target), true, ExecExpr(rhs, env, lst, wq, tbl), env);
    es_sa: (SubAssignStmt(target, rhs), env, lst, wq, _, tbl) =>
        ExecCounterAddSub(IdToStr(target), false, ExecExpr(rhs, env, lst, wq, tbl), env);
    es_ex: (ExprStmt(e), env, lst, wq, _, tbl) =>
        ExecExprStmtFinish(ExecExpr(e, env, lst, wq, tbl), env);
    es_bk: (BlockStmt(b), env, lst, wq, ret, tbl) =>
        ExecRestoreScope(ExecBlock(b, env, lst, wq, ret, tbl), env);
    es_if: (IfOnly(c, t), env, lst, wq, ret, tbl) =>
        ExecIfOnly(ExecExpr(c, env, lst, wq, tbl), t, env, ret, tbl);
    es_ife: (IfElse(c, t, e), env, lst, wq, ret, tbl) =>
        ExecIfElse(ExecExpr(c, env, lst, wq, tbl), t, e, env, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecConstInfer(
    name: Term<String>,
    res: Term<ExecExprRes>,
    env: Term<ValEnv>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecConstInfer;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    use ValEnvCtor::*;
    eci_err: (_, ExErr(msg), _) => ExsErr(msg);
    eci_ok: (name, ExOk(v, lst, wq), env) => ExsCont(VEnvCons(name, v, env), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecConstTyped(
    name: Term<String>,
    ty: Term<TypeOrErr>,
    res: Term<ExecExprRes>,
    env: Term<ValEnv>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecConstTyped;
    use TypeOrErrCtor::*;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    ect_et: (_, ErrTy(msg), _, _) => ExsErr(msg);
    ect_ee: (_, OkTy(_), ExErr(msg), _) => ExsErr(msg);
    ect_ok: (name, OkTy(t), ExOk(v, lst, wq), env) =>
        ExecConstTypedCoerced(name, CoerceVal(v, t), env, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecConstTypedCoerced(
    name: Term<String>,
    val: Term<ValOrErr>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecConstTypedCoerced;
    use ValOrErrCtor::*;
    use ExecStmtResCtor::*;
    use ValEnvCtor::*;
    ectc_err: (_, ErrVal(msg), _, _, _) => ExsErr(msg);
    ectc_ok: (name, OkVal(v), env, lst, wq) => ExsCont(VEnvCons(name, v, env), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecReturnVal(res: Term<ExecExprRes>, ret: Term<CType>) -> Term<ExecStmtRes>;

k::equations! {
    for ExecReturnVal;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    erv_err: (ExErr(msg), _) => ExsErr(msg);
    erv_ok: (ExOk(v, lst, wq), ret) => ExecReturnCoerced(CoerceVal(v, ret), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecReturnCoerced(
    val: Term<ValOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecReturnCoerced;
    use ValOrErrCtor::*;
    use ExecStmtResCtor::*;
    erc_err: (ErrVal(msg), _, _) => ExsErr(msg);
    erc_ok: (OkVal(v), lst, wq) => ExsRet(v, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecLedgerAssign(
    target: Term<String>,
    rhs: Term<ExecExprRes>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecLedgerAssign;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    use DeclTableCtor::*;
    ela_err: (_, ExErr(msg), _, _) => ExsErr(msg);
    ela_ok: (target, ExOk(v, lst, wq), env, Decls(leds, _, _)) =>
        ExecLedgerAssignTyped(target, LookupLedger(target, leds), v, env, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecLedgerAssignTyped(
    target: Term<String>,
    ty: Term<OptType>,
    val: Term<CVal>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecLedgerAssignTyped;
    use OptTypeCtor::*;
    use ExecStmtResCtor::*;
    elat_none: (_, NoTy(), _, _, _, _) => ExsErr("unknown ledger field");
    elat_some: (target, SomeTy(t), v, env, lst, wq) =>
        ExecLedgerAssignStore(target, CoerceVal(v, t), env, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecLedgerAssignStore(
    target: Term<String>,
    val: Term<ValOrErr>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecLedgerAssignStore;
    use ValOrErrCtor::*;
    use ExecStmtResCtor::*;
    elas_err: (_, ErrVal(msg), _, _, _) => ExsErr(msg);
    elas_ok: (target, OkVal(v), env, lst, wq) =>
        ExsCont(env, SetLedgerState(target, v, lst), wq);
}

#[k::function(total, internal)]
pub fn ExecCounterAddSub(
    target: Term<String>,
    is_add: Term<Bool>,
    rhs: Term<ExecExprRes>,
    env: Term<ValEnv>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecCounterAddSub;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    use CValCtor::*;
    ecas_err: (_, _, ExErr(msg), _) => ExsErr(msg);
    ecas_ok: (target, is_add, ExOk(VUint(delta), lst, wq), env) =>
        ExecCounterUpdate(target, is_add, delta, LookupLedgerState(target, lst), env, lst, wq);
    #[k::equation(owise)]
    ecas_bad: (_, _, _, _) => ExsErr("Counter update expects Uint");
}

#[k::function(total, internal)]
pub fn ExecCounterUpdate(
    target: Term<String>,
    is_add: Term<Bool>,
    delta: Term<Int>,
    cur: Term<OptVal>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecCounterUpdate;
    use OptValCtor::*;
    use CValCtor::*;
    use ExecStmtResCtor::*;
    ecu_some: (target, is_add, delta, SomeVal(VUint(old)), env, lst, wq) =>
        ExecCounterUpdateCalc(target, is_add, old, delta, env, lst, wq);
    #[k::equation(owise)]
    ecu_err: (_, _, _, _, _, _, _) => ExsErr("invalid Counter state");
}

#[k::function(total, internal)]
pub fn ExecCounterUpdateCalc(
    target: Term<String>,
    is_add: Term<Bool>,
    old: Term<Int>,
    delta: Term<Int>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes> {
    if delta < 0 || delta > 65535 {
        ExecStmtResCtor::ExsErr("Counter delta out of Uint<16> range")
    } else if is_add {
        ExecStmtResCtor::ExsCont(
            env,
            SetLedgerState(target, CValCtor::VUint(old + delta), lst),
            wq,
        )
    } else if old >= delta {
        ExecStmtResCtor::ExsCont(
            env,
            SetLedgerState(target, CValCtor::VUint(old - delta), lst),
            wq,
        )
    } else {
        ExecStmtResCtor::ExsErr("Counter decrement underflow")
    }
}

#[k::function(total, internal)]
pub fn ExecExprStmtFinish(res: Term<ExecExprRes>, env: Term<ValEnv>) -> Term<ExecStmtRes>;

k::equations! {
    for ExecExprStmtFinish;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    eesf_err: (ExErr(msg), _) => ExsErr(msg);
    eesf_ok: (ExOk(_, lst, wq), env) => ExsCont(env, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecRestoreScope(res: Term<ExecStmtRes>, outer_env: Term<ValEnv>) -> Term<ExecStmtRes>;

k::equations! {
    for ExecRestoreScope;
    use ExecStmtResCtor::*;
    ers_err: (ExsErr(msg), _) => ExsErr(msg);
    ers_ret: (ExsRet(v, lst, wq), _) => ExsRet(v, lst, wq);
    ers_cont: (ExsCont(_, lst, wq), env) => ExsCont(env, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecIfOnly(
    cond: Term<ExecExprRes>,
    then_s: Term<CompactStmt>,
    env: Term<ValEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecIfOnly;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    use CValCtor::*;
    eio_err: (ExErr(msg), _, _, _, _) => ExsErr(msg);
    eio_true: (ExOk(VBool(true), lst, wq), then_s, env, ret, tbl) =>
        ExecRestoreScope(ExecStmt(then_s, env, lst, wq, ret, tbl), env);
    eio_false: (ExOk(VBool(false), lst, wq), _, env, _, _) => ExsCont(env, lst, wq);
    #[k::equation(owise)]
    eio_bad: (_, _, _, _, _) => ExsErr("if condition did not evaluate to Boolean");
}

#[k::function(total, internal)]
pub fn ExecIfElse(
    cond: Term<ExecExprRes>,
    then_s: Term<CompactStmt>,
    else_s: Term<CompactStmt>,
    env: Term<ValEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecIfElse;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    use CValCtor::*;
    eie_err: (ExErr(msg), _, _, _, _, _) => ExsErr(msg);
    eie_true: (ExOk(VBool(true), lst, wq), then_s, _, env, ret, tbl) =>
        ExecRestoreScope(ExecStmt(then_s, env, lst, wq, ret, tbl), env);
    eie_false: (ExOk(VBool(false), lst, wq), _, else_s, env, ret, tbl) =>
        ExecRestoreScope(ExecStmt(else_s, env, lst, wq, ret, tbl), env);
    #[k::equation(owise)]
    eie_bad: (_, _, _, _, _, _) => ExsErr("if condition did not evaluate to Boolean");
}

// ============================================================================
// Expression execution
// ============================================================================

#[k::function(total, internal)]
pub fn ExecExpr(
    e: Term<CompactExpr>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use CValCtor::*;
    use ExecExprResCtor::*;

    ex_nat: (NatLit(n), _, lst, wq, _) => ExOk(VUint(ParseNat(n)), lst, wq);
    ex_true: (true, _, lst, wq, _) => ExOk(VBool(true), lst, wq);
    ex_false: (false, _, lst, wq, _) => ExOk(VBool(false), lst, wq);
    ex_str: (StrLit(s), _, lst, wq, _) => ExOk(VBytes(ParseStrBytes(s)), lst, wq);
    ex_var: (VarRef(id), env, lst, wq, _) => ExecVarRef(IdToStr(id), env, lst, wq);
    ex_disc: (DiscloseExpr(inner), env, lst, wq, tbl) => ExecExpr(inner, env, lst, wq, tbl);
    ex_def: (DefaultExpr(ty), _, lst, wq, _) => ExecDefault(ResolveValueType(ty), lst, wq);
    ex_assert: (AssertExpr(cond, _), env, lst, wq, tbl) =>
        ExecAssert(ExecExpr(cond, env, lst, wq, tbl));
    ex_tup_empty: (TupleEmpty(), _, lst, wq, _) => ExOk(VTuple(CValListCtor::ValNil()), lst, wq);
    ex_tup: (TupleLit(es), env, lst, wq, tbl) =>
        ExecTupleFinish(ExecExprElems(es, env, lst, wq, tbl));

    ex_not: (Not(op), env, lst, wq, tbl) => ExecNot(ExecExpr(op, env, lst, wq, tbl));
    ex_neg: (Neg(op), env, lst, wq, tbl) => ExecNeg(ExecExpr(op, env, lst, wq, tbl));

    ex_add: (Add(l, r), env, lst, wq, tbl) =>
        ExecBin(0, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_sub: (Sub(l, r), env, lst, wq, tbl) =>
        ExecBin(1, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_mul: (Mul(l, r), env, lst, wq, tbl) =>
        ExecBin(2, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_eq: (Eq(l, r), env, lst, wq, tbl) =>
        ExecBin(3, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_neq: (Neq(l, r), env, lst, wq, tbl) =>
        ExecBin(4, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_lt: (Lt(l, r), env, lst, wq, tbl) =>
        ExecBin(5, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_le: (Le(l, r), env, lst, wq, tbl) =>
        ExecBin(6, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_gt: (Gt(l, r), env, lst, wq, tbl) =>
        ExecBin(7, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_ge: (Ge(l, r), env, lst, wq, tbl) =>
        ExecBin(8, ExecExpr(l, env, lst, wq, tbl), r, env, tbl);

    ex_and: (And(l, r), env, lst, wq, tbl) =>
        ExecAnd(ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_or: (Or(l, r), env, lst, wq, tbl) =>
        ExecOr(ExecExpr(l, env, lst, wq, tbl), r, env, tbl);
    ex_tern: (Ternary(c, t, f), env, lst, wq, tbl) =>
        ExecTernary(ExecExpr(c, env, lst, wq, tbl), t, f, env, tbl);

    ex_cast: (Cast(x, ty), env, lst, wq, tbl) =>
        ExecCast(ExecExpr(x, env, lst, wq, tbl), ResolveValueType(ty));
    ex_idx: (Index(b, i), env, lst, wq, tbl) =>
        ExecIndex(ExecExpr(b, env, lst, wq, tbl), i, env, tbl);
    ex_call: (Call(id, args), env, lst, wq, tbl) =>
        ExecCall(IdToStr(id), ExecExprList(args, env, lst, wq, tbl), tbl);
    ex_meth: (MethodCall(base, meth, args), env, lst, wq, tbl) =>
        ExecMethodCall(base, IdToStr(meth), ExecExprList(args, env, lst, wq, tbl), tbl);
}

#[k::function(total, internal)]
pub fn ExecVarRef(
    name: Term<String>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes> {
    ExecVarRefFound(LookupValEnv(name, env), LookupLedgerState(name, lst), lst, wq)
}

#[k::function(total, internal)]
pub fn ExecVarRefFound(
    local: Term<OptVal>,
    ledger: Term<OptVal>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecVarRefFound;
    use OptValCtor::*;
    use ExecExprResCtor::*;
    evrf_loc: (SomeVal(v), _, lst, wq) => ExOk(v, lst, wq);
    evrf_led: (NoVal(), SomeVal(v), lst, wq) => ExOk(v, lst, wq);
    #[k::equation(owise)]
    evrf_none: (_, _, _, _) => ExErr("unbound runtime variable");
}

#[k::function(total, internal)]
pub fn ExecDefault(
    ty: Term<TypeOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecDefault;
    use TypeOrErrCtor::*;
    use ExecExprResCtor::*;
    edef_err: (ErrTy(msg), _, _) => ExErr(msg);
    edef_ok: (OkTy(t), lst, wq) => ExOk(DefaultVal(t), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecAssert(cond: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecAssert;
    use ExecExprResCtor::*;
    use CValCtor::*;
    use CValListCtor::*;
    ea_err: ExErr(msg) => ExErr(msg);
    ea_true: ExOk(VBool(true), lst, wq) => ExOk(VTuple(ValNil()), lst, wq);
    ea_false: ExOk(VBool(false), _, _) => ExErr("assertion failed");
    #[k::equation(owise)]
    ea_bad: _ => ExErr("assert condition did not evaluate to Boolean");
}

#[k::function(total, internal)]
pub fn ExecNot(op: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecNot;
    use ExecExprResCtor::*;
    use CValCtor::*;
    enot_err: ExErr(msg) => ExErr(msg);
    enot_ok: ExOk(VBool(b), lst, wq) => ExOk(VBool(!b), lst, wq);
    #[k::equation(owise)]
    enot_bad: _ => ExErr("! expects Boolean");
}

#[k::function(total, internal)]
pub fn ExecNeg(op: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecNeg;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eneg_err: ExErr(msg) => ExErr(msg);
    eneg_f: ExOk(VField(x), lst, wq) => ExOk(VField(FrNeg(x)), lst, wq);
    #[k::equation(owise)]
    eneg_bad: _ => ExErr("unary - expects Field");
}

#[k::function(total, internal)]
pub fn ExecAnd(
    lhs: Term<ExecExprRes>,
    rhs: Term<CompactExpr>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecAnd;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eand_err: (ExErr(msg), _, _, _) => ExErr(msg);
    eand_false: (ExOk(VBool(false), lst, wq), _, _, _) => ExOk(VBool(false), lst, wq);
    eand_true: (ExOk(VBool(true), lst, wq), rhs, env, tbl) => ExecExpr(rhs, env, lst, wq, tbl);
    #[k::equation(owise)]
    eand_bad: (_, _, _, _) => ExErr("&& expects Boolean");
}

#[k::function(total, internal)]
pub fn ExecOr(
    lhs: Term<ExecExprRes>,
    rhs: Term<CompactExpr>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecOr;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eor_err: (ExErr(msg), _, _, _) => ExErr(msg);
    eor_true: (ExOk(VBool(true), lst, wq), _, _, _) => ExOk(VBool(true), lst, wq);
    eor_false: (ExOk(VBool(false), lst, wq), rhs, env, tbl) => ExecExpr(rhs, env, lst, wq, tbl);
    #[k::equation(owise)]
    eor_bad: (_, _, _, _) => ExErr("|| expects Boolean");
}

#[k::function(total, internal)]
pub fn ExecTernary(
    cond: Term<ExecExprRes>,
    t: Term<CompactExpr>,
    f: Term<CompactExpr>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecTernary;
    use ExecExprResCtor::*;
    use CValCtor::*;
    et_err: (ExErr(msg), _, _, _, _) => ExErr(msg);
    et_true: (ExOk(VBool(true), lst, wq), t, _, env, tbl) => ExecExpr(t, env, lst, wq, tbl);
    et_false: (ExOk(VBool(false), lst, wq), _, f, env, tbl) => ExecExpr(f, env, lst, wq, tbl);
    #[k::equation(owise)]
    et_bad: (_, _, _, _, _) => ExErr("ternary condition expects Boolean");
}

#[k::function(total, internal)]
pub fn ExecBin(
    op: Term<Int>,
    lhs: Term<ExecExprRes>,
    rhs_e: Term<CompactExpr>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecBin;
    use ExecExprResCtor::*;
    eb_el: (_, ExErr(msg), _, _, _) => ExErr(msg);
    eb_ok: (op, ExOk(lv, lst, wq), rhs_e, env, tbl) =>
        ExecBinApply(op, lv, ExecExpr(rhs_e, env, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecBinApply(op: Term<Int>, lv: Term<CVal>, rhs: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecBinApply;
    use ExecExprResCtor::*;
    eba_er: (_, _, ExErr(msg)) => ExErr(msg);
    eba_ok: (op, lv, ExOk(rv, lst, wq)) => WrapBinVal(EvalBinOp(op, lv, rv), lst, wq);
}

#[k::function(total, internal)]
pub fn WrapBinVal(
    res: Term<ValOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for WrapBinVal;
    use ValOrErrCtor::*;
    use ExecExprResCtor::*;
    wbv_err: (ErrVal(msg), _, _) => ExErr(msg);
    wbv_ok: (OkVal(v), lst, wq) => ExOk(v, lst, wq);
}

/// Binary op tags: 0=`+`, 1=`-`, 2=`*`, 3=`==`, 4=`!=`, 5=`<`, 6=`<=`, 7=`>`, 8=`>=`.
#[k::function(total, internal)]
pub fn EvalBinOp(op: Term<Int>, a: Term<CVal>, b: Term<CVal>) -> Term<ValOrErr>;

k::equations! {
    for EvalBinOp;
    use CValCtor::*;
    use ValOrErrCtor::*;

    ebo_add_ff: (0, VField(x), VField(y)) => OkVal(VField(FrAdd(x, y)));
    ebo_add_fu: (0, VField(x), VUint(y)) => OkVal(VField(FrAdd(x, FrMod(y))));
    ebo_add_uf: (0, VUint(x), VField(y)) => OkVal(VField(FrAdd(FrMod(x), y)));
    ebo_add_uu: (0, VUint(x), VUint(y)) => OkVal(VUint(x + y));

    ebo_sub_ff: (1, VField(x), VField(y)) => OkVal(VField(FrSub(x, y)));
    ebo_sub_fu: (1, VField(x), VUint(y)) => OkVal(VField(FrSub(x, FrMod(y))));
    ebo_sub_uf: (1, VUint(x), VField(y)) => OkVal(VField(FrSub(FrMod(x), y)));
    ebo_sub_uu: (1, VUint(x), VUint(y)) => EvalUintSub(x, y);

    ebo_mul_ff: (2, VField(x), VField(y)) => OkVal(VField(FrMul(x, y)));
    ebo_mul_fu: (2, VField(x), VUint(y)) => OkVal(VField(FrMul(x, FrMod(y))));
    ebo_mul_uf: (2, VUint(x), VField(y)) => OkVal(VField(FrMul(FrMod(x), y)));
    ebo_mul_uu: (2, VUint(x), VUint(y)) => OkVal(VUint(x * y));

    ebo_eq: (3, a, b) => OkVal(VBool(EvalEqVals(a, b)));
    ebo_neq: (4, a, b) => OkVal(VBool(!EvalEqVals(a, b)));

    ebo_lt: (5, VUint(x), VUint(y)) => OkVal(VBool(x < y));
    ebo_le: (6, VUint(x), VUint(y)) => OkVal(VBool(x <= y));
    ebo_gt: (7, VUint(x), VUint(y)) => OkVal(VBool(x > y));
    ebo_ge: (8, VUint(x), VUint(y)) => OkVal(VBool(x >= y));

    #[k::equation(owise)]
    ebo_err: (_, _, _) => ErrVal("invalid binary operation");
}

#[k::function(total, internal)]
pub fn EvalEqVals(a: Term<CVal>, b: Term<CVal>) -> Term<Bool>;

k::equations! {
    for EvalEqVals;
    use CValCtor::*;
    eev_fu: (VField(x), VUint(y)) => x == FrMod(y);
    eev_uf: (VUint(x), VField(y)) => FrMod(x) == y;
    #[k::equation(owise)]
    eev_other: (a, b) => ValEq(a, b);
}

#[k::function(total, internal)]
pub fn EvalUintSub(x: Term<Int>, y: Term<Int>) -> Term<ValOrErr> {
    if x >= y {
        ValOrErrCtor::OkVal(CValCtor::VUint(x - y))
    } else {
        ValOrErrCtor::ErrVal("result of subtraction would be negative")
    }
}

#[k::function(total, internal)]
pub fn ExecCast(val: Term<ExecExprRes>, dst: Term<TypeOrErr>) -> Term<ExecExprRes>;

k::equations! {
    for ExecCast;
    use ExecExprResCtor::*;
    use TypeOrErrCtor::*;
    ec_ev: (ExErr(msg), _) => ExErr(msg);
    ec_et: (ExOk(_, _, _), ErrTy(msg)) => ExErr(msg);
    ec_ok: (ExOk(v, lst, wq), OkTy(t)) => WrapBinVal(EvalCast(v, t), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecIndex(
    base: Term<ExecExprRes>,
    idx_e: Term<CompactExpr>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecIndex;
    use ExecExprResCtor::*;
    ei_eb: (ExErr(msg), _, _, _) => ExErr(msg);
    ei_ok: (ExOk(bv, lst, wq), idx_e, env, tbl) =>
        ExecIndexApply(bv, ExecExpr(idx_e, env, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecIndexApply(base: Term<CVal>, idx: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecIndexApply;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eia_err: (_, ExErr(msg)) => ExErr(msg);
    eia_tup: (VTuple(vs), ExOk(VUint(i), lst, wq)) => WrapBinVal(ValListGet(vs, i), lst, wq);
    eia_bytes: (VBytes(bs), ExOk(VUint(i), lst, wq)) => ExecIndexBytes(bs, i, lst, wq);
    #[k::equation(owise)]
    eia_bad: (_, _) => ExErr("invalid runtime index operation");
}

#[k::function(total, internal)]
pub fn ExecIndexBytes(
    bs: Term<CIntList>,
    i: Term<Int>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes> {
    if i < 0 || i >= IntListLen(bs) {
        ExecExprResCtor::ExErr("Bytes index out of bounds")
    } else {
        ExecExprResCtor::ExOk(CValCtor::VUint(IntListGet(bs, i)), lst, wq)
    }
}

#[k::function(total, internal)]
pub fn ExecTupleFinish(res: Term<ExecListRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecTupleFinish;
    use ExecListResCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;
    etf_err: ExlErr(msg) => ExErr(msg);
    etf_ok: ExlOk(vs, lst, wq) => ExOk(VTuple(vs), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecExprList(
    es: Term<ArgGroup>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecExprList;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use ExecListResCtor::*;
    use CValListCtor::*;
    eel_empty: (EmptyArgs(), _, lst, wq, _) => ExlOk(ValNil(), lst, wq);
    eel_nonempty: (Args(xs), env, lst, wq, tbl) => ExecExprElems(xs, env, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecExprElems(
    xs: Term<ExprElems>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecExprElems;
    use crate::syntax::exprs::ExprElemsSyntax::*;
    eee_cons: (Cons(h, t), env, lst, wq, tbl) =>
        ExecExprElemsStep(ExecExpr(h, env, lst, wq, tbl), t, env, tbl);
    #[k::equation(owise)]
    eee_single: (e, env, lst, wq, tbl) =>
        ExecExprSingleList(ExecExpr(e, env, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecExprSingleList(res: Term<ExecExprRes>) -> Term<ExecListRes>;

k::equations! {
    for ExecExprSingleList;
    use ExecExprResCtor::*;
    use ExecListResCtor::*;
    use CValListCtor::*;
    eesl_err: ExErr(msg) => ExlErr(msg);
    eesl_ok: ExOk(v, lst, wq) => ExlOk(ValCons(v, ValNil()), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecExprElemsStep(
    first: Term<ExecExprRes>,
    rest: Term<ExprElems>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecExprElemsStep;
    use ExecExprResCtor::*;
    use ExecListResCtor::*;
    eees_err: (ExErr(msg), _, _, _) => ExlErr(msg);
    eees_ok: (ExOk(v, lst, wq), rest, env, tbl) =>
        PrependExecVal(v, ExecExprElems(rest, env, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn PrependExecVal(v: Term<CVal>, rest: Term<ExecListRes>) -> Term<ExecListRes>;

k::equations! {
    for PrependExecVal;
    use ExecListResCtor::*;
    use CValListCtor::*;
    pev_err: (_, ExlErr(msg)) => ExlErr(msg);
    pev_ok: (v, ExlOk(vs, lst, wq)) => ExlOk(ValCons(v, vs), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecCall(
    name: Term<String>,
    args: Term<ExecListRes>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCall;
    use ExecListResCtor::*;
    use ExecExprResCtor::*;
    use DeclTableCtor::*;

    ecall_err: (_, ExlErr(msg), _) => ExErr(msg);
    ecall_ok: (name, ExlOk(vs, lst, wq), Decls(l, w, c)) =>
        ExecCallFound(
            name,
            LookupCircuit(name, c),
            LookupWitness(name, w),
            vs,
            lst,
            wq,
            Decls(l, w, c),
        );
}

#[k::function(total, internal)]
pub fn ExecCallFound(
    name: Term<String>,
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCallFound;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use ExecExprResCtor::*;

    ecf_cir: (_, SomeCir(_, _, params, ret, body), _, args, lst, wq, tbl) =>
        ExecCalleeWithEnv(BindCallVals(args, params), body, ret, lst, wq, tbl);
    ecf_wit: (name, NoCir(), SomeWit(_, _), _, lst, wq, _) =>
        PopWitnessQueue(name, wq, lst);
    #[k::equation(owise)]
    ecf_none: (_, _, _, _, _, _, _) => ExErr("unknown callable at runtime");
}

#[k::function(total, internal)]
pub fn BindCallVals(vals: Term<CValList>, params: Term<ParamSigList>) -> Term<ValEnvOrErr>;

k::equations! {
    for BindCallVals;
    use CValListCtor::*;
    use ParamSigListCtor::*;
    use ValEnvCtor::*;
    use ValEnvOrErrCtor::*;
    bcv_nil: (ValNil(), PsNil()) => OkVEnv(VEnvNil());
    bcv_cons: (ValCons(v, vt), PsCons(pn, pty, pt)) =>
        ConsVEnvOrErr(pn, CoerceVal(v, pty), BindCallVals(vt, pt));
    #[k::equation(owise)]
    bcv_err: (_, _) => ErrVEnv("call arity mismatch at runtime");
}

#[k::function(total, internal)]
pub fn ExecCalleeWithEnv(
    env_res: Term<ValEnvOrErr>,
    body: Term<CompactBlock>,
    ret: Term<CType>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCalleeWithEnv;
    use ValEnvOrErrCtor::*;
    use ExecExprResCtor::*;
    ecwe_err: (ErrVEnv(msg), _, _, _, _, _) => ExErr(msg);
    ecwe_ok: (OkVEnv(env), body, ret, lst, wq, tbl) =>
        FinishCalleeExec(ExecBlock(body, env, lst, wq, ret, tbl));
}

#[k::function(total, internal)]
pub fn FinishCalleeExec(res: Term<ExecStmtRes>) -> Term<ExecExprRes>;

k::equations! {
    for FinishCalleeExec;
    use ExecStmtResCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;
    use CValListCtor::*;
    fce_err: ExsErr(msg) => ExErr(msg);
    fce_ret: ExsRet(v, lst, wq) => ExOk(v, lst, wq);
    fce_cont: ExsCont(_, lst, wq) => ExOk(VTuple(ValNil()), lst, wq);
}

#[k::function(total, internal)]
pub fn PopWitnessQueue(
    name: Term<String>,
    wq: Term<WitnessQueue>,
    lst: Term<LedgerState>,
) -> Term<ExecExprRes>;

k::equations! {
    for PopWitnessQueue;
    use WitnessQueueCtor::*;
    use ExecExprResCtor::*;
    pwq_empty: (_, WqNil(), _) => ExErr("witness queue exhausted");
    pwq_cons: (expected, WqCons(actual, val, rest), lst) =>
        PopWitnessQueueCheck(expected, actual, val, rest, lst);
}

#[k::function(total, internal)]
pub fn PopWitnessQueueCheck(
    expected: Term<String>,
    actual: Term<String>,
    val: Term<CVal>,
    rest: Term<WitnessQueue>,
    lst: Term<LedgerState>,
) -> Term<ExecExprRes> {
    if expected.eq::<String>(actual) {
        ExecExprResCtor::ExOk(val, lst, rest)
    } else {
        ExecExprResCtor::ExErr("witness call order mismatch")
    }
}

#[k::function(total, internal)]
pub fn ExecMethodCall(
    base: Term<CompactExpr>,
    method: Term<String>,
    args: Term<ExecListRes>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecMethodCall;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use ExecListResCtor::*;
    use ExecExprResCtor::*;
    use DeclTableCtor::*;

    emc_err: (_, _, ExlErr(msg), _) => ExErr(msg);
    emc_ok: (VarRef(id), method, ExlOk(vs, lst, wq), Decls(leds, _, _)) =>
        ExecLedgerMethodApply(IdToStr(id), LookupLedger(IdToStr(id), leds), method, vs, lst, wq);
    #[k::equation(owise)]
    emc_bad: (_, _, _, _) => ExErr("invalid method call receiver");
}

#[k::function(total, internal)]
pub fn ExecLedgerMethodApply(
    name: Term<String>,
    ty: Term<OptType>,
    method: Term<String>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecLedgerMethodApply;
    use OptTypeCtor::*;
    use CTypeCtor::*;
    use ExecExprResCtor::*;

    elma_none: (_, NoTy(), _, _, _, _) => ExErr("unknown ledger field");
    elma_counter: (name, SomeTy(TCounter()), method, args, lst, wq) =>
        ExecCounterMethod(name, method, args, lst, wq);
    #[k::equation(owise)]
    elma_cell: (name, SomeTy(cell_ty), method, args, lst, wq) =>
        ExecCellMethod(name, cell_ty, method, args, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecCounterMethod(
    name: Term<String>,
    method: Term<String>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes> {
    if method.eq::<String>("increment") {
        ExecCounterMethodDelta(name, true, args, lst, wq)
    } else if method.eq::<String>("decrement") {
        ExecCounterMethodDelta(name, false, args, lst, wq)
    } else if method.eq::<String>("read") {
        ExecReadLedgerState(LookupLedgerState(name, lst), lst, wq)
    } else if method.eq::<String>("lessThan") {
        ExecCounterLessThan(LookupLedgerState(name, lst), args, lst, wq)
    } else if method.eq::<String>("resetToDefault") {
        ExecExprResCtor::ExOk(
            CValCtor::VTuple(CValListCtor::ValNil()),
            SetLedgerState(name, CValCtor::VUint(0), lst),
            wq,
        )
    } else {
        ExecExprResCtor::ExErr("unknown Counter method")
    }
}

#[k::function(total, internal)]
pub fn ExecCounterMethodDelta(
    name: Term<String>,
    is_add: Term<Bool>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCounterMethodDelta;
    use CValListCtor::*;
    use CValCtor::*;
    use ExecExprResCtor::*;
    ecmd_ok: (name, is_add, ValCons(VUint(delta), ValNil()), lst, wq) =>
        ExecCounterMethodUpdate(name, is_add, delta, LookupLedgerState(name, lst), lst, wq);
    #[k::equation(owise)]
    ecmd_err: (_, _, _, _, _) => ExErr("Counter increment/decrement expects 1 Uint arg");
}

#[k::function(total, internal)]
pub fn ExecCounterMethodUpdate(
    name: Term<String>,
    is_add: Term<Bool>,
    delta: Term<Int>,
    cur: Term<OptVal>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCounterMethodUpdate;
    use OptValCtor::*;
    use CValCtor::*;
    use ExecExprResCtor::*;
    ecmu_some: (name, is_add, delta, SomeVal(VUint(old)), lst, wq) =>
        ExecCounterMethodCalc(name, is_add, old, delta, lst, wq);
    #[k::equation(owise)]
    ecmu_err: (_, _, _, _, _, _) => ExErr("invalid Counter state");
}

#[k::function(total, internal)]
pub fn ExecCounterMethodCalc(
    name: Term<String>,
    is_add: Term<Bool>,
    old: Term<Int>,
    delta: Term<Int>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes> {
    if delta < 0 || delta > 65535 {
        ExecExprResCtor::ExErr("Counter delta out of Uint<16> range")
    } else if is_add {
        ExecExprResCtor::ExOk(
            CValCtor::VTuple(CValListCtor::ValNil()),
            SetLedgerState(name, CValCtor::VUint(old + delta), lst),
            wq,
        )
    } else if old >= delta {
        ExecExprResCtor::ExOk(
            CValCtor::VTuple(CValListCtor::ValNil()),
            SetLedgerState(name, CValCtor::VUint(old - delta), lst),
            wq,
        )
    } else {
        ExecExprResCtor::ExErr("Counter decrement underflow")
    }
}

#[k::function(total, internal)]
pub fn ExecCounterLessThan(
    cur: Term<OptVal>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCounterLessThan;
    use OptValCtor::*;
    use CValListCtor::*;
    use CValCtor::*;
    use ExecExprResCtor::*;
    eclt_ok: (SomeVal(VUint(old)), ValCons(VUint(n), ValNil()), lst, wq) =>
        ExOk(VBool(old < n), lst, wq);
    #[k::equation(owise)]
    eclt_err: (_, _, _, _) => ExErr("Counter.lessThan expects 1 Uint arg");
}

#[k::function(total, internal)]
pub fn ExecReadLedgerState(
    cur: Term<OptVal>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecReadLedgerState;
    use OptValCtor::*;
    use ExecExprResCtor::*;
    erls_some: (SomeVal(v), lst, wq) => ExOk(v, lst, wq);
    erls_none: (NoVal(), _, _) => ExErr("uninitialized ledger field");
}

#[k::function(total, internal)]
pub fn ExecCellMethod(
    name: Term<String>,
    cell_ty: Term<CType>,
    method: Term<String>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes> {
    if method.eq::<String>("read") {
        ExecReadLedgerState(LookupLedgerState(name, lst), lst, wq)
    } else if method.eq::<String>("write") {
        ExecCellWrite(name, cell_ty, args, lst, wq)
    } else if method.eq::<String>("resetToDefault") {
        ExecExprResCtor::ExOk(
            CValCtor::VTuple(CValListCtor::ValNil()),
            SetLedgerState(name, DefaultVal(cell_ty), lst),
            wq,
        )
    } else {
        ExecExprResCtor::ExErr("unknown ledger cell method")
    }
}

#[k::function(total, internal)]
pub fn ExecCellWrite(
    name: Term<String>,
    cell_ty: Term<CType>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCellWrite;
    use CValListCtor::*;
    use ExecExprResCtor::*;
    ecw_ok: (name, cell_ty, ValCons(v, ValNil()), lst, wq) =>
        ExecCellWriteStore(name, CoerceVal(v, cell_ty), lst, wq);
    #[k::equation(owise)]
    ecw_err: (_, _, _, _, _) => ExErr("ledger cell write expects 1 arg");
}

#[k::function(total, internal)]
pub fn ExecCellWriteStore(
    name: Term<String>,
    val: Term<ValOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCellWriteStore;
    use ValOrErrCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;
    use CValListCtor::*;
    ecws_err: (_, ErrVal(msg), _, _) => ExErr(msg);
    ecws_ok: (name, OkVal(v), lst, wq) =>
        ExOk(VTuple(ValNil()), SetLedgerState(name, v, lst), wq);
}
