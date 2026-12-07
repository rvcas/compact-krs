//! Operational execution semantics for Midnight Compact (M2.2 `.compact-test`).
//!
//! Executes an exported entry circuit on typed test arguments (including structs & enums)
//! and an ordered witness event queue, covering all M2.1 + M2.2 expressions, statements,
//! structs, enums, `new type`, `for`, `map`, `fold`, `slice`, `pad`, `Bytes[...]`,
//! spread `...`, destructuring `const`, generics, stdlib `some`/`none`/`left`/`right`,
//! and in-memory ledger ADTs (`Cell`, `Counter`, `Set`, `List`, `Map` with nesting,
//! `MerkleTree`, `HistoricMerkleTree`, `Kernel`).

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::decls_env::{
    DeclTable, DeclTableCtor, LedgerEnv, LedgerEnvCtor, LookupCircuit, LookupLedgerOrKernel,
    LookupWitness, OptCircuit, OptCircuitCtor, OptLedger, OptLedgerCtor, OptWitness,
    OptWitnessCtor, ParamSigList, ParamSigListCtor, ParamSigListOrErr, ParamSigListOrErrCtor,
    ResolveParams,
};
use crate::semantics::ledger_ops::{AdtExecRes, AdtExecResCtor, ExecAdtOp, MakeMaybeVal, UnitVal};
use crate::semantics::type_res::{
    BindGenericArgs, GenericEnv, GenericEnvOrErr, GenericEnvOrErrCtor,
    LookupTypeDecl, OptTypeDecl, OptTypeDeclCtor, ResolveGenericArgAsValueType, ResolveTSize,
    ResolveValueType, TypeDeclEnv,
};
use crate::semantics::values::{
    CFieldTyList, CFieldTyListCtor, CFieldValList, CFieldValListCtor, CIntList, CIntListCtor,
    CMapEntryList, CNameList, CType, CTypeCtor, CTypeList, CTypeListCtor, CVal, CValCtor, CValList,
    CValListCtor, ConsFieldValOrErr, ConsValOrErr, DefaultVal, EvalCast, FieldValListOrErr,
    FieldValListOrErrCtor, FieldValLookup, FieldValSet, FrAdd, FrMod, FrMul, FrNeg, FrPrime, FrSub,
    IdToStr, IntListAppend, IntListGet, IntListLen, IntListSlice, IntOrErr, IntOrErrCtor, MapGet,
    MapPut, NameListIndexOf, OptVal, OptValCtor, ParseNat, ParseStrBytes, PeelNewType, TypeOrErr,
    TypeOrErrCtor, ValEq, ValListAppend, ValListGet, ValListLen, ValListOrErr, ValListOrErrCtor,
    ValListSlice, ValOrErr, ValOrErrCtor, WrapFieldValList, WrapValList, ZeroBytes,
};
use crate::syntax::decls::ParamGroup;
use crate::syntax::envelope::{
    TestArgGroup, TestByteElems, TestField, TestFieldElems, TestVal, TestValElems,
    WitnessEventElems, WitnessEventSyntaxSort, WitnessGroup,
};
use crate::syntax::exprs::{
    ArgGroup, ArrowParam, ArrowParamElems, ArrowParamGroup, CompactExpr, ExprPairList, FunExpr,
    StructArg, StructArgElems, TupleArg, TupleArgPairList,
};
use crate::syntax::stmts::{
    CompactBlock, CompactPat, CompactStmt, PatElems, StmtSeq, StructPatElems, StructPatField,
};
use crate::syntax::types::{CompactType, GenericArgList};

k::sorts! {
    ValEnv: KResult;
    ValEnvOrErr: KResult;
    LedgerState: KResult;
    WitnessQueue: KResult;
    WitnessQueueOrErr: KResult;
    IntListOrErr: KResult;

    ExecExprRes: KResult;
    ExecListRes: KResult;
    ExecStmtRes: KResult;
    ExecIntListRes: KResult;
    ExecFieldValRes: KResult;
    ExecPathRes: KResult;
    ExecVecColsRes: KResult;
    VecColList: KResult;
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

#[k::constructors(sort = ExecIntListRes, result = k::KResult, internal)]
pub enum ExecIntListResCtor {
    #[k::syntax("#exiOk ( {bs} , {lst} , {wq} )")]
    ExiOk { bs: CIntList, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#exiErr ( {msg} )")]
    ExiErr { msg: String },
}

#[k::constructors(sort = ExecFieldValRes, result = k::KResult, internal)]
pub enum ExecFieldValResCtor {
    #[k::syntax("#exfOk ( {fields} , {pos} , {lst} , {wq} )")]
    ExfOk { fields: CFieldValList, pos: Int, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#exfErr ( {msg} )")]
    ExfErr { msg: String },
}

#[k::constructors(sort = ExecPathRes, result = k::KResult, internal)]
pub enum ExecPathResCtor {
    #[k::syntax("#expOk ( {root} , {keys} , {lst} , {wq} )")]
    ExpOk { root: String, keys: CValList, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#expErr ( {msg} )")]
    ExpErr { msg: String },
}

#[k::constructors(sort = VecColList, result = k::KResult, internal)]
pub enum VecColListCtor {
    #[k::syntax("#vcNil")]
    VcNil(),
    #[k::syntax("#vcCons ( {col} , {tail} )")]
    VcCons { col: CValList, tail: VecColList },
}

#[k::constructors(sort = ExecVecColsRes, result = k::KResult, internal)]
pub enum ExecVecColsResCtor {
    #[k::syntax("#exvcOk ( {cols} , {lst} , {wq} )")]
    ExvcOk { cols: VecColList, lst: LedgerState, wq: WitnessQueue },
    #[k::syntax("#exvcErr ( {msg} )")]
    ExvcErr { msg: String },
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
    ils_cons: LedCons(n, ty, _, _, t) => LstCons(n, DefaultVal(ty), InitLedgerState(t));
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
pub fn CoerceVal(val: Term<CVal>, ty: Term<CType>) -> Term<ValOrErr> {
    CoerceValUnderlying(val, PeelNewType(ty))
}

#[k::function(total, internal)]
pub fn CoerceValUnderlying(val: Term<CVal>, ty: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for CoerceValUnderlying;
    use CValCtor::*;
    use CTypeCtor::*;
    use ValOrErrCtor::*;

    cv_f_f: (VField(x), TField()) => OkVal(VField(x));
    cv_u_f: (VUint(x), TField()) => OkVal(VField(FrMod(x)));
    cv_u_u: (VUint(x), TUint(m)) => CoerceUintRange(x, m);
    cv_b_b: (VBool(b), TBool()) => OkVal(VBool(b));
    cv_e_e: (VEnum(i), TEnum(_, _)) => OkVal(VEnum(i));
    cv_op_op: (VOpaque(s), TOpaque(_)) => OkVal(VOpaque(s));
    cv_bs_bs: (VBytes(bs), TBytes(n)) => CoerceBytesLen(bs, n);
    cv_tup_tup: (VTuple(vs), TTuple(ts)) => WrapValList(CoerceValListTuple(vs, ts));
    cv_tup_vec: (VTuple(vs), TVector(n, e)) => CoerceValListVec(vs, n, e);
    cv_st_st: (VStruct(fs), TStruct(_, fts)) => WrapFieldValList(CoerceFieldValList(fs, fts));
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
pub fn CoerceValListTuple(vs: Term<CValList>, ts: Term<CTypeList>) -> Term<ValListOrErr>;

k::equations! {
    for CoerceValListTuple;
    use CValListCtor::*;
    use CTypeListCtor::*;
    use ValListOrErrCtor::*;
    cvlt_nil: (ValNil(), TyNil()) => OkValList(ValNil());
    cvlt_cons: (ValCons(h, vt), TyCons(ty, tt)) =>
        ConsValOrErr(CoerceVal(h, ty), CoerceValListTuple(vt, tt));
    #[k::equation(owise)]
    cvlt_err: (_, _) => ErrValList("tuple length mismatch");
}

#[k::function(total, internal)]
pub fn CoerceValListVec(vs: Term<CValList>, n: Term<Int>, e: Term<CType>) -> Term<ValOrErr> {
    if ValListLen(vs) != n {
        ValOrErrCtor::ErrVal("vector length mismatch")
    } else {
        WrapValList(CoerceValListUniform(vs, e))
    }
}

#[k::function(total, internal)]
pub fn CoerceValListUniform(vs: Term<CValList>, e: Term<CType>) -> Term<ValListOrErr>;

k::equations! {
    for CoerceValListUniform;
    use CValListCtor::*;
    use ValListOrErrCtor::*;
    cvlu_nil: (ValNil(), _) => OkValList(ValNil());
    cvlu_cons: (ValCons(h, t), e) => ConsValOrErr(CoerceVal(h, e), CoerceValListUniform(t, e));
}

#[k::function(total, internal)]
pub fn CoerceFieldValList(
    fs: Term<CFieldValList>,
    fts: Term<CFieldTyList>,
) -> Term<FieldValListOrErr>;

k::equations! {
    for CoerceFieldValList;
    use CFieldValListCtor::*;
    use CFieldTyListCtor::*;
    use FieldValListOrErrCtor::*;
    cfvl_nil: (FvNil(), FtNil()) => OkFvList(FvNil());
    cfvl_cons: (FvCons(_, v, vt), FtCons(n, ty, tt)) =>
        ConsFieldValOrErr(n, CoerceVal(v, ty), CoerceFieldValList(vt, tt));
    #[k::equation(owise)]
    cfvl_err: (_, _) => ErrFvList("struct field count mismatch");
}

// ============================================================================
// Converting `.compact-test` `TestVal` & `WitnessEventList` into runtime values
// ============================================================================

#[k::function(total, internal)]
pub fn ConvertTestVal(tv: Term<TestVal>, ty: Term<CType>) -> Term<ValOrErr> {
    ConvertTestValUnderlying(tv, PeelNewType(ty))
}

#[k::function(total, internal)]
pub fn ConvertTestValUnderlying(tv: Term<TestVal>, ty: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for ConvertTestValUnderlying;
    use crate::syntax::envelope::TestValSyntax::*;
    use CTypeCtor::*;
    use CValCtor::*;
    use ValOrErrCtor::*;

    ctv_true: (true, TBool()) => OkVal(VBool(true));
    ctv_false: (false, TBool()) => OkVal(VBool(false));
    ctv_nat_f: (TvNat(n), TField()) => CheckFieldVal(ParseNat(n), false);
    ctv_neg_f: (TvNegNat(n), TField()) => CheckFieldVal(ParseNat(n), true);
    ctv_nat_u: (TvNat(n), TUint(m)) => CoerceUintRange(ParseNat(n), m);
    ctv_bytes_empty: (TvEmptyBytes(_), TBytes(len)) => CoerceBytesLen(CIntListCtor::IntNil(), len);
    ctv_bytes: (TvBytes(_, bl), TBytes(len)) => FinishTestBytes(EvalTestByteElems(bl), len);
    ctv_str: (TvStr(s), TBytes(len)) => CoerceBytesLen(ParseStrBytes(s), len);
    ctv_tup_empty_tup: (TvEmptyTuple(), TTuple(CTypeListCtor::TyNil())) =>
        OkVal(VTuple(CValListCtor::ValNil()));
    ctv_tup_empty_vec: (TvEmptyTuple(), TVector(n, _)) => CheckTestVecLen(CValListCtor::ValNil(), n);
    ctv_tup_tup: (TvTuple(es), TTuple(CTypeListCtor::TyCons(ty, tt))) =>
        WrapValList(ConvertTestValElemsTuple(es, ty, tt));
    ctv_tup_vec: (TvTuple(es), TVector(n, e)) =>
        FinishTestVec(ConvertTestValElemsUniform(es, e), n);
    ctv_enum: (TvEnum(en, vn), TEnum(tname, vs)) =>
        ConvertTestEnum(IdToStr(en), IdToStr(vn), tname, vs);
    ctv_st_empty: (TvStructEmpty(sn), TStruct(tname, CFieldTyListCtor::FtNil())) =>
        ConvertTestStructEmpty(IdToStr(sn), tname);
    ctv_st: (TvStruct(sn, fs), TStruct(tname, fts)) =>
        ConvertTestStruct(IdToStr(sn), tname, fs, fts);
    #[k::equation(owise)]
    ctv_err: (_, _) => ErrVal("test input value does not match parameter type");
}

#[k::function(total, internal)]
pub fn ConvertTestEnum(
    en: Term<String>,
    vn: Term<String>,
    tname: Term<String>,
    vs: Term<CNameList>,
) -> Term<ValOrErr> {
    if !en.eq::<String>(tname) {
        ValOrErrCtor::ErrVal("test enum type name mismatch")
    } else {
        ConvertTestEnumIdx(NameListIndexOf(vn, vs, 0))
    }
}

#[k::function(total, internal)]
pub fn ConvertTestEnumIdx(idx: Term<Int>) -> Term<ValOrErr> {
    if idx < 0 {
        ValOrErrCtor::ErrVal("unknown enum variant in test value")
    } else {
        ValOrErrCtor::OkVal(CValCtor::VEnum(idx))
    }
}

#[k::function(total, internal)]
pub fn ConvertTestStructEmpty(sn: Term<String>, tname: Term<String>) -> Term<ValOrErr> {
    if !sn.eq::<String>(tname) {
        ValOrErrCtor::ErrVal("test struct type name mismatch")
    } else {
        ValOrErrCtor::OkVal(CValCtor::VStruct(CFieldValListCtor::FvNil()))
    }
}

#[k::function(total, internal)]
pub fn ConvertTestStruct(
    sn: Term<String>,
    tname: Term<String>,
    fs: Term<TestFieldElems>,
    fts: Term<CFieldTyList>,
) -> Term<ValOrErr> {
    if !sn.eq::<String>(tname) {
        ValOrErrCtor::ErrVal("test struct type name mismatch")
    } else if TestFieldElemsLen(fs) != crate::semantics::values::FieldTyLen(fts) {
        ValOrErrCtor::ErrVal("test struct field count mismatch")
    } else {
        WrapFieldValList(ConvertTestStructFields(fts, fs))
    }
}

#[k::function(total, internal)]
pub fn TestFieldElemsLen(fs: Term<TestFieldElems>) -> Term<Int>;

k::equations! {
    for TestFieldElemsLen;
    use crate::syntax::envelope::TestFieldElemsSyntax::*;
    tfel_cons: Cons(_, t) => 1 + TestFieldElemsLen(t);
    #[k::equation(owise)]
    tfel_single: _ => 1;
}

#[k::function(total, internal)]
pub fn ConvertTestStructFields(
    fts: Term<CFieldTyList>,
    fs: Term<TestFieldElems>,
) -> Term<FieldValListOrErr>;

k::equations! {
    for ConvertTestStructFields;
    use CFieldTyListCtor::*;
    use CFieldValListCtor::*;
    use FieldValListOrErrCtor::*;
    ctsf_nil: (FtNil(), _) => OkFvList(FvNil());
    ctsf_cons: (FtCons(n, ty, t), fs) =>
        ConsFieldValOrErr(
            n,
            FindAndConvertTestField(n, ty, fs),
            ConvertTestStructFields(t, fs),
        );
}

#[k::function(total, internal)]
pub fn FindAndConvertTestField(
    target: Term<String>,
    ty: Term<CType>,
    fs: Term<TestFieldElems>,
) -> Term<ValOrErr>;

k::equations! {
    for FindAndConvertTestField;
    use crate::syntax::envelope::TestFieldElemsSyntax::*;
    factf_cons: (n, ty, Cons(h, t)) => CheckOneTestField(n, ty, h, t, true);
    #[k::equation(owise)]
    factf_single: (n, ty, f) => CheckOneTestField(n, ty, f, f, false);
}

#[k::function(total, internal)]
pub fn CheckOneTestField(
    target: Term<String>,
    ty: Term<CType>,
    f: Term<TestField>,
    rest: Term<TestFieldElems>,
    has_rest: Term<Bool>,
) -> Term<ValOrErr>;

k::equations! {
    for CheckOneTestField;
    use crate::syntax::envelope::TestFieldSyntax::*;
    cotf_go: (n, ty, TfBind(id, tv), rest, has_rest) =>
        CheckOneTestFieldMatch(n, IdToStr(id), ty, tv, rest, has_rest);
}

#[k::function(total, internal)]
pub fn CheckOneTestFieldMatch(
    target: Term<String>,
    fname: Term<String>,
    ty: Term<CType>,
    tv: Term<TestVal>,
    rest: Term<TestFieldElems>,
    has_rest: Term<Bool>,
) -> Term<ValOrErr> {
    if target.eq::<String>(fname) {
        ConvertTestVal(tv, ty)
    } else if has_rest {
        FindAndConvertTestField(target, ty, rest)
    } else {
        ValOrErrCtor::ErrVal("missing field in test struct value")
    }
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
    use ValListOrErrCtor::*;

    ctvet_cc: (Cons(h, rest), ty, TyCons(ty2, tt2)) =>
        ConsValOrErr(ConvertTestVal(h, ty), ConvertTestValElemsTuple(rest, ty2, tt2));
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
    ctvlast_ok: (v, ty, TyNil()) => ConsValOrErr(ConvertTestVal(v, ty), OkValList(ValNil()));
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
        ConsValOrErr(ConvertTestVal(h, e), ConvertTestValElemsUniform(t, e));
    #[k::equation(owise)]
    ctveu_single: (v, e) => ConsValOrErr(ConvertTestVal(v, e), OkValList(ValNil()));
}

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

#[k::function(total, internal)]
pub fn BuildWitnessQueue(wl: Term<WitnessGroup>, tbl: Term<DeclTable>) -> Term<WitnessQueueOrErr>;

k::equations! {
    for BuildWitnessQueue;
    use crate::syntax::envelope::WitnessGroupSyntax::*;
    use WitnessQueueCtor::*;
    use WitnessQueueOrErrCtor::*;
    bwq_empty: (EmptyWits(_), _) => OkWq(WqNil());
    bwq_nonempty: (Wits(_, es), tbl) => BuildWitnessQueueElems(es, tbl);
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
    cwe_ok: (WitnessBind(id, tv), Decls(td, _, _, _, wits, _, std), OkWq(tail)) =>
        ConsWitnessEventLookup(IdToStr(id), LookupWitness(IdToStr(id), wits), tv, td, std, tail);
}

#[k::function(total, internal)]
pub fn ConsWitnessEventLookup(
    name: Term<String>,
    found: Term<OptWitness>,
    tv: Term<TestVal>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    tail: Term<WitnessQueue>,
) -> Term<WitnessQueueOrErr>;

k::equations! {
    for ConsWitnessEventLookup;
    use OptWitnessCtor::*;
    use WitnessQueueOrErrCtor::*;
    cwel_none: (_, NoWit(), _, _, _, _) => ErrWq("unknown witness in @witnesses");
    cwel_some: (name, SomeWit(_, _, ret, cg), tv, td, std, tail) =>
        ConsWitnessEventTy(name, ResolveValueType(ret, cg, td, std), tv, tail);
}

#[k::function(total, internal)]
pub fn ConsWitnessEventTy(
    name: Term<String>,
    rty: Term<TypeOrErr>,
    tv: Term<TestVal>,
    tail: Term<WitnessQueue>,
) -> Term<WitnessQueueOrErr>;

k::equations! {
    for ConsWitnessEventTy;
    use TypeOrErrCtor::*;
    use WitnessQueueOrErrCtor::*;
    cwet_err: (_, ErrTy(msg), _, _) => ErrWq(msg);
    cwet_ok: (name, OkTy(t), tv, tail) => ConsWitnessEventVal(name, ConvertTestVal(tv, t), tail);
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
pub fn ExecEntryNoWits(
    entry: Term<String>,
    args: Term<TestArgGroup>,
    tbl: Term<DeclTable>,
) -> Term<ValOrErr>;

k::equations! {
    for ExecEntryNoWits;
    use DeclTableCtor::*;
    use WitnessQueueCtor::*;
    use WitnessQueueOrErrCtor::*;
    eenw_go: (entry, args, Decls(td, m, leds, c, ws, cirs, std)) =>
        ExecEntryFound(
            LookupCircuit(entry, cirs),
            args,
            OkWq(WqNil()),
            InitLedgerState(leds),
            Decls(td, m, leds, c, ws, cirs, std),
        );
}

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
    ee_go: (entry, args, wits, Decls(td, m, leds, c, ws, cirs, std)) =>
        ExecEntryFound(
            LookupCircuit(entry, cirs),
            args,
            BuildWitnessQueue(wits, Decls(td, m, leds, c, ws, cirs, std)),
            InitLedgerState(leds),
            Decls(td, m, leds, c, ws, cirs, std),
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
    use DeclTableCtor::*;
    use ValOrErrCtor::*;

    eef_none: (NoCir(), _, _, _, _) => ErrVal("unknown entry circuit");
    eef_priv: (SomeCir(false, _, _, _, _, _, _), _, _, _, _) => ErrVal("entry circuit is not exported");
    eef_wqerr: (SomeCir(true, _, _, _, _, _, _), _, ErrWq(msg), _, _) => ErrVal(msg);
    eef_ok: (SomeCir(true, _, _, ps, ret, body, cg), args, OkWq(wq), lst, Decls(td, m, l, c, w, cr, std)) =>
        ExecEntryResolved(
            ResolveParams(ps, cg, td, std),
            ResolveValueType(ret, cg, td, std),
            args,
            body,
            cg,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn ExecEntryResolved(
    ps: Term<ParamSigListOrErr>,
    ret: Term<TypeOrErr>,
    args: Term<TestArgGroup>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ValOrErr>;

k::equations! {
    for ExecEntryResolved;
    use ParamSigListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use ValOrErrCtor::*;
    eer_ep: (ErrPs(msg), _, _, _, _, _, _, _) => ErrVal(msg);
    eer_er: (OkPs(_), ErrTy(msg), _, _, _, _, _, _) => ErrVal(msg);
    eer_ok: (OkPs(params), OkTy(rty), args, body, genv, lst, wq, tbl) =>
        ExecEntryWithArgs(BindTestArgs(args, params), body, rty, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecEntryWithArgs(
    env_res: Term<ValEnvOrErr>,
    body: Term<CompactBlock>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ValOrErr>;

k::equations! {
    for ExecEntryWithArgs;
    use ValEnvOrErrCtor::*;
    use ValOrErrCtor::*;
    eewa_err: (ErrVEnv(msg), _, _, _, _, _, _) => ErrVal(msg);
    eewa_ok: (OkVEnv(env), body, ret, genv, lst, wq, tbl) =>
        FinishEntryExec(ExecBlock(body, env, genv, lst, wq, ret, tbl), ret);
}

#[k::function(total, internal)]
pub fn FinishEntryExec(res: Term<ExecStmtRes>, ret: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for FinishEntryExec;
    use ExecStmtResCtor::*;
    use WitnessQueueCtor::*;
    use ValOrErrCtor::*;

    fee_err: (ExsErr(msg), _) => ErrVal(msg);
    fee_ret_ok: (ExsRet(v, _, WqNil()), ret) => CoerceVal(v, ret);
    fee_ret_leftover: (ExsRet(_, _, WqCons(_, _, _)), _) =>
        ErrVal("unconsumed witness values in @witnesses");
    fee_cont_ok: (ExsCont(_, _, WqNil()), ret) => CoerceVal(UnitVal(), ret);
    fee_cont_leftover: (ExsCont(_, _, WqCons(_, _, _)), _) =>
        ErrVal("unconsumed witness values in @witnesses");
}

// ============================================================================
// Statement execution (patterns, loops, blocks, ledger assignments)
// ============================================================================

#[k::function(total, internal)]
pub fn BindPatVal(pat: Term<CompactPat>, val: Term<CVal>, env: Term<ValEnv>) -> Term<ValEnvOrErr>;

k::equations! {
    for BindPatVal;
    use crate::syntax::stmts::CompactPatSyntax::*;
    use ValEnvCtor::*;
    use ValEnvOrErrCtor::*;
    bpv_id: (PatId(id), v, env) => OkVEnv(VEnvCons(IdToStr(id), v, env));
    bpv_tup: (PatTuple(es), CValCtor::VTuple(vs), env) => BindPatValTuple(es, vs, env);
    bpv_st: (PatStruct(fs), CValCtor::VStruct(fvs), env) => BindPatValStruct(fs, fvs, env);
    #[k::equation(owise)]
    bpv_err: (_, _, _) => ErrVEnv("pattern destructuring value mismatch");
}

#[k::function(total, internal)]
pub fn BindPatValTuple(
    es: Term<PatElems>,
    vs: Term<CValList>,
    env: Term<ValEnv>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindPatValTuple;
    use crate::syntax::stmts::PatElemsSyntax::*;
    use CValListCtor::*;
    use ValEnvOrErrCtor::*;
    bpvt_cc: (Cons(p, pt), ValCons(v, vt), env) =>
        BindPatValTupleThen(BindPatVal(p, v, env), pt, vt);
    bpvt_cn: (Cons(_, _), ValNil(), _) => ErrVEnv("tuple pattern length mismatch");
    #[k::equation(owise)]
    bpvt_single: (p, vs, env) => BindPatValTupleLast(p, vs, env);
}

#[k::function(total, internal)]
pub fn BindPatValTupleThen(
    res: Term<ValEnvOrErr>,
    pt: Term<PatElems>,
    vt: Term<CValList>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindPatValTupleThen;
    use ValEnvOrErrCtor::*;
    bpvtt_err: (ErrVEnv(msg), _, _) => ErrVEnv(msg);
    bpvtt_ok: (OkVEnv(env), pt, vt) => BindPatValTuple(pt, vt, env);
}

#[k::function(total, internal)]
pub fn BindPatValTupleLast(
    p: Term<CompactPat>,
    vs: Term<CValList>,
    env: Term<ValEnv>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindPatValTupleLast;
    use CValListCtor::*;
    use ValEnvOrErrCtor::*;
    bpvtl_ok: (p, ValCons(v, ValNil()), env) => BindPatVal(p, v, env);
    #[k::equation(owise)]
    bpvtl_err: (_, _, _) => ErrVEnv("tuple pattern length mismatch");
}

#[k::function(total, internal)]
pub fn BindPatValStruct(
    fs: Term<StructPatElems>,
    fvs: Term<CFieldValList>,
    env: Term<ValEnv>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindPatValStruct;
    use crate::syntax::stmts::StructPatElemsSyntax::*;
    bpvs_cons: (Cons(h, t), fvs, env) =>
        BindPatValStructThen(BindOneStructPatVal(h, fvs, env), t, fvs);
    #[k::equation(owise)]
    bpvs_single: (f, fvs, env) => BindOneStructPatVal(f, fvs, env);
}

#[k::function(total, internal)]
pub fn BindPatValStructThen(
    res: Term<ValEnvOrErr>,
    rest: Term<StructPatElems>,
    fvs: Term<CFieldValList>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindPatValStructThen;
    use ValEnvOrErrCtor::*;
    bpvst_err: (ErrVEnv(msg), _, _) => ErrVEnv(msg);
    bpvst_ok: (OkVEnv(env), rest, fvs) => BindPatValStruct(rest, fvs, env);
}

#[k::function(total, internal)]
pub fn BindOneStructPatVal(
    f: Term<StructPatField>,
    fvs: Term<CFieldValList>,
    env: Term<ValEnv>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindOneStructPatVal;
    use crate::syntax::stmts::StructPatFieldSyntax::*;
    bospv_short: (SpShort(id), fvs, env) =>
        BindFoundStructFieldVal(
            FieldValLookup(IdToStr(id), fvs),
            crate::syntax::stmts::CompactPatSyntax::PatId(id),
            env,
        );
    bospv_bind: (SpBind(id, pat), fvs, env) =>
        BindFoundStructFieldVal(FieldValLookup(IdToStr(id), fvs), pat, env);
}

#[k::function(total, internal)]
pub fn BindFoundStructFieldVal(
    found: Term<OptVal>,
    pat: Term<CompactPat>,
    env: Term<ValEnv>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindFoundStructFieldVal;
    use OptValCtor::*;
    use ValEnvOrErrCtor::*;
    bfsfv_no: (NoVal(), _, _) => ErrVEnv("missing struct field at runtime");
    bfsfv_yes: (SomeVal(v), pat, env) => BindPatVal(pat, v, env);
}

#[k::function(total, internal)]
pub fn ExecBlock(
    blk: Term<CompactBlock>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecBlock;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use ExecStmtResCtor::*;
    eb_empty: (EmptyBlock(), env, _, lst, wq, _, _) => ExsCont(env, lst, wq);
    eb_nonempty: (Block(seq), env, genv, lst, wq, ret, tbl) =>
        ExecStmtSeq(seq, env, genv, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecStmtSeq(
    seq: Term<StmtSeq>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecStmtSeq;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    ess_cons: (Cons(h, t), env, genv, lst, wq, ret, tbl) =>
        ExecStmtThen(ExecStmt(h, env, genv, lst, wq, ret, tbl), t, genv, ret, tbl);
    #[k::equation(owise)]
    ess_single: (s, env, genv, lst, wq, ret, tbl) => ExecStmt(s, env, genv, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecStmtThen(
    first: Term<ExecStmtRes>,
    rest: Term<StmtSeq>,
    genv: Term<GenericEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecStmtThen;
    use ExecStmtResCtor::*;
    est_err: (ExsErr(msg), _, _, _, _) => ExsErr(msg);
    est_ret: (ExsRet(v, lst, wq), _, _, _, _) => ExsRet(v, lst, wq);
    est_cont: (ExsCont(env, lst, wq), rest, genv, ret, tbl) =>
        ExecStmtSeq(rest, env, genv, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecStmt(
    stmt: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecStmt;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    use crate::syntax::stmts::IfStmtSyntax::*;
    use DeclTableCtor::*;
    use ExecStmtResCtor::*;

    es_ci: (ConstInfer(pat, init), env, genv, lst, wq, _, tbl) =>
        ExecConstInfer(pat, ExecExpr(init, env, genv, lst, wq, tbl), env);
    es_ct: (ConstTyped(pat, ty, init), env, genv, lst, wq, _, Decls(td, m, l, c, w, cr, std)) =>
        ExecConstTyped(
            pat,
            ResolveValueType(ty, genv, td, std),
            ExecExpr(init, env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)),
            env,
        );
    es_ru: (ReturnUnit(), _, _, lst, wq, _, _) => ExsRet(UnitVal(), lst, wq);
    es_rv: (ReturnVal(e), env, genv, lst, wq, ret, tbl) =>
        ExecReturnVal(ExecExpr(e, env, genv, lst, wq, tbl), ret);
    es_as: (AssignStmt(target, rhs), env, genv, lst, wq, _, tbl) =>
        ExecAssignOp(
            EvalLedgerPath(target, env, genv, lst, wq, tbl),
            "write",
            rhs,
            env,
            genv,
            tbl,
        );
    es_aa: (AddAssignStmt(target, rhs), env, genv, lst, wq, _, tbl) =>
        ExecAssignOp(
            EvalLedgerPath(target, env, genv, lst, wq, tbl),
            "increment",
            rhs,
            env,
            genv,
            tbl,
        );
    es_sa: (SubAssignStmt(target, rhs), env, genv, lst, wq, _, tbl) =>
        ExecAssignOp(
            EvalLedgerPath(target, env, genv, lst, wq, tbl),
            "decrement",
            rhs,
            env,
            genv,
            tbl,
        );
    es_fr: (ForRangeStmt(id, lo, hi, body), env, genv, lst, wq, ret, tbl) =>
        ExecForRangeInit(
            IdToStr(id),
            ResolveTSize(lo, genv),
            ResolveTSize(hi, genv),
            body,
            env,
            genv,
            lst,
            wq,
            ret,
            tbl,
        );
    es_fe: (ForEachStmt(id, iter, body), env, genv, lst, wq, ret, tbl) =>
        ExecForEachInit(
            IdToStr(id),
            ExecExpr(iter, env, genv, lst, wq, tbl),
            body,
            env,
            genv,
            ret,
            tbl,
        );
    es_ex: (ExprStmt(e), env, genv, lst, wq, _, tbl) =>
        ExecExprStmt(ExecExpr(e, env, genv, lst, wq, tbl), env);
    es_bk: (BlockStmt(b), env, genv, lst, wq, ret, tbl) =>
        ExecRestoreScope(ExecBlock(b, env, genv, lst, wq, ret, tbl), env);
    es_if: (IfOnly(c, t), env, genv, lst, wq, ret, tbl) =>
        ExecIfOnly(ExecExpr(c, env, genv, lst, wq, tbl), t, env, genv, ret, tbl);
    es_ife: (IfElse(c, t, e), env, genv, lst, wq, ret, tbl) =>
        ExecIfElse(ExecExpr(c, env, genv, lst, wq, tbl), t, e, env, genv, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecConstInfer(
    pat: Term<CompactPat>,
    res: Term<ExecExprRes>,
    env: Term<ValEnv>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecConstInfer;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    eci_err: (_, ExErr(msg), _) => ExsErr(msg);
    eci_ok: (pat, ExOk(v, lst, wq), env) => WrapBindPatStmt(BindPatVal(pat, v, env), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecConstTyped(
    pat: Term<CompactPat>,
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
    ect_ok: (pat, OkTy(t), ExOk(v, lst, wq), env) =>
        ExecConstTypedCoerced(pat, CoerceVal(v, t), env, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecConstTypedCoerced(
    pat: Term<CompactPat>,
    res: Term<ValOrErr>,
    env: Term<ValEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecConstTypedCoerced;
    use ValOrErrCtor::*;
    use ExecStmtResCtor::*;
    ectc_err: (_, ErrVal(msg), _, _, _) => ExsErr(msg);
    ectc_ok: (pat, OkVal(v), env, lst, wq) => WrapBindPatStmt(BindPatVal(pat, v, env), lst, wq);
}

#[k::function(total, internal)]
pub fn WrapBindPatStmt(
    res: Term<ValEnvOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecStmtRes>;

k::equations! {
    for WrapBindPatStmt;
    use ValEnvOrErrCtor::*;
    use ExecStmtResCtor::*;
    wbps_err: (ErrVEnv(msg), _, _) => ExsErr(msg);
    wbps_ok: (OkVEnv(env), lst, wq) => ExsCont(env, lst, wq);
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
    res: Term<ValOrErr>,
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
pub fn ExecForRangeInit(
    name: Term<String>,
    lo: Term<IntOrErr>,
    hi: Term<IntOrErr>,
    body: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecForRangeInit;
    use IntOrErrCtor::*;
    use ExecStmtResCtor::*;
    efri_elo: (_, ErrInt(msg), _, _, _, _, _, _, _, _) => ExsErr(msg);
    efri_ehi: (_, OkInt(_), ErrInt(msg), _, _, _, _, _, _, _) => ExsErr(msg);
    efri_ok: (name, OkInt(a), OkInt(b), body, env, genv, lst, wq, ret, tbl) =>
        ExecForRangeLoop(name, a, b, body, env, genv, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecForRangeLoop(
    name: Term<String>,
    cur: Term<Int>,
    end: Term<Int>,
    body: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes> {
    if cur >= end {
        ExecStmtResCtor::ExsCont(env, lst, wq)
    } else {
        ExecForRangeNext(
            ExecStmt(
                body,
                ValEnvCtor::VEnvCons(name, CValCtor::VUint(cur), env),
                genv,
                lst,
                wq,
                ret,
                tbl,
            ),
            name,
            cur + 1,
            end,
            body,
            env,
            genv,
            ret,
            tbl,
        )
    }
}

#[k::function(total, internal)]
pub fn ExecForRangeNext(
    step: Term<ExecStmtRes>,
    name: Term<String>,
    next: Term<Int>,
    end: Term<Int>,
    body: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecForRangeNext;
    use ExecStmtResCtor::*;
    efrn_err: (ExsErr(msg), _, _, _, _, _, _, _, _) => ExsErr(msg);
    efrn_ret: (ExsRet(v, lst, wq), _, _, _, _, _, _, _, _) => ExsRet(v, lst, wq);
    efrn_cont: (ExsCont(_, lst, wq), name, next, end, body, env, genv, ret, tbl) =>
        ExecForRangeLoop(name, next, end, body, env, genv, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecForEachInit(
    name: Term<String>,
    iter: Term<ExecExprRes>,
    body: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecForEachInit;
    use ExecExprResCtor::*;
    use CValCtor::*;
    use ExecStmtResCtor::*;
    efei_err: (_, ExErr(msg), _, _, _, _, _) => ExsErr(msg);
    efei_ok: (name, ExOk(VTuple(vs), lst, wq), body, env, genv, ret, tbl) =>
        ExecForEachLoop(name, vs, body, env, genv, lst, wq, ret, tbl);
    #[k::equation(owise)]
    efei_bad: (_, _, _, _, _, _, _) => ExsErr("for-of iterable must evaluate to Vector or Tuple");
}

#[k::function(total, internal)]
pub fn ExecForEachLoop(
    name: Term<String>,
    vs: Term<CValList>,
    body: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecForEachLoop;
    use CValListCtor::*;
    use ExecStmtResCtor::*;
    efel_nil: (_, ValNil(), _, env, _, lst, wq, _, _) => ExsCont(env, lst, wq);
    efel_cons: (name, ValCons(h, t), body, env, genv, lst, wq, ret, tbl) =>
        ExecForEachNext(
            ExecStmt(
                body,
                ValEnvCtor::VEnvCons(name, h, env),
                genv,
                lst,
                wq,
                ret,
                tbl,
            ),
            name,
            t,
            body,
            env,
            genv,
            ret,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn ExecForEachNext(
    step: Term<ExecStmtRes>,
    name: Term<String>,
    rest: Term<CValList>,
    body: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecForEachNext;
    use ExecStmtResCtor::*;
    efen_err: (ExsErr(msg), _, _, _, _, _, _, _) => ExsErr(msg);
    efen_ret: (ExsRet(v, lst, wq), _, _, _, _, _, _, _) => ExsRet(v, lst, wq);
    efen_cont: (ExsCont(_, lst, wq), name, rest, body, env, genv, ret, tbl) =>
        ExecForEachLoop(name, rest, body, env, genv, lst, wq, ret, tbl);
}

#[k::function(total, internal)]
pub fn ExecExprStmt(res: Term<ExecExprRes>, env: Term<ValEnv>) -> Term<ExecStmtRes>;

k::equations! {
    for ExecExprStmt;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    ees_err: (ExErr(msg), _) => ExsErr(msg);
    ees_ok: (ExOk(_, lst, wq), env) => ExsCont(env, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecRestoreScope(res: Term<ExecStmtRes>, outer: Term<ValEnv>) -> Term<ExecStmtRes>;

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
    genv: Term<GenericEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecIfOnly;
    use ExecExprResCtor::*;
    use CValCtor::*;
    use ExecStmtResCtor::*;
    eio_err: (ExErr(msg), _, _, _, _, _) => ExsErr(msg);
    eio_t: (ExOk(VBool(true), lst, wq), then_s, env, genv, ret, tbl) =>
        ExecRestoreScope(ExecStmt(then_s, env, genv, lst, wq, ret, tbl), env);
    eio_f: (ExOk(VBool(false), lst, wq), _, env, _, _, _) => ExsCont(env, lst, wq);
    #[k::equation(owise)]
    eio_bad: (_, _, _, _, _, _) => ExsErr("if condition did not evaluate to Boolean");
}

#[k::function(total, internal)]
pub fn ExecIfElse(
    cond: Term<ExecExprRes>,
    then_s: Term<CompactStmt>,
    else_s: Term<CompactStmt>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    ret: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecIfElse;
    use ExecExprResCtor::*;
    use CValCtor::*;
    use ExecStmtResCtor::*;
    eie_err: (ExErr(msg), _, _, _, _, _, _) => ExsErr(msg);
    eie_t: (ExOk(VBool(true), lst, wq), then_s, _, env, genv, ret, tbl) =>
        ExecRestoreScope(ExecStmt(then_s, env, genv, lst, wq, ret, tbl), env);
    eie_f: (ExOk(VBool(false), lst, wq), _, else_s, env, genv, ret, tbl) =>
        ExecRestoreScope(ExecStmt(else_s, env, genv, lst, wq, ret, tbl), env);
    #[k::equation(owise)]
    eie_bad: (_, _, _, _, _, _, _) => ExsErr("if condition did not evaluate to Boolean");
}

// ============================================================================
// Chained ledger path evaluation & nested ADT updates
// ============================================================================

#[k::function(total, internal)]
pub fn EvalLedgerPath(
    e: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecPathRes>;

k::equations! {
    for EvalLedgerPath;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use ExecPathResCtor::*;
    use CValListCtor::*;
    elp_var: (VarRef(id), _, _, lst, wq, _) => ExpOk(IdToStr(id), ValNil(), lst, wq);
    elp_lookup: (MethodCall(inner, _, args), env, genv, lst, wq, tbl) =>
        EvalLedgerPathAppend(
            EvalLedgerPath(inner, env, genv, lst, wq, tbl),
            args,
            env,
            genv,
            tbl,
        );
    #[k::equation(owise)]
    elp_err: (_, _, _, _, _, _) => ExpErr("invalid ledger path");
}

#[k::function(total, internal)]
pub fn EvalLedgerPathAppend(
    base: Term<ExecPathRes>,
    args: Term<ArgGroup>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecPathRes>;

k::equations! {
    for EvalLedgerPathAppend;
    use ExecPathResCtor::*;
    elpa_err: (ExpErr(msg), _, _, _, _) => ExpErr(msg);
    elpa_ok: (ExpOk(root, keys, lst, wq), args, env, genv, tbl) =>
        EvalLedgerPathKey(root, keys, ExecArgGroup(args, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn EvalLedgerPathKey(
    root: Term<String>,
    keys: Term<CValList>,
    arg_res: Term<ExecListRes>,
) -> Term<ExecPathRes>;

k::equations! {
    for EvalLedgerPathKey;
    use ExecListResCtor::*;
    use CValListCtor::*;
    use ExecPathResCtor::*;
    elpk_err: (_, _, ExlErr(msg)) => ExpErr(msg);
    elpk_ok: (root, keys, ExlOk(ValCons(k, ValNil()), lst, wq)) =>
        ExpOk(root, ValListAppend(keys, ValCons(k, ValNil())), lst, wq);
    #[k::equation(owise)]
    elpk_bad: (_, _, _) => ExpErr("Map.lookup expects 1 key");
}

#[k::function(total, internal)]
pub fn ExecAssignOp(
    path: Term<ExecPathRes>,
    op: Term<String>,
    rhs: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecAssignOp;
    use ExecPathResCtor::*;
    use ExecStmtResCtor::*;
    eao_err: (ExpErr(msg), _, _, _, _, _) => ExsErr(msg);
    eao_ok: (ExpOk(root, keys, lst, wq), op, rhs, env, genv, tbl) =>
        ExecAssignOpRhs(root, keys, op, ExecExpr(rhs, env, genv, lst, wq, tbl), env, tbl);
}

#[k::function(total, internal)]
pub fn ExecAssignOpRhs(
    root: Term<String>,
    keys: Term<CValList>,
    op: Term<String>,
    rhs: Term<ExecExprRes>,
    env: Term<ValEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecAssignOpRhs;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    eaor_err: (_, _, _, ExErr(msg), _, _) => ExsErr(msg);
    eaor_ok: (root, keys, op, ExOk(v, lst, wq), env, tbl) =>
        ExecExprStmt(
            ApplyLedgerPathOp(root, keys, op, CValListCtor::ValCons(v, CValListCtor::ValNil()), lst, wq, tbl),
            env,
        );
}

#[k::function(total, internal)]
pub fn ApplyLedgerPathOp(
    root: Term<String>,
    keys: Term<CValList>,
    op: Term<String>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes> {
    ApplyLedgerPathFound(
        root,
        LookupLedgerOrKernel(root, tbl),
        keys,
        op,
        args,
        lst,
        wq,
    )
}

#[k::function(total, internal)]
pub fn ApplyLedgerPathFound(
    root: Term<String>,
    found: Term<OptLedger>,
    keys: Term<CValList>,
    op: Term<String>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ApplyLedgerPathFound;
    use OptLedgerCtor::*;
    use CTypeCtor::*;
    use ExecExprResCtor::*;
    alpf_none: (_, NoLed(), _, _, _, _, _) => ExErr("unknown ledger field at runtime");
    alpf_kernel: (_, SomeLed(TKernel(), _), _, op, args, lst, wq) =>
        FinishKernelOp(ExecAdtOp(TKernel(), CValCtor::VKernel(), op, args), lst, wq);
    #[k::equation(owise)]
    alpf_led: (root, SomeLed(ty, _), keys, op, args, lst, wq) =>
        ApplyLedgerStateVal(root, ty, LookupLedgerState(root, lst), keys, op, args, lst, wq);
}

#[k::function(total, internal)]
pub fn FinishKernelOp(
    res: Term<AdtExecRes>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for FinishKernelOp;
    use AdtExecResCtor::*;
    use ExecExprResCtor::*;
    fko_err: (AerErr(msg), _, _) => ExErr(msg);
    fko_ok: (AerOk(ret, _), lst, wq) => ExOk(ret, lst, wq);
}

#[k::function(total, internal)]
pub fn ApplyLedgerStateVal(
    root: Term<String>,
    ty: Term<CType>,
    cur: Term<OptVal>,
    keys: Term<CValList>,
    op: Term<String>,
    args: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ApplyLedgerStateVal;
    use OptValCtor::*;
    use ExecExprResCtor::*;
    alsv_no: (_, _, NoVal(), _, _, _, _, _) => ExErr("uninitialized ledger field");
    alsv_yes: (root, ty, SomeVal(v), keys, op, args, lst, wq) =>
        FinishLedgerPathOp(root, ApplyAtPath(ty, v, keys, op, args), lst, wq);
}

#[k::function(total, internal)]
pub fn FinishLedgerPathOp(
    root: Term<String>,
    res: Term<AdtExecRes>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for FinishLedgerPathOp;
    use AdtExecResCtor::*;
    use ExecExprResCtor::*;
    flpo_err: (_, AerErr(msg), _, _) => ExErr(msg);
    flpo_ok: (root, AerOk(ret, next_v), lst, wq) => ExOk(ret, SetLedgerState(root, next_v, lst), wq);
}

#[k::function(total, internal)]
pub fn ApplyAtPath(
    ty: Term<CType>,
    cur: Term<CVal>,
    keys: Term<CValList>,
    op: Term<String>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ApplyAtPath;
    use CValListCtor::*;
    use CTypeCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    aap_leaf: (ty, cur, ValNil(), op, args) => ExecAdtOp(ty, cur, op, args);
    aap_map: (TMap(_, vt), VMap(es), ValCons(k, kt), op, args) =>
        ApplyAtMapKey(vt, es, k, MapGet(k, es), kt, op, args);
    #[k::equation(owise)]
    aap_err: (_, _, _, _, _) => AerErr("invalid nested ledger lookup path");
}

#[k::function(total, internal)]
pub fn ApplyAtMapKey(
    vt: Term<CType>,
    es: Term<CMapEntryList>,
    k: Term<CVal>,
    found: Term<OptVal>,
    rest: Term<CValList>,
    op: Term<String>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ApplyAtMapKey;
    use OptValCtor::*;
    use AdtExecResCtor::*;
    aamk_no: (_, _, _, NoVal(), _, _, _) => AerErr("nested Map.lookup key not found");
    aamk_yes: (vt, es, k, SomeVal(child), rest, op, args) =>
        RebuildMapAtKey(k, es, ApplyAtPath(vt, child, rest, op, args));
}

#[k::function(total, internal)]
pub fn RebuildMapAtKey(
    k: Term<CVal>,
    es: Term<CMapEntryList>,
    child_res: Term<AdtExecRes>,
) -> Term<AdtExecRes>;

k::equations! {
    for RebuildMapAtKey;
    use AdtExecResCtor::*;
    use CValCtor::*;
    rmak_err: (_, _, AerErr(msg)) => AerErr(msg);
    rmak_ok: (k, es, AerOk(ret, next_child)) => AerOk(ret, VMap(MapPut(k, next_child, es)));
}

// ============================================================================
// Expression execution
// ============================================================================

#[k::function(total, internal)]
pub fn ExecExpr(
    e: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecExpr;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use DeclTableCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;

    ex_nat: (NatLit(n), _, _, lst, wq, _) => ExecNatLit(ParseNat(n), lst, wq);
    ex_true: (true, _, _, lst, wq, _) => ExOk(VBool(true), lst, wq);
    ex_false: (false, _, _, lst, wq, _) => ExOk(VBool(false), lst, wq);
    ex_str: (StrLit(s), _, _, lst, wq, _) => ExOk(VBytes(ParseStrBytes(s)), lst, wq);
    ex_var: (VarRef(id), env, _, lst, wq, _) =>
        ExecVarRef(IdToStr(id), LookupValEnv(IdToStr(id), env), lst, wq);
    ex_tup_empty: (TupleEmpty(), _, _, lst, wq, _) => ExOk(UnitVal(), lst, wq);
    ex_tup_one: (TupleOne(a), env, genv, lst, wq, tbl) =>
        WrapExecTuple(ExecOneTupleArg(a, env, genv, lst, wq, tbl));
    ex_tup_many: (TupleMany(es), env, genv, lst, wq, tbl) =>
        WrapExecTuple(ExecTupleArgPairList(es, env, genv, lst, wq, tbl));
    ex_bytes_empty: (BytesEmpty(), _, _, lst, wq, _) => ExOk(VBytes(CIntListCtor::IntNil()), lst, wq);
    ex_bytes_one: (BytesOne(a), env, genv, lst, wq, tbl) =>
        WrapExecBytes(ExecOneBytesArg(a, env, genv, lst, wq, tbl));
    ex_bytes_many: (BytesMany(es), env, genv, lst, wq, tbl) =>
        WrapExecBytes(ExecBytesArgPairList(es, env, genv, lst, wq, tbl));
    ex_slit_empty: (StructLitEmpty(_), _, _, lst, wq, _) =>
        ExOk(VStruct(CFieldValListCtor::FvNil()), lst, wq);
    ex_slit: (StructLit(id, fs), env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecStructLit(
            ResolveValueType(crate::syntax::types::CompactTypeSyntax::TyNamed(id), genv, td, std),
            fs,
            env,
            genv,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
    ex_gslit_empty: (GenericStructLitEmpty(_, _), _, _, lst, wq, _) =>
        ExOk(VStruct(CFieldValListCtor::FvNil()), lst, wq);
    ex_gslit: (GenericStructLit(id, ga, fs), env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecStructLit(
            ResolveValueType(crate::syntax::types::CompactTypeSyntax::TyApp(id, ga), genv, td, std),
            fs,
            env,
            genv,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
    ex_assert: (AssertExpr(c, _), env, genv, lst, wq, tbl) =>
        ExecAssert(ExecExpr(c, env, genv, lst, wq, tbl));
    ex_disclose: (DiscloseExpr(x), env, genv, lst, wq, tbl) => ExecExpr(x, env, genv, lst, wq, tbl);
    ex_default: (DefaultExpr(ty), _, genv, lst, wq, Decls(td, _, _, _, _, _, std)) =>
        ExecDefault(ResolveValueType(ty, genv, td, std), lst, wq);
    ex_pad: (PadExpr(len, s), _, genv, lst, wq, _) =>
        ExecPad(ResolveTSize(len, genv), ParseStrBytes(s), lst, wq);
    ex_slice: (SliceExpr(len, base, start), env, genv, lst, wq, tbl) =>
        ExecSlice(
            ResolveTSize(len, genv),
            ExecExpr(base, env, genv, lst, wq, tbl),
            start,
            env,
            genv,
            tbl,
        );
    ex_map_one: (MapOne(fun, vec), env, genv, lst, wq, tbl) =>
        ExecMapExpr(fun, WrapSingleVecCol(ExecExpr(vec, env, genv, lst, wq, tbl)), env, genv, tbl);
    ex_map_many: (MapMany(fun, vecs), env, genv, lst, wq, tbl) =>
        ExecMapExpr(fun, ExecVecCols(vecs, env, genv, lst, wq, tbl), env, genv, tbl);
    ex_fold_one: (FoldOne(fun, init, vec), env, genv, lst, wq, tbl) =>
        ExecFoldOneExpr(
            fun,
            ExecExpr(init, env, genv, lst, wq, tbl),
            vec,
            env,
            genv,
            tbl,
        );
    ex_fold_many: (FoldMany(fun, init, vecs), env, genv, lst, wq, tbl) =>
        ExecFoldExpr(
            fun,
            ExecExpr(init, env, genv, lst, wq, tbl),
            vecs,
            env,
            genv,
            tbl,
        );
    ex_idx: (Index(b, i), env, genv, lst, wq, tbl) =>
        ExecIndexBase(ExecExpr(b, env, genv, lst, wq, tbl), i, env, genv, tbl);
    ex_field: (FieldAccess(base, field), env, genv, lst, wq, tbl) =>
        ExecFieldAccess(base, IdToStr(field), env, genv, lst, wq, tbl);
    ex_meth: (MethodCall(base, m, args), env, genv, lst, wq, tbl) =>
        ExecMethodCallPath(
            EvalLedgerPath(base, env, genv, lst, wq, tbl),
            IdToStr(m),
            args,
            env,
            genv,
            tbl,
        );
    ex_call: (Call(id, args), env, genv, lst, wq, tbl) =>
        ExecCallArgs(IdToStr(id), ExecArgGroup(args, env, genv, lst, wq, tbl), tbl);
    ex_gcall: (GenericCall(id, ga, args), env, genv, lst, wq, tbl) =>
        ExecGenericCallArgs(
            IdToStr(id),
            ga,
            ExecArgGroup(args, env, genv, lst, wq, tbl),
            genv,
            tbl,
        );
    ex_not: (Not(x), env, genv, lst, wq, tbl) => ExecNot(ExecExpr(x, env, genv, lst, wq, tbl));
    ex_neg: (Neg(x), env, genv, lst, wq, tbl) => ExecNeg(ExecExpr(x, env, genv, lst, wq, tbl));
    ex_cast: (Cast(x, ty), env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecCastRes(
            ExecExpr(x, env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)),
            ResolveValueType(ty, genv, td, std),
        );
    ex_add: (Add(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 0, env, genv, tbl);
    ex_sub: (Sub(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 1, env, genv, tbl);
    ex_mul: (Mul(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 2, env, genv, tbl);
    ex_lt: (Lt(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 3, env, genv, tbl);
    ex_le: (Le(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 4, env, genv, tbl);
    ex_gt: (Gt(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 5, env, genv, tbl);
    ex_ge: (Ge(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 6, env, genv, tbl);
    ex_eq: (Eq(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 7, env, genv, tbl);
    ex_neq: (Neq(a, b), env, genv, lst, wq, tbl) =>
        ExecBinLhs(ExecExpr(a, env, genv, lst, wq, tbl), b, 8, env, genv, tbl);
    ex_and: (And(a, b), env, genv, lst, wq, tbl) =>
        ExecAnd(ExecExpr(a, env, genv, lst, wq, tbl), b, env, genv, tbl);
    ex_or: (Or(a, b), env, genv, lst, wq, tbl) =>
        ExecOr(ExecExpr(a, env, genv, lst, wq, tbl), b, env, genv, tbl);
    ex_tern: (Ternary(c, t, f), env, genv, lst, wq, tbl) =>
        ExecTernary(ExecExpr(c, env, genv, lst, wq, tbl), t, f, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn ExecNatLit(v: Term<Int>, lst: Term<LedgerState>, wq: Term<WitnessQueue>) -> Term<ExecExprRes> {
    if v <= crate::semantics::values::MaxUintVal() {
        ExecExprResCtor::ExOk(CValCtor::VUint(v), lst, wq)
    } else {
        ExecExprResCtor::ExOk(CValCtor::VField(FrMod(v)), lst, wq)
    }
}

#[k::function(total, internal)]
pub fn ExecVarRef(
    name: Term<String>,
    local: Term<OptVal>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecVarRef;
    use OptValCtor::*;
    use ExecExprResCtor::*;
    evr_local: (_, SomeVal(v), lst, wq) => ExOk(v, lst, wq);
    evr_led: (name, NoVal(), lst, wq) => ExecVarRefLedger(LookupLedgerState(name, lst), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecVarRefLedger(
    found: Term<OptVal>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecVarRefLedger;
    use OptValCtor::*;
    use ExecExprResCtor::*;
    evrl_no: (NoVal(), _, _) => ExErr("unbound runtime variable");
    evrl_yes: (SomeVal(v), lst, wq) => ExOk(v, lst, wq);
}

// ============================================================================
// Tuples, Bytes, Structs, Fields, Pad, Slice execution
// ============================================================================

#[k::function(total, internal)]
pub fn WrapExecTuple(res: Term<ExecListRes>) -> Term<ExecExprRes>;

k::equations! {
    for WrapExecTuple;
    use ExecListResCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;
    wet_err: ExlErr(msg) => ExErr(msg);
    wet_ok: ExlOk(vs, lst, wq) => ExOk(VTuple(vs), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecTupleArgPairList(
    es: Term<TupleArgPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecTupleArgPairList;
    use crate::syntax::exprs::TupleArgPairListSyntax::*;
    etae_cons: (TapCons(h, t), env, genv, lst, wq, tbl) =>
        ExecTupleArgThen(
            ExecOneTupleArg(h, env, genv, lst, wq, tbl),
            t,
            env,
            genv,
            tbl,
        );
    etae_pair: (TapPair(h, last), env, genv, lst, wq, tbl) =>
        ExecTupleArgPairThen(
            ExecOneTupleArg(h, env, genv, lst, wq, tbl),
            last,
            env,
            genv,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn ExecTupleArgThen(
    first: Term<ExecListRes>,
    rest: Term<TupleArgPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecTupleArgThen;
    use ExecListResCtor::*;
    etat_err: (ExlErr(msg), _, _, _, _) => ExlErr(msg);
    etat_ok: (ExlOk(vs1, lst, wq), rest, env, genv, tbl) =>
        AppendExecList(vs1, ExecTupleArgPairList(rest, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecTupleArgPairThen(
    first: Term<ExecListRes>,
    last: Term<TupleArg>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecTupleArgPairThen;
    use ExecListResCtor::*;
    etapt_err: (ExlErr(msg), _, _, _, _) => ExlErr(msg);
    etapt_ok: (ExlOk(vs1, lst, wq), last, env, genv, tbl) =>
        AppendExecList(vs1, ExecOneTupleArg(last, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn AppendExecList(vs1: Term<CValList>, rest: Term<ExecListRes>) -> Term<ExecListRes>;

k::equations! {
    for AppendExecList;
    use ExecListResCtor::*;
    ael_err: (_, ExlErr(msg)) => ExlErr(msg);
    ael_ok: (vs1, ExlOk(vs2, lst, wq)) => ExlOk(ValListAppend(vs1, vs2), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecOneTupleArg(
    a: Term<TupleArg>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecOneTupleArg;
    use crate::syntax::exprs::TupleArgSyntax::*;
    eota_sp: (SpreadArg(e), env, genv, lst, wq, tbl) =>
        UnpackTupleSpread(ExecExpr(e, env, genv, lst, wq, tbl));
    #[k::equation(owise)]
    eota_ex: (e, env, genv, lst, wq, tbl) =>
        WrapSingleExecVal(ExecExpr(e, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn WrapSingleExecVal(res: Term<ExecExprRes>) -> Term<ExecListRes>;

k::equations! {
    for WrapSingleExecVal;
    use ExecExprResCtor::*;
    use ExecListResCtor::*;
    use CValListCtor::*;
    wsev_err: ExErr(msg) => ExlErr(msg);
    wsev_ok: ExOk(v, lst, wq) => ExlOk(ValCons(v, ValNil()), lst, wq);
}

#[k::function(total, internal)]
pub fn UnpackTupleSpread(res: Term<ExecExprRes>) -> Term<ExecListRes>;

k::equations! {
    for UnpackTupleSpread;
    use ExecExprResCtor::*;
    use ExecListResCtor::*;
    use CValCtor::*;
    uts_err: ExErr(msg) => ExlErr(msg);
    uts_ok: ExOk(VTuple(vs), lst, wq) => ExlOk(vs, lst, wq);
    #[k::equation(owise)]
    uts_bad: _ => ExlErr("spread expected tuple or vector value");
}

#[k::function(total, internal)]
pub fn WrapExecBytes(res: Term<ExecIntListRes>) -> Term<ExecExprRes>;

k::equations! {
    for WrapExecBytes;
    use ExecIntListResCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;
    web_err: ExiErr(msg) => ExErr(msg);
    web_ok: ExiOk(bs, lst, wq) => ExOk(VBytes(bs), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecBytesArgPairList(
    es: Term<TupleArgPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecIntListRes>;

k::equations! {
    for ExecBytesArgPairList;
    use crate::syntax::exprs::TupleArgPairListSyntax::*;
    ebae_cons: (TapCons(h, t), env, genv, lst, wq, tbl) =>
        ExecBytesArgThen(
            ExecOneBytesArg(h, env, genv, lst, wq, tbl),
            t,
            env,
            genv,
            tbl,
        );
    ebae_pair: (TapPair(h, last), env, genv, lst, wq, tbl) =>
        ExecBytesArgPairThen(
            ExecOneBytesArg(h, env, genv, lst, wq, tbl),
            last,
            env,
            genv,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn ExecBytesArgThen(
    first: Term<ExecIntListRes>,
    rest: Term<TupleArgPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecIntListRes>;

k::equations! {
    for ExecBytesArgThen;
    use ExecIntListResCtor::*;
    ebat_err: (ExiErr(msg), _, _, _, _) => ExiErr(msg);
    ebat_ok: (ExiOk(bs1, lst, wq), rest, env, genv, tbl) =>
        AppendExecIntList(bs1, ExecBytesArgPairList(rest, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecBytesArgPairThen(
    first: Term<ExecIntListRes>,
    last: Term<TupleArg>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecIntListRes>;

k::equations! {
    for ExecBytesArgPairThen;
    use ExecIntListResCtor::*;
    ebapt_err: (ExiErr(msg), _, _, _, _) => ExiErr(msg);
    ebapt_ok: (ExiOk(bs1, lst, wq), last, env, genv, tbl) =>
        AppendExecIntList(bs1, ExecOneBytesArg(last, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn AppendExecIntList(bs1: Term<CIntList>, rest: Term<ExecIntListRes>) -> Term<ExecIntListRes>;

k::equations! {
    for AppendExecIntList;
    use ExecIntListResCtor::*;
    aeil_err: (_, ExiErr(msg)) => ExiErr(msg);
    aeil_ok: (bs1, ExiOk(bs2, lst, wq)) => ExiOk(IntListAppend(bs1, bs2), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecOneBytesArg(
    a: Term<TupleArg>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecIntListRes>;

k::equations! {
    for ExecOneBytesArg;
    use crate::syntax::exprs::TupleArgSyntax::*;
    eoba_sp: (SpreadArg(e), env, genv, lst, wq, tbl) =>
        UnpackBytesSpread(ExecExpr(e, env, genv, lst, wq, tbl));
    #[k::equation(owise)]
    eoba_ex: (e, env, genv, lst, wq, tbl) =>
        UnpackSingleByte(ExecExpr(e, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn UnpackSingleByte(res: Term<ExecExprRes>) -> Term<ExecIntListRes>;

k::equations! {
    for UnpackSingleByte;
    use ExecExprResCtor::*;
    use ExecIntListResCtor::*;
    use CValCtor::*;
    usb_err: ExErr(msg) => ExiErr(msg);
    usb_ok: ExOk(VUint(b), lst, wq) => CheckSingleByteRange(b, lst, wq);
    #[k::equation(owise)]
    usb_bad: _ => ExiErr("Bytes literal element must be Uint<8>");
}

#[k::function(total, internal)]
pub fn CheckSingleByteRange(
    b: Term<Int>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecIntListRes> {
    if b >= 0 && b <= 255 {
        ExecIntListResCtor::ExiOk(CIntListCtor::IntCons(b, CIntListCtor::IntNil()), lst, wq)
    } else {
        ExecIntListResCtor::ExiErr("byte value out of 0..255 range")
    }
}

#[k::function(total, internal)]
pub fn UnpackBytesSpread(res: Term<ExecExprRes>) -> Term<ExecIntListRes>;

k::equations! {
    for UnpackBytesSpread;
    use ExecExprResCtor::*;
    use ExecIntListResCtor::*;
    use CValCtor::*;
    ubs_err: ExErr(msg) => ExiErr(msg);
    ubs_bytes: ExOk(VBytes(bs), lst, wq) => ExiOk(bs, lst, wq);
    ubs_vec: ExOk(VTuple(vs), lst, wq) => UnpackVecOfBytes(vs, lst, wq);
    #[k::equation(owise)]
    ubs_bad: _ => ExiErr("Bytes spread expected Bytes or Vector<n, Uint<8>>");
}

#[k::function(total, internal)]
pub fn UnpackVecOfBytes(
    vs: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecIntListRes>;

k::equations! {
    for UnpackVecOfBytes;
    use CValListCtor::*;
    use CValCtor::*;
    use ExecIntListResCtor::*;
    uvob_nil: (ValNil(), lst, wq) => ExiOk(CIntListCtor::IntNil(), lst, wq);
    uvob_cons: (ValCons(VUint(b), t), lst, wq) =>
        ConsUnpackedByte(b, UnpackVecOfBytes(t, lst, wq));
    #[k::equation(owise)]
    uvob_bad: (_, _, _) => ExiErr("Bytes spread vector element must be Uint<8>");
}

#[k::function(total, internal)]
pub fn ConsUnpackedByte(b: Term<Int>, rest: Term<ExecIntListRes>) -> Term<ExecIntListRes>;

k::equations! {
    for ConsUnpackedByte;
    use ExecIntListResCtor::*;
    cub_err: (_, ExiErr(msg)) => ExiErr(msg);
    cub_ok: (b, ExiOk(bs, lst, wq)) => ConsUnpackedByteCheck(b, bs, lst, wq);
}

#[k::function(total, internal)]
pub fn ConsUnpackedByteCheck(
    b: Term<Int>,
    bs: Term<CIntList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecIntListRes> {
    if b >= 0 && b <= 255 {
        ExecIntListResCtor::ExiOk(CIntListCtor::IntCons(b, bs), lst, wq)
    } else {
        ExecIntListResCtor::ExiErr("byte value out of 0..255 range")
    }
}

#[k::function(total, internal)]
pub fn ExecStructLit(
    ty: Term<TypeOrErr>,
    fs: Term<StructArgElems>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecStructLit;
    use TypeOrErrCtor::*;
    use CTypeCtor::*;
    use ExecExprResCtor::*;
    esl_err: (ErrTy(msg), _, _, _, _, _, _) => ExErr(msg);
    esl_ok: (OkTy(TStruct(_, fts)), fs, env, genv, lst, wq, tbl) =>
        FinishExecStructLit(
            fts,
            ExecStructArgElems(
                fs,
                fts,
                ExecFieldValResCtor::ExfOk(CFieldValListCtor::FvNil(), 0, lst, wq),
                env,
                genv,
                tbl,
            ),
        );
    #[k::equation(owise)]
    esl_bad: (_, _, _, _, _, _, _) => ExErr("expected struct type");
}

#[k::function(total, internal)]
pub fn ExecStructArgElems(
    es: Term<StructArgElems>,
    fts: Term<CFieldTyList>,
    acc: Term<ExecFieldValRes>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecFieldValRes>;

k::equations! {
    for ExecStructArgElems;
    use crate::syntax::exprs::StructArgElemsSyntax::*;
    esae_cons: (Cons(h, t), fts, acc, env, genv, tbl) =>
        ExecStructArgElems(t, fts, ExecOneStructArg(h, fts, acc, env, genv, tbl), env, genv, tbl);
    #[k::equation(owise)]
    esae_single: (a, fts, acc, env, genv, tbl) => ExecOneStructArg(a, fts, acc, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn ExecOneStructArg(
    a: Term<StructArg>,
    fts: Term<CFieldTyList>,
    acc: Term<ExecFieldValRes>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecFieldValRes>;

k::equations! {
    for ExecOneStructArg;
    use ExecFieldValResCtor::*;
    eosa_err: (_, _, ExfErr(msg), _, _, _) => ExfErr(msg);
    eosa_ok: (a, fts, ExfOk(cur, pos, lst, wq), env, genv, tbl) =>
        ExecOneStructArgOk(a, fts, cur, pos, lst, wq, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn ExecOneStructArgOk(
    a: Term<StructArg>,
    fts: Term<CFieldTyList>,
    cur: Term<CFieldValList>,
    pos: Term<Int>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecFieldValRes>;

k::equations! {
    for ExecOneStructArgOk;
    use crate::syntax::exprs::StructArgSyntax::*;
    use crate::syntax::exprs::TupleArgSyntax::*;
    eosao_spread: (SpreadArg(e), _, _, pos, lst, wq, env, genv, tbl) =>
        ApplyStructSpreadVal(ExecExpr(e, env, genv, lst, wq, tbl), pos);
    eosao_named: (SaNamed(id, e), _, cur, pos, lst, wq, env, genv, tbl) =>
        ApplyStructNamedVal(IdToStr(id), ExecExpr(e, env, genv, lst, wq, tbl), cur, pos);
    #[k::equation(owise)]
    eosao_pos: (e, fts, cur, pos, lst, wq, env, genv, tbl) =>
        ApplyStructNamedVal(
            crate::semantics::check::FieldNameGetAt(fts, pos),
            ExecExpr(e, env, genv, lst, wq, tbl),
            cur,
            pos + 1,
        );
}

#[k::function(total, internal)]
pub fn ApplyStructSpreadVal(res: Term<ExecExprRes>, pos: Term<Int>) -> Term<ExecFieldValRes>;

k::equations! {
    for ApplyStructSpreadVal;
    use ExecExprResCtor::*;
    use ExecFieldValResCtor::*;
    use CValCtor::*;
    assv_err: (ExErr(msg), _) => ExfErr(msg);
    assv_ok: (ExOk(VStruct(fvs), lst, wq), pos) => ExfOk(fvs, pos, lst, wq);
    #[k::equation(owise)]
    assv_bad: (_, _) => ExfErr("struct spread expected struct value");
}

#[k::function(total, internal)]
pub fn ApplyStructNamedVal(
    name: Term<String>,
    res: Term<ExecExprRes>,
    cur: Term<CFieldValList>,
    pos: Term<Int>,
) -> Term<ExecFieldValRes>;

k::equations! {
    for ApplyStructNamedVal;
    use ExecExprResCtor::*;
    use ExecFieldValResCtor::*;
    asnv_err: (_, ExErr(msg), _, _) => ExfErr(msg);
    asnv_ok: (name, ExOk(v, lst, wq), cur, pos) => ExfOk(FieldValSet(name, v, cur), pos, lst, wq);
}

#[k::function(total, internal)]
pub fn FinishExecStructLit(
    fts: Term<CFieldTyList>,
    acc: Term<ExecFieldValRes>,
) -> Term<ExecExprRes>;

k::equations! {
    for FinishExecStructLit;
    use ExecFieldValResCtor::*;
    use ExecExprResCtor::*;
    fesl_err: (_, ExfErr(msg)) => ExErr(msg);
    fesl_ok: (fts, ExfOk(raw, _, lst, wq)) =>
        WrapStructBuildRes(OrderAndCoerceStructFields(fts, raw), lst, wq);
}

#[k::function(total, internal)]
pub fn OrderAndCoerceStructFields(
    fts: Term<CFieldTyList>,
    raw: Term<CFieldValList>,
) -> Term<FieldValListOrErr>;

k::equations! {
    for OrderAndCoerceStructFields;
    use CFieldTyListCtor::*;
    use CFieldValListCtor::*;
    use FieldValListOrErrCtor::*;
    oacsf_nil: (FtNil(), _) => OkFvList(FvNil());
    oacsf_cons: (FtCons(n, ty, t), raw) =>
        ConsFieldValOrErr(
            n,
            CoerceOptFieldVal(FieldValLookup(n, raw), ty),
            OrderAndCoerceStructFields(t, raw),
        );
}

#[k::function(total, internal)]
pub fn CoerceOptFieldVal(found: Term<OptVal>, ty: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for CoerceOptFieldVal;
    use OptValCtor::*;
    use ValOrErrCtor::*;
    cofv_no: (NoVal(), _) => ErrVal("missing struct field value");
    cofv_yes: (SomeVal(v), ty) => CoerceVal(v, ty);
}

#[k::function(total, internal)]
pub fn WrapStructBuildRes(
    res: Term<FieldValListOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for WrapStructBuildRes;
    use FieldValListOrErrCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;
    wsbr_err: (ErrFvList(msg), _, _) => ExErr(msg);
    wsbr_ok: (OkFvList(fvs), lst, wq) => ExOk(VStruct(fvs), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecFieldAccess(
    base: Term<CompactExpr>,
    field: Term<String>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecFieldAccess;
    use crate::syntax::exprs::CompactExprSyntax::*;
    use DeclTableCtor::*;
    efa_var: (VarRef(id), field, env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecFieldAccessVar(
            IdToStr(id),
            field,
            LookupValEnv(IdToStr(id), env),
            LookupTypeDecl(IdToStr(id), td),
            lst,
            wq,
        );
    #[k::equation(owise)]
    efa_expr: (base, field, env, genv, lst, wq, tbl) =>
        ExtractStructField(ExecExpr(base, env, genv, lst, wq, tbl), field);
}

#[k::function(total, internal)]
pub fn ExecFieldAccessVar(
    name: Term<String>,
    field: Term<String>,
    local: Term<OptVal>,
    tdecl: Term<OptTypeDecl>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecFieldAccessVar;
    use OptValCtor::*;
    use OptTypeDeclCtor::*;
    use ExecExprResCtor::*;
    efav_enum: (_, field, NoVal(), SomeEnumTd(_, _, vs), lst, wq) =>
        ExOk(CValCtor::VEnum(NameListIndexOf(field, vs, 0)), lst, wq);
    #[k::equation(owise)]
    efav_struct: (name, field, local, _, lst, wq) =>
        ExtractStructField(ExecVarRef(name, local, lst, wq), field);
}

#[k::function(total, internal)]
pub fn ExtractStructField(res: Term<ExecExprRes>, field: Term<String>) -> Term<ExecExprRes>;

k::equations! {
    for ExtractStructField;
    use ExecExprResCtor::*;
    use CValCtor::*;
    esf_err: (ExErr(msg), _) => ExErr(msg);
    esf_ok: (ExOk(VStruct(fvs), lst, wq), field) =>
        WrapOptFieldVal(FieldValLookup(field, fvs), lst, wq);
    #[k::equation(owise)]
    esf_bad: (_, _) => ExErr("field access requires a struct value");
}

#[k::function(total, internal)]
pub fn WrapOptFieldVal(
    found: Term<OptVal>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for WrapOptFieldVal;
    use OptValCtor::*;
    use ExecExprResCtor::*;
    wofv_no: (NoVal(), _, _) => ExErr("unknown struct field at runtime");
    wofv_yes: (SomeVal(v), lst, wq) => ExOk(v, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecPad(
    len: Term<IntOrErr>,
    bs: Term<CIntList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecPad;
    use IntOrErrCtor::*;
    use ExecExprResCtor::*;
    use CValCtor::*;
    ep_err: (ErrInt(msg), _, _, _) => ExErr(msg);
    ep_ok: (OkInt(n), bs, lst, wq) =>
        ExOk(VBytes(IntListAppend(bs, ZeroBytes(n - IntListLen(bs)))), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecSlice(
    len: Term<IntOrErr>,
    base: Term<ExecExprRes>,
    start_e: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecSlice;
    use IntOrErrCtor::*;
    use ExecExprResCtor::*;
    eslice_el: (ErrInt(msg), _, _, _, _, _) => ExErr(msg);
    eslice_eb: (OkInt(_), ExErr(msg), _, _, _, _) => ExErr(msg);
    eslice_ok: (OkInt(k), ExOk(bv, lst, wq), start_e, env, genv, tbl) =>
        ExecSliceFinish(k, bv, ExecExpr(start_e, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecSliceFinish(k: Term<Int>, bv: Term<CVal>, start: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecSliceFinish;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eslf_err: (_, _, ExErr(msg)) => ExErr(msg);
    eslf_tup: (k, VTuple(vs), ExOk(VUint(s), lst, wq)) =>
        ExOk(VTuple(ValListSlice(vs, s, k)), lst, wq);
    eslf_bytes: (k, VBytes(bs), ExOk(VUint(s), lst, wq)) =>
        ExOk(VBytes(IntListSlice(bs, s, k)), lst, wq);
    #[k::equation(owise)]
    eslf_bad: (_, _, _) => ExErr("slice failed at runtime");
}

// ============================================================================
// Map & Fold execution (single and multi-vector, named & arrow functions)
// ============================================================================

#[k::function(total, internal)]
pub fn ExecVecCols(
    es: Term<ExprPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecVecColsRes>;

k::equations! {
    for ExecVecCols;
    use crate::syntax::exprs::ExprPairListSyntax::*;
    evc_cons: (EpCons(h, t), env, genv, lst, wq, tbl) =>
        ExecVecColsThen(ExecExpr(h, env, genv, lst, wq, tbl), t, env, genv, tbl);
    evc_pair: (EpPair(h, last), env, genv, lst, wq, tbl) =>
        ExecVecColsPairThen(ExecExpr(h, env, genv, lst, wq, tbl), last, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn ExecVecColsPairThen(
    first: Term<ExecExprRes>,
    last: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecVecColsRes>;

k::equations! {
    for ExecVecColsPairThen;
    use ExecExprResCtor::*;
    use ExecVecColsResCtor::*;
    use CValCtor::*;
    evcpt_err: (ExErr(msg), _, _, _, _) => ExvcErr(msg);
    evcpt_ok: (ExOk(VTuple(vs), lst, wq), last, env, genv, tbl) =>
        ConsVecCol(vs, WrapSingleVecCol(ExecExpr(last, env, genv, lst, wq, tbl)));
    #[k::equation(owise)]
    evcpt_bad: (_, _, _, _, _) => ExvcErr("map/fold expected vector value");
}

#[k::function(total, internal)]
pub fn WrapSingleVecCol(res: Term<ExecExprRes>) -> Term<ExecVecColsRes>;

k::equations! {
    for WrapSingleVecCol;
    use ExecExprResCtor::*;
    use ExecVecColsResCtor::*;
    use VecColListCtor::*;
    use CValCtor::*;
    wsvc_err: ExErr(msg) => ExvcErr(msg);
    wsvc_ok: ExOk(VTuple(vs), lst, wq) => ExvcOk(VcCons(vs, VcNil()), lst, wq);
    #[k::equation(owise)]
    wsvc_bad: _ => ExvcErr("map/fold expected vector value");
}

#[k::function(total, internal)]
pub fn ExecVecColsThen(
    first: Term<ExecExprRes>,
    rest: Term<ExprPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecVecColsRes>;

k::equations! {
    for ExecVecColsThen;
    use ExecExprResCtor::*;
    use ExecVecColsResCtor::*;
    use CValCtor::*;
    evct_err: (ExErr(msg), _, _, _, _) => ExvcErr(msg);
    evct_ok: (ExOk(VTuple(vs), lst, wq), rest, env, genv, tbl) =>
        ConsVecCol(vs, ExecVecCols(rest, env, genv, lst, wq, tbl));
    #[k::equation(owise)]
    evct_bad: (_, _, _, _, _) => ExvcErr("map/fold expected vector value");
}

#[k::function(total, internal)]
pub fn ConsVecCol(col: Term<CValList>, rest: Term<ExecVecColsRes>) -> Term<ExecVecColsRes>;

k::equations! {
    for ConsVecCol;
    use ExecVecColsResCtor::*;
    use VecColListCtor::*;
    cvc_err: (_, ExvcErr(msg)) => ExvcErr(msg);
    cvc_ok: (col, ExvcOk(cols, lst, wq)) => ExvcOk(VcCons(col, cols), lst, wq);
}

#[k::function(total, internal)]
pub fn VecColsEmpty(cols: Term<VecColList>) -> Term<Bool>;

k::equations! {
    for VecColsEmpty;
    use VecColListCtor::*;
    use CValListCtor::*;
    vce_nil: VcNil() => true;
    vce_cons: VcCons(ValNil(), _) => true;
    #[k::equation(owise)]
    vce_no: _ => false;
}

#[k::function(total, internal)]
pub fn VecColsHeads(cols: Term<VecColList>) -> Term<CValList>;

k::equations! {
    for VecColsHeads;
    use VecColListCtor::*;
    use CValListCtor::*;
    vch_nil: VcNil() => ValNil();
    vch_cons: VcCons(ValCons(h, _), t) => ValCons(h, VecColsHeads(t));
    #[k::equation(owise)]
    vch_empty: _ => ValNil();
}

#[k::function(total, internal)]
pub fn VecColsTails(cols: Term<VecColList>) -> Term<VecColList>;

k::equations! {
    for VecColsTails;
    use VecColListCtor::*;
    use CValListCtor::*;
    vct_nil: VcNil() => VcNil();
    vct_cons: VcCons(ValCons(_, ct), t) => VcCons(ct, VecColsTails(t));
    #[k::equation(owise)]
    vct_empty: _ => VcNil();
}

#[k::function(total, internal)]
pub fn ExecMapExpr(
    fun: Term<FunExpr>,
    cols: Term<ExecVecColsRes>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecMapExpr;
    use ExecVecColsResCtor::*;
    use ExecExprResCtor::*;
    eme_err: (_, ExvcErr(msg), _, _, _) => ExErr(msg);
    eme_ok: (fun, ExvcOk(cols, lst, wq), env, genv, tbl) =>
        WrapExecTuple(ExecMapLoop(fun, cols, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecMapLoop(
    fun: Term<FunExpr>,
    cols: Term<VecColList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes> {
    if VecColsEmpty(cols) {
        ExecListResCtor::ExlOk(CValListCtor::ValNil(), lst, wq)
    } else {
        ExecMapStep(
            ExecFunCall(fun, VecColsHeads(cols), env, genv, lst, wq, tbl),
            fun,
            VecColsTails(cols),
            env,
            genv,
            tbl,
        )
    }
}

#[k::function(total, internal)]
pub fn ExecMapStep(
    step: Term<ExecExprRes>,
    fun: Term<FunExpr>,
    rest: Term<VecColList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecMapStep;
    use ExecExprResCtor::*;
    use ExecListResCtor::*;
    ems_err: (ExErr(msg), _, _, _, _, _) => ExlErr(msg);
    ems_ok: (ExOk(v, lst, wq), fun, rest, env, genv, tbl) =>
        ConsExecVal(v, ExecMapLoop(fun, rest, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecFoldOneExpr(
    fun: Term<FunExpr>,
    init: Term<ExecExprRes>,
    vec: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecFoldOneExpr;
    use ExecExprResCtor::*;
    efoe_err: (_, ExErr(msg), _, _, _, _) => ExErr(msg);
    efoe_ok: (fun, ExOk(acc, lst, wq), vec, env, genv, tbl) =>
        ExecFoldWithCols(fun, acc, WrapSingleVecCol(ExecExpr(vec, env, genv, lst, wq, tbl)), env, genv, tbl);
}

#[k::function(total, internal)]
pub fn ExecFoldExpr(
    fun: Term<FunExpr>,
    init: Term<ExecExprRes>,
    vecs: Term<ExprPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecFoldExpr;
    use ExecExprResCtor::*;
    efe_err: (_, ExErr(msg), _, _, _, _) => ExErr(msg);
    efe_ok: (fun, ExOk(acc, lst, wq), vecs, env, genv, tbl) =>
        ExecFoldWithCols(fun, acc, ExecVecCols(vecs, env, genv, lst, wq, tbl), env, genv, tbl);
}

#[k::function(total, internal)]
pub fn ExecFoldWithCols(
    fun: Term<FunExpr>,
    acc: Term<CVal>,
    cols: Term<ExecVecColsRes>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecFoldWithCols;
    use ExecVecColsResCtor::*;
    use ExecExprResCtor::*;
    efwc_err: (_, _, ExvcErr(msg), _, _, _) => ExErr(msg);
    efwc_ok: (fun, acc, ExvcOk(cols, lst, wq), env, genv, tbl) =>
        ExecFoldLoop(fun, acc, cols, env, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecFoldLoop(
    fun: Term<FunExpr>,
    acc: Term<CVal>,
    cols: Term<VecColList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes> {
    if VecColsEmpty(cols) {
        ExecExprResCtor::ExOk(acc, lst, wq)
    } else {
        ExecFoldStep(
            ExecFunCall(
                fun,
                CValListCtor::ValCons(acc, VecColsHeads(cols)),
                env,
                genv,
                lst,
                wq,
                tbl,
            ),
            fun,
            VecColsTails(cols),
            env,
            genv,
            tbl,
        )
    }
}

#[k::function(total, internal)]
pub fn ExecFoldStep(
    step: Term<ExecExprRes>,
    fun: Term<FunExpr>,
    rest: Term<VecColList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecFoldStep;
    use ExecExprResCtor::*;
    efs_err: (ExErr(msg), _, _, _, _, _) => ExErr(msg);
    efs_ok: (ExOk(next_acc, lst, wq), fun, rest, env, genv, tbl) =>
        ExecFoldLoop(fun, next_acc, rest, env, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecFunCall(
    fun: Term<FunExpr>,
    args: Term<CValList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecFunCall;
    use crate::syntax::exprs::FunExprSyntax::*;
    use ExecListResCtor::*;
    use DeclTableCtor::*;

    efc_ref: (FnRef(id), args, _, _, lst, wq, tbl) =>
        ExecCallArgs(IdToStr(id), ExlOk(args, lst, wq), tbl);
    efc_gref: (FnGenericRef(id, ga), args, _, genv, lst, wq, tbl) =>
        ExecGenericCallArgs(IdToStr(id), ga, ExlOk(args, lst, wq), genv, tbl);
    efc_ae: (FnArrowExpr(ps, body), args, env, genv, lst, wq, tbl) =>
        ExecArrowExpr(BindArrowParamVals(ps, args, env, genv, tbl), body, genv, lst, wq, tbl);
    efc_ate: (FnArrowTypedExpr(ps, ret, body), args, env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecArrowTypedExpr(
            BindArrowParamVals(ps, args, env, genv, Decls(td, m, l, c, w, cr, std)),
            ResolveValueType(ret, genv, td, std),
            body,
            genv,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
    efc_ab: (FnArrowBlock(ps, body), args, env, genv, lst, wq, tbl) =>
        ExecArrowBlockUntyped(
            BindArrowParamVals(ps, args, env, genv, tbl),
            body,
            genv,
            lst,
            wq,
            tbl,
        );
    efc_atb: (FnArrowTypedBlock(ps, ret, body), args, env, genv, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecArrowTypedBlock(
            BindArrowParamVals(ps, args, env, genv, Decls(td, m, l, c, w, cr, std)),
            ResolveValueType(ret, genv, td, std),
            body,
            genv,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn BindArrowParamVals(
    ps: Term<ArrowParamGroup>,
    args: Term<CValList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindArrowParamVals;
    use crate::syntax::exprs::ArrowParamGroupSyntax::*;
    use CValListCtor::*;
    use ValEnvOrErrCtor::*;
    bapv_empty: (EmptyArrowParams(), ValNil(), env, _, _) => OkVEnv(env);
    bapv_args: (ArrowParams(es), args, env, genv, tbl) =>
        BindArrowParamElemsVals(es, args, env, genv, tbl);
    #[k::equation(owise)]
    bapv_arity: (_, _, _, _, _) => ErrVEnv("arrow argument count mismatch");
}

#[k::function(total, internal)]
pub fn BindArrowParamElemsVals(
    es: Term<ArrowParamElems>,
    args: Term<CValList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindArrowParamElemsVals;
    use crate::syntax::exprs::ArrowParamElemsSyntax::*;
    use CValListCtor::*;
    use ValEnvOrErrCtor::*;
    bapev_cc: (Cons(p, pt), ValCons(v, vt), env, genv, tbl) =>
        BindOneArrowParamVal(
            p,
            v,
            BindArrowParamElemsVals(pt, vt, env, genv, tbl),
            genv,
            tbl,
        );
    bapev_cn: (Cons(_, _), ValNil(), _, _, _) => ErrVEnv("arrow argument count mismatch");
    #[k::equation(owise)]
    bapev_single: (p, args, env, genv, tbl) => BindArrowParamLastVal(p, args, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn BindArrowParamLastVal(
    p: Term<ArrowParam>,
    args: Term<CValList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindArrowParamLastVal;
    use CValListCtor::*;
    use ValEnvOrErrCtor::*;
    baplv_ok: (p, ValCons(v, ValNil()), env, genv, tbl) =>
        BindOneArrowParamVal(p, v, OkVEnv(env), genv, tbl);
    #[k::equation(owise)]
    baplv_err: (_, _, _, _, _) => ErrVEnv("arrow argument count mismatch");
}

#[k::function(total, internal)]
pub fn BindOneArrowParamVal(
    p: Term<ArrowParam>,
    v: Term<CVal>,
    rest: Term<ValEnvOrErr>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindOneArrowParamVal;
    use crate::syntax::exprs::ArrowParamSyntax::*;
    use DeclTableCtor::*;
    use ValEnvCtor::*;
    use ValEnvOrErrCtor::*;
    boapv_err: (_, _, ErrVEnv(msg), _, _) => ErrVEnv(msg);
    boapv_u: (ApUntyped(id), v, OkVEnv(env), _, _) => OkVEnv(VEnvCons(IdToStr(id), v, env));
    boapv_t: (ApTyped(id, ty), v, OkVEnv(env), genv, Decls(td, _, _, _, _, _, std)) =>
        BindOneArrowParamCoerced(IdToStr(id), v, ResolveValueType(ty, genv, td, std), env);
}

#[k::function(total, internal)]
pub fn BindOneArrowParamCoerced(
    name: Term<String>,
    v: Term<CVal>,
    ty: Term<TypeOrErr>,
    env: Term<ValEnv>,
) -> Term<ValEnvOrErr>;

k::equations! {
    for BindOneArrowParamCoerced;
    use TypeOrErrCtor::*;
    use ValEnvOrErrCtor::*;
    boapc_err: (_, _, ErrTy(msg), _) => ErrVEnv(msg);
    boapc_ok: (name, v, OkTy(t), env) => ConsVEnvOrErr(name, CoerceVal(v, t), OkVEnv(env));
}

#[k::function(total, internal)]
pub fn ExecArrowExpr(
    env_res: Term<ValEnvOrErr>,
    body: Term<CompactExpr>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecArrowExpr;
    use ValEnvOrErrCtor::*;
    use ExecExprResCtor::*;
    eae_err: (ErrVEnv(msg), _, _, _, _, _) => ExErr(msg);
    eae_ok: (OkVEnv(env), body, genv, lst, wq, tbl) => ExecExpr(body, env, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecArrowTypedExpr(
    env_res: Term<ValEnvOrErr>,
    rty: Term<TypeOrErr>,
    body: Term<CompactExpr>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecArrowTypedExpr;
    use ValEnvOrErrCtor::*;
    use TypeOrErrCtor::*;
    use ExecExprResCtor::*;
    eate_ee: (ErrVEnv(msg), _, _, _, _, _, _) => ExErr(msg);
    eate_et: (OkVEnv(_), ErrTy(msg), _, _, _, _, _) => ExErr(msg);
    eate_ok: (OkVEnv(env), OkTy(t), body, genv, lst, wq, tbl) =>
        CoerceExecExpr(ExecExpr(body, env, genv, lst, wq, tbl), t);
}

#[k::function(total, internal)]
pub fn CoerceExecExpr(res: Term<ExecExprRes>, ty: Term<CType>) -> Term<ExecExprRes>;

k::equations! {
    for CoerceExecExpr;
    use ExecExprResCtor::*;
    cee_err: (ExErr(msg), _) => ExErr(msg);
    cee_ok: (ExOk(v, lst, wq), ty) => WrapValOrErrExec(CoerceVal(v, ty), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecArrowBlockUntyped(
    env_res: Term<ValEnvOrErr>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecArrowBlockUntyped;
    use ValEnvOrErrCtor::*;
    use ExecExprResCtor::*;
    eabu_err: (ErrVEnv(msg), _, _, _, _, _) => ExErr(msg);
    eabu_ok: (OkVEnv(env), body, genv, lst, wq, tbl) =>
        FinishArrowBlockUntyped(ExecArrowBlockRaw(body, env, genv, lst, wq, tbl));
}

/// Execute an unannotated arrow block without forcing return coercion.
#[k::function(total, internal)]
pub fn ExecArrowBlockRaw(
    blk: Term<CompactBlock>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecArrowBlockRaw;
    use crate::syntax::stmts::CompactBlockSyntax::*;
    use ExecStmtResCtor::*;
    eabr_empty: (EmptyBlock(), env, _, lst, wq, _) => ExsCont(env, lst, wq);
    eabr_nonempty: (Block(seq), env, genv, lst, wq, tbl) =>
        ExecArrowSeqRaw(seq, env, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecArrowSeqRaw(
    seq: Term<StmtSeq>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecArrowSeqRaw;
    use crate::syntax::stmts::StmtSeqSyntax::*;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    easr_ret: (ReturnVal(e), env, genv, lst, wq, tbl) =>
        WrapRawReturn(ExecExpr(e, env, genv, lst, wq, tbl));
    easr_cons: (Cons(h, t), env, genv, lst, wq, tbl) =>
        ExecArrowSeqRawCons(h, t, env, genv, lst, wq, tbl);
    #[k::equation(owise)]
    easr_single: (s, env, genv, lst, wq, tbl) =>
        ExecStmt(s, env, genv, lst, wq, CTypeCtor::TTuple(CTypeListCtor::TyNil()), tbl);
}

#[k::function(total, internal)]
pub fn ExecArrowSeqRawCons(
    h: Term<CompactStmt>,
    t: Term<StmtSeq>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecArrowSeqRawCons;
    use crate::syntax::stmts::NonIfStmtSyntax::*;
    easrc_ret: (ReturnVal(e), _, env, genv, lst, wq, tbl) =>
        WrapRawReturn(ExecExpr(e, env, genv, lst, wq, tbl));
    #[k::equation(owise)]
    easrc_other: (h, t, env, genv, lst, wq, tbl) =>
        ExecArrowSeqRawThen(
            ExecStmt(h, env, genv, lst, wq, CTypeCtor::TTuple(CTypeListCtor::TyNil()), tbl),
            t,
            genv,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn WrapRawReturn(res: Term<ExecExprRes>) -> Term<ExecStmtRes>;

k::equations! {
    for WrapRawReturn;
    use ExecExprResCtor::*;
    use ExecStmtResCtor::*;
    wrr_err: ExErr(msg) => ExsErr(msg);
    wrr_ok: ExOk(v, lst, wq) => ExsRet(v, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecArrowSeqRawThen(
    first: Term<ExecStmtRes>,
    rest: Term<StmtSeq>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecStmtRes>;

k::equations! {
    for ExecArrowSeqRawThen;
    use ExecStmtResCtor::*;
    easrt_err: (ExsErr(msg), _, _, _) => ExsErr(msg);
    easrt_ret: (ExsRet(v, lst, wq), _, _, _) => ExsRet(v, lst, wq);
    easrt_cont: (ExsCont(env, lst, wq), rest, genv, tbl) =>
        ExecArrowSeqRaw(rest, env, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn FinishArrowBlockUntyped(res: Term<ExecStmtRes>) -> Term<ExecExprRes>;

k::equations! {
    for FinishArrowBlockUntyped;
    use ExecStmtResCtor::*;
    use ExecExprResCtor::*;
    fabu_err: ExsErr(msg) => ExErr(msg);
    fabu_ret: ExsRet(v, lst, wq) => ExOk(v, lst, wq);
    fabu_cont: ExsCont(_, lst, wq) => ExOk(UnitVal(), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecArrowTypedBlock(
    env_res: Term<ValEnvOrErr>,
    rty: Term<TypeOrErr>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecArrowTypedBlock;
    use ValEnvOrErrCtor::*;
    use TypeOrErrCtor::*;
    use ExecExprResCtor::*;
    eatb_ee: (ErrVEnv(msg), _, _, _, _, _, _) => ExErr(msg);
    eatb_et: (OkVEnv(_), ErrTy(msg), _, _, _, _, _) => ExErr(msg);
    eatb_ok: (OkVEnv(env), OkTy(r), body, genv, lst, wq, tbl) =>
        FinishHelperExec(ExecBlock(body, env, genv, lst, wq, r, tbl), r);
}

// ============================================================================
// Standard expressions: assert, default, index, method, call, generic call, ops
// ============================================================================

#[k::function(total, internal)]
pub fn ExecAssert(res: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecAssert;
    use ExecExprResCtor::*;
    use CValCtor::*;
    ea_err: ExErr(msg) => ExErr(msg);
    ea_t: ExOk(VBool(true), lst, wq) => ExOk(UnitVal(), lst, wq);
    ea_f: ExOk(VBool(false), _, _) => ExErr("assertion failed");
    #[k::equation(owise)]
    ea_bad: _ => ExErr("assert condition did not evaluate to Boolean");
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
    ed_err: (ErrTy(msg), _, _) => ExErr(msg);
    ed_ok: (OkTy(t), lst, wq) => ExOk(DefaultVal(t), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecNot(res: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecNot;
    use ExecExprResCtor::*;
    use CValCtor::*;
    en_err: ExErr(msg) => ExErr(msg);
    en_ok: ExOk(VBool(b), lst, wq) => ExOk(VBool(!b), lst, wq);
    #[k::equation(owise)]
    en_bad: _ => ExErr("logical ! expected Boolean");
}

#[k::function(total, internal)]
pub fn ExecNeg(res: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecNeg;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eneg_err: ExErr(msg) => ExErr(msg);
    eneg_f: ExOk(VField(x), lst, wq) => ExOk(VField(FrNeg(x)), lst, wq);
    eneg_u: ExOk(VUint(x), lst, wq) => ExOk(VField(FrNeg(x)), lst, wq);
    #[k::equation(owise)]
    eneg_bad: _ => ExErr("unary - expected Field");
}

#[k::function(total, internal)]
pub fn ExecCastRes(res: Term<ExecExprRes>, dst: Term<TypeOrErr>) -> Term<ExecExprRes>;

k::equations! {
    for ExecCastRes;
    use ExecExprResCtor::*;
    use TypeOrErrCtor::*;
    ecr_ev: (ExErr(msg), _) => ExErr(msg);
    ecr_et: (ExOk(_, _, _), ErrTy(msg)) => ExErr(msg);
    ecr_ok: (ExOk(v, lst, wq), OkTy(t)) => WrapValOrErrExec(EvalCast(v, t), lst, wq);
}

#[k::function(total, internal)]
pub fn WrapValOrErrExec(
    res: Term<ValOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for WrapValOrErrExec;
    use ValOrErrCtor::*;
    use ExecExprResCtor::*;
    wvoee_err: (ErrVal(msg), _, _) => ExErr(msg);
    wvoee_ok: (OkVal(v), lst, wq) => ExOk(v, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecBinLhs(
    lhs: Term<ExecExprRes>,
    rhs_e: Term<CompactExpr>,
    op: Term<Int>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecBinLhs;
    use ExecExprResCtor::*;
    ebl_err: (ExErr(msg), _, _, _, _, _) => ExErr(msg);
    ebl_ok: (ExOk(lv, lst, wq), rhs_e, op, env, genv, tbl) =>
        ExecBinRhs(lv, ExecExpr(rhs_e, env, genv, lst, wq, tbl), op);
}

#[k::function(total, internal)]
pub fn ExecBinRhs(lv: Term<CVal>, rhs: Term<ExecExprRes>, op: Term<Int>) -> Term<ExecExprRes>;

k::equations! {
    for ExecBinRhs;
    use ExecExprResCtor::*;
    ebr_err: (_, ExErr(msg), _) => ExErr(msg);
    ebr_ok: (lv, ExOk(rv, lst, wq), op) => WrapValOrErrExec(EvalBinOp(lv, rv, op), lst, wq);
}

#[k::function(total, internal)]
pub fn EvalBinOp(a: Term<CVal>, b: Term<CVal>, op: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for EvalBinOp;
    use CValCtor::*;
    use ValOrErrCtor::*;

    ebo_eq: (x, y, 7) => OkVal(VBool(ValEq(x, y)));
    ebo_neq: (x, y, 8) => OkVal(VBool(!ValEq(x, y)));
    ebo_add_ff: (VField(x), VField(y), 0) => OkVal(VField(FrAdd(x, y)));
    ebo_add_fu: (VField(x), VUint(y), 0) => OkVal(VField(FrAdd(x, y)));
    ebo_add_uf: (VUint(x), VField(y), 0) => OkVal(VField(FrAdd(x, y)));
    ebo_add_uu: (VUint(x), VUint(y), 0) => OkVal(VUint(x + y));
    ebo_sub_ff: (VField(x), VField(y), 1) => OkVal(VField(FrSub(x, y)));
    ebo_sub_fu: (VField(x), VUint(y), 1) => OkVal(VField(FrSub(x, y)));
    ebo_sub_uf: (VUint(x), VField(y), 1) => OkVal(VField(FrSub(x, y)));
    ebo_sub_uu: (VUint(x), VUint(y), 1) => EvalUintSub(x, y);
    ebo_mul_ff: (VField(x), VField(y), 2) => OkVal(VField(FrMul(x, y)));
    ebo_mul_fu: (VField(x), VUint(y), 2) => OkVal(VField(FrMul(x, y)));
    ebo_mul_uf: (VUint(x), VField(y), 2) => OkVal(VField(FrMul(x, y)));
    ebo_mul_uu: (VUint(x), VUint(y), 2) => OkVal(VUint(x * y));
    ebo_lt: (VUint(x), VUint(y), 3) => OkVal(VBool(x < y));
    ebo_le: (VUint(x), VUint(y), 4) => OkVal(VBool(x <= y));
    ebo_gt: (VUint(x), VUint(y), 5) => OkVal(VBool(x > y));
    ebo_ge: (VUint(x), VUint(y), 6) => OkVal(VBool(x >= y));
    #[k::equation(owise)]
    ebo_err: (_, _, _) => ErrVal("invalid binary operation operands");
}

#[k::function(total, internal)]
pub fn EvalUintSub(a: Term<Int>, b: Term<Int>) -> Term<ValOrErr> {
    if a < b {
        ValOrErrCtor::ErrVal("Uint subtraction underflow")
    } else {
        ValOrErrCtor::OkVal(CValCtor::VUint(a - b))
    }
}

#[k::function(total, internal)]
pub fn ExecAnd(
    lhs: Term<ExecExprRes>,
    rhs_e: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecAnd;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eand_err: (ExErr(msg), _, _, _, _) => ExErr(msg);
    eand_f: (ExOk(VBool(false), lst, wq), _, _, _, _) => ExOk(VBool(false), lst, wq);
    eand_t: (ExOk(VBool(true), lst, wq), rhs_e, env, genv, tbl) =>
        ExecExpr(rhs_e, env, genv, lst, wq, tbl);
    #[k::equation(owise)]
    eand_bad: (_, _, _, _, _) => ExErr("logical && expected Boolean");
}

#[k::function(total, internal)]
pub fn ExecOr(
    lhs: Term<ExecExprRes>,
    rhs_e: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecOr;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eor_err: (ExErr(msg), _, _, _, _) => ExErr(msg);
    eor_t: (ExOk(VBool(true), lst, wq), _, _, _, _) => ExOk(VBool(true), lst, wq);
    eor_f: (ExOk(VBool(false), lst, wq), rhs_e, env, genv, tbl) =>
        ExecExpr(rhs_e, env, genv, lst, wq, tbl);
    #[k::equation(owise)]
    eor_bad: (_, _, _, _, _) => ExErr("logical || expected Boolean");
}

#[k::function(total, internal)]
pub fn ExecTernary(
    cond: Term<ExecExprRes>,
    then_e: Term<CompactExpr>,
    else_e: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecTernary;
    use ExecExprResCtor::*;
    use CValCtor::*;
    et_err: (ExErr(msg), _, _, _, _, _) => ExErr(msg);
    et_t: (ExOk(VBool(true), lst, wq), then_e, _, env, genv, tbl) =>
        ExecExpr(then_e, env, genv, lst, wq, tbl);
    et_f: (ExOk(VBool(false), lst, wq), _, else_e, env, genv, tbl) =>
        ExecExpr(else_e, env, genv, lst, wq, tbl);
    #[k::equation(owise)]
    et_bad: (_, _, _, _, _, _) => ExErr("ternary condition expected Boolean");
}

#[k::function(total, internal)]
pub fn ExecIndexBase(
    base: Term<ExecExprRes>,
    idx_e: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecIndexBase;
    use ExecExprResCtor::*;
    eib_err: (ExErr(msg), _, _, _, _) => ExErr(msg);
    eib_ok: (ExOk(bv, lst, wq), idx_e, env, genv, tbl) =>
        ExecIndexVal(bv, ExecExpr(idx_e, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecIndexVal(bv: Term<CVal>, idx: Term<ExecExprRes>) -> Term<ExecExprRes>;

k::equations! {
    for ExecIndexVal;
    use ExecExprResCtor::*;
    use CValCtor::*;
    eiv_err: (_, ExErr(msg)) => ExErr(msg);
    eiv_tup: (VTuple(vs), ExOk(VUint(i), lst, wq)) => WrapValOrErrExec(ValListGet(vs, i), lst, wq);
    eiv_bytes: (VBytes(bs), ExOk(VUint(i), lst, wq)) => ExecBytesIndex(bs, i, lst, wq);
    #[k::equation(owise)]
    eiv_bad: (_, _) => ExErr("invalid indexing operation");
}

#[k::function(total, internal)]
pub fn ExecBytesIndex(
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
pub fn ExecArgGroup(
    args: Term<ArgGroup>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecArgGroup;
    use crate::syntax::exprs::ArgGroupSyntax::*;
    use ExecListResCtor::*;
    use CValListCtor::*;
    eag_empty: (EmptyArgs(), _, _, lst, wq, _) => ExlOk(ValNil(), lst, wq);
    eag_one: (OneArg(e), env, genv, lst, wq, tbl) =>
        WrapSingleExecVal(ExecExpr(e, env, genv, lst, wq, tbl));
    eag_many: (ManyArgs(es), env, genv, lst, wq, tbl) =>
        ExecExprPairList(es, env, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecExprPairList(
    es: Term<ExprPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecExprPairList;
    use crate::syntax::exprs::ExprPairListSyntax::*;
    eee_cons: (EpCons(h, t), env, genv, lst, wq, tbl) =>
        ExecExprPairListThen(ExecExpr(h, env, genv, lst, wq, tbl), t, env, genv, tbl);
    eee_pair: (EpPair(h, last), env, genv, lst, wq, tbl) =>
        ExecExprPairLastThen(ExecExpr(h, env, genv, lst, wq, tbl), last, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn ExecExprPairListThen(
    first: Term<ExecExprRes>,
    rest: Term<ExprPairList>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecExprPairListThen;
    use ExecExprResCtor::*;
    use ExecListResCtor::*;
    eeet_err: (ExErr(msg), _, _, _, _) => ExlErr(msg);
    eeet_ok: (ExOk(v, lst, wq), rest, env, genv, tbl) =>
        ConsExecVal(v, ExecExprPairList(rest, env, genv, lst, wq, tbl));
}

#[k::function(total, internal)]
pub fn ExecExprPairLastThen(
    first: Term<ExecExprRes>,
    last: Term<CompactExpr>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecListRes>;

k::equations! {
    for ExecExprPairLastThen;
    use ExecExprResCtor::*;
    use ExecListResCtor::*;
    eeplt_err: (ExErr(msg), _, _, _, _) => ExlErr(msg);
    eeplt_ok: (ExOk(v, lst, wq), last, env, genv, tbl) =>
        ConsExecVal(v, WrapSingleExecVal(ExecExpr(last, env, genv, lst, wq, tbl)));
}

#[k::function(total, internal)]
pub fn ConsExecVal(v: Term<CVal>, rest: Term<ExecListRes>) -> Term<ExecListRes>;

k::equations! {
    for ConsExecVal;
    use ExecListResCtor::*;
    use CValListCtor::*;
    cev_err: (_, ExlErr(msg)) => ExlErr(msg);
    cev_ok: (v, ExlOk(vs, lst, wq)) => ExlOk(ValCons(v, vs), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecMethodCallPath(
    path: Term<ExecPathRes>,
    method: Term<String>,
    args: Term<ArgGroup>,
    env: Term<ValEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecMethodCallPath;
    use ExecPathResCtor::*;
    use ExecExprResCtor::*;
    emcp_err: (ExpErr(msg), _, _, _, _, _) => ExErr(msg);
    emcp_ok: (ExpOk(root, keys, lst, wq), m, args, env, genv, tbl) =>
        ExecMethodCallArgs(root, keys, m, ExecArgGroup(args, env, genv, lst, wq, tbl), tbl);
}

#[k::function(total, internal)]
pub fn ExecMethodCallArgs(
    root: Term<String>,
    keys: Term<CValList>,
    method: Term<String>,
    args: Term<ExecListRes>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecMethodCallArgs;
    use ExecListResCtor::*;
    use ExecExprResCtor::*;
    emca_err: (_, _, _, ExlErr(msg), _) => ExErr(msg);
    emca_ok: (root, keys, m, ExlOk(vals, lst, wq), tbl) =>
        ApplyLedgerPathOp(root, keys, m, vals, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn ExecCallArgs(
    name: Term<String>,
    args: Term<ExecListRes>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCallArgs;
    use ExecListResCtor::*;
    use DeclTableCtor::*;
    use ExecExprResCtor::*;
    eca_err: (_, ExlErr(msg), _) => ExErr(msg);
    eca_ok: (name, ExlOk(vals, lst, wq), Decls(td, m, l, c, wits, cirs, std)) =>
        ExecCallFound(
            name,
            LookupCircuit(name, cirs),
            LookupWitness(name, wits),
            vals,
            lst,
            wq,
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn ExecCallFound(
    name: Term<String>,
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    vals: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecCallFound;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use DeclTableCtor::*;
    use ExecExprResCtor::*;

    ecf_wit: (name, NoCir(), SomeWit(_, _, _, _), _, lst, wq, _) => PopWitness(name, wq, lst);
    ecf_cir: (_, SomeCir(_, _, _, ps, ret, body, cg), _, vals, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecHelperCircuitResolved(
            ResolveParams(ps, cg, td, std),
            ResolveValueType(ret, cg, td, std),
            vals,
            body,
            cg,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
    #[k::equation(owise)]
    ecf_none: (_, _, _, _, _, _, _) => ExErr("unknown circuit or witness at runtime");
}

#[k::function(total, internal)]
pub fn ExecGenericCallArgs(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    args: Term<ExecListRes>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecGenericCallArgs;
    use ExecListResCtor::*;
    use DeclTableCtor::*;
    use ExecExprResCtor::*;
    egca_err: (_, _, ExlErr(msg), _, _) => ExErr(msg);
    egca_ok: (name, ga, ExlOk(vals, lst, wq), genv, Decls(td, m, l, c, wits, cirs, std)) =>
        ExecGenericCallFound(
            name,
            ga,
            LookupCircuit(name, cirs),
            LookupWitness(name, wits),
            vals,
            genv,
            lst,
            wq,
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn ExecGenericCallFound(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    vals: Term<CValList>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecGenericCallFound;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use DeclTableCtor::*;

    egcf_wit: (name, _, NoCir(), SomeWit(_, _, _, _), _, _, lst, wq, _) => PopWitness(name, wq, lst);
    egcf_cir: (_, ga, SomeCir(_, _, gps, ps, ret, body, cg), _, vals, genv, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecGenericCircuitBound(
            BindGenericArgs(gps, ga, genv, cg, td, std, 32),
            ps,
            ret,
            body,
            vals,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
    #[k::equation(owise)]
    egcf_std: (name, ga, _, _, vals, genv, lst, wq, Decls(td, _, _, _, _, _, std)) =>
        ExecStdlibGenericCall(name, ga, vals, genv, td, std, lst, wq);
}

#[k::function(total, internal)]
pub fn ExecGenericCircuitBound(
    bound: Term<GenericEnvOrErr>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    body: Term<CompactBlock>,
    vals: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecGenericCircuitBound;
    use GenericEnvOrErrCtor::*;
    use DeclTableCtor::*;
    use ExecExprResCtor::*;
    egcb_err: (ErrGEnv(msg), _, _, _, _, _, _, _) => ExErr(msg);
    egcb_ok: (OkGEnv(inst_env), ps, ret, body, vals, lst, wq, Decls(td, m, l, c, w, cr, std)) =>
        ExecHelperCircuitResolved(
            ResolveParams(ps, inst_env, td, std),
            ResolveValueType(ret, inst_env, td, std),
            vals,
            body,
            inst_env,
            lst,
            wq,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn ExecStdlibGenericCall(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    vals: Term<CValList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes> {
    if name.eq::<String>("some") {
        ExecStdlibSome(vals, lst, wq)
    } else if name.eq::<String>("none") {
        ExecStdlibNone(gargs, genv, td, std, lst, wq)
    } else if name.eq::<String>("left") {
        ExecStdlibEither(true, gargs, vals, genv, td, std, lst, wq)
    } else if name.eq::<String>("right") {
        ExecStdlibEither(false, gargs, vals, genv, td, std, lst, wq)
    } else {
        ExecExprResCtor::ExErr("unknown generic callable at runtime")
    }
}

#[k::function(total, internal)]
pub fn ExecStdlibSome(
    vals: Term<CValList>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecStdlibSome;
    use CValListCtor::*;
    use ExecExprResCtor::*;
    ess_ok: (ValCons(v, ValNil()), lst, wq) => ExOk(MakeMaybeVal(true, v), lst, wq);
    #[k::equation(owise)]
    ess_err: (_, _, _) => ExErr("some expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecStdlibNone(
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecStdlibNone;
    use crate::syntax::types::GenericArgListSyntax::*;
    use ExecExprResCtor::*;
    esn_go: (GArgs(a), genv, td, std, lst, wq) =>
        ExecStdlibNoneTy(ResolveGenericArgAsValueType(a, genv, td, std, 32), lst, wq);
    #[k::equation(owise)]
    esn_err: (_, _, _, _, _, _) => ExErr("none expects 1 type argument");
}

#[k::function(total, internal)]
pub fn ExecStdlibNoneTy(
    ty: Term<TypeOrErr>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecStdlibNoneTy;
    use TypeOrErrCtor::*;
    use ExecExprResCtor::*;
    esnt_err: (ErrTy(msg), _, _) => ExErr(msg);
    esnt_ok: (OkTy(t), lst, wq) => ExOk(MakeMaybeVal(false, DefaultVal(t)), lst, wq);
}

#[k::function(total, internal)]
pub fn ExecStdlibEither(
    is_left: Term<Bool>,
    gargs: Term<GenericArgList>,
    vals: Term<CValList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecStdlibEither;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use CValListCtor::*;
    use ExecExprResCtor::*;
    esei_ok: (il, GArgs(Cons(a, b)), ValCons(v, ValNil()), genv, td, std, lst, wq) =>
        ExecStdlibEitherBuild(
            il,
            ResolveGenericArgAsValueType(a, genv, td, std, 32),
            ResolveGenericArgAsValueType(b, genv, td, std, 32),
            v,
            lst,
            wq,
        );
    #[k::equation(owise)]
    esei_err: (_, _, _, _, _, _, _, _) => ExErr("left/right invalid arguments");
}

#[k::function(total, internal)]
pub fn ExecStdlibEitherBuild(
    is_left: Term<Bool>,
    ta: Term<TypeOrErr>,
    tb: Term<TypeOrErr>,
    v: Term<CVal>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecStdlibEitherBuild;
    use TypeOrErrCtor::*;
    use CFieldValListCtor::*;
    use CValCtor::*;
    use ExecExprResCtor::*;
    eseib_ea: (_, ErrTy(msg), _, _, _, _) => ExErr(msg);
    eseib_eb: (_, OkTy(_), ErrTy(msg), _, _, _) => ExErr(msg);
    eseib_l: (true, OkTy(_), OkTy(b), v, lst, wq) =>
        ExOk(
            VStruct(FvCons("is_left", VBool(true), FvCons("left", v, FvCons("right", DefaultVal(b), FvNil())))),
            lst,
            wq,
        );
    eseib_r: (false, OkTy(a), OkTy(_), v, lst, wq) =>
        ExOk(
            VStruct(FvCons("is_left", VBool(false), FvCons("left", DefaultVal(a), FvCons("right", v, FvNil())))),
            lst,
            wq,
        );
}

#[k::function(total, internal)]
pub fn PopWitness(
    expected: Term<String>,
    wq: Term<WitnessQueue>,
    lst: Term<LedgerState>,
) -> Term<ExecExprRes>;

k::equations! {
    for PopWitness;
    use WitnessQueueCtor::*;
    use ExecExprResCtor::*;
    pw_empty: (_, WqNil(), _) => ExErr("missing witness value in @witnesses");
    pw_cons: (exp, WqCons(actual, val, rest), lst) => PopWitnessCheck(exp, actual, val, rest, lst);
}

#[k::function(total, internal)]
pub fn PopWitnessCheck(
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
pub fn ExecHelperCircuitResolved(
    ps: Term<ParamSigListOrErr>,
    ret: Term<TypeOrErr>,
    vals: Term<CValList>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecHelperCircuitResolved;
    use ParamSigListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use ExecExprResCtor::*;
    ehcr_ep: (ErrPs(msg), _, _, _, _, _, _, _) => ExErr(msg);
    ehcr_er: (OkPs(_), ErrTy(msg), _, _, _, _, _, _) => ExErr(msg);
    ehcr_ok: (OkPs(params), OkTy(rty), vals, body, genv, lst, wq, tbl) =>
        ExecHelperWithEnv(BindCallArgs(vals, params), body, rty, genv, lst, wq, tbl);
}

#[k::function(total, internal)]
pub fn BindCallArgs(vals: Term<CValList>, params: Term<ParamSigList>) -> Term<ValEnvOrErr>;

k::equations! {
    for BindCallArgs;
    use CValListCtor::*;
    use ParamSigListCtor::*;
    use ValEnvCtor::*;
    use ValEnvOrErrCtor::*;
    bca_nil: (ValNil(), PsNil()) => OkVEnv(VEnvNil());
    bca_cons: (ValCons(v, vt), PsCons(pn, pty, pt)) =>
        ConsVEnvOrErr(pn, CoerceVal(v, pty), BindCallArgs(vt, pt));
    #[k::equation(owise)]
    bca_arity: (_, _) => ErrVEnv("helper circuit argument count mismatch");
}

#[k::function(total, internal)]
pub fn ExecHelperWithEnv(
    env_res: Term<ValEnvOrErr>,
    body: Term<CompactBlock>,
    ret: Term<CType>,
    genv: Term<GenericEnv>,
    lst: Term<LedgerState>,
    wq: Term<WitnessQueue>,
    tbl: Term<DeclTable>,
) -> Term<ExecExprRes>;

k::equations! {
    for ExecHelperWithEnv;
    use ValEnvOrErrCtor::*;
    use ExecExprResCtor::*;
    ehwe_err: (ErrVEnv(msg), _, _, _, _, _, _) => ExErr(msg);
    ehwe_ok: (OkVEnv(env), body, ret, genv, lst, wq, tbl) =>
        FinishHelperExec(ExecBlock(body, env, genv, lst, wq, ret, tbl), ret);
}

#[k::function(total, internal)]
pub fn FinishHelperExec(res: Term<ExecStmtRes>, ret: Term<CType>) -> Term<ExecExprRes>;

k::equations! {
    for FinishHelperExec;
    use ExecStmtResCtor::*;
    use ExecExprResCtor::*;
    fhe_err: (ExsErr(msg), _) => ExErr(msg);
    fhe_ret: (ExsRet(v, lst, wq), ret) => WrapValOrErrExec(CoerceVal(v, ret), lst, wq);
    fhe_cont: (ExsCont(_, lst, wq), ret) => WrapValOrErrExec(CoerceVal(UnitVal(), ret), lst, wq);
}
