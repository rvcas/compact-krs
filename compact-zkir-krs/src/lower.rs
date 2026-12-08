//! Full Compact → ZKIR v3.1 lowering (`LowerEntry`) and cross-layer semantic
//! equivalence driver (`LowerAndEvalEntry`).
//!
//! Lowers checked M2.1 + M2.2 Compact entry circuits into `zkir_krs::ir::ZIrCircuit`
//! using path-condition SSA guards (`CondSelect`, guarded `Assert`, guarded
//! `PrivateInput`, guarded `Uint` subtraction/casts) so untaken branches never fail
//! in-circuit constraints or consume private witness transcript entries.

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use compact_krs::semantics::decls_env::{
    DeclTable, DeclTableCtor, LookupCircuit, LookupWitness, OptCircuit, OptCircuitCtor, OptWitness,
    OptWitnessCtor, ParamSigList, ParamSigListCtor, ParamSigListOrErr, ParamSigListOrErrCtor,
    ResolveParams,
};
use compact_krs::semantics::exec::{
    BindTestArgs, BuildWitnessQueue, ValEnvOrErr, ValEnvOrErrCtor, WitnessQueueCtor,
    WitnessQueueOrErr, WitnessQueueOrErrCtor,
};
use compact_krs::semantics::type_res::{
    BindGenericArgs, GenericEnv, GenericEnvOrErr, GenericEnvOrErrCtor, LookupTypeDecl, OptTypeDecl,
    OptTypeDeclCtor, ResolveGenericArgAsValueType, ResolveTSize, ResolveValueType, TypeDeclEnv,
};
use compact_krs::semantics::values::{
    CFieldTyList, CFieldTyListCtor, CType, CTypeCtor, CTypeList, CTypeListCtor, CVal, FieldTyLookup,
    IdToStr, IntListLen, IntOrErr, IntOrErrCtor, JoinTypes, NameListIndexOf, OptType, OptTypeCtor,
    ParseNat, ParseStrBytes, PeelNewType, RepeatType, TypeListAppend, TypeListLen, TypeOrErr,
    TypeOrErrCtor, ValOrErr, ValOrErrCtor, ZeroBytes,
};
use compact_krs::syntax::decls::ParamGroup;
use compact_krs::syntax::envelope::{TestArgGroup, WitnessGroup};
use compact_krs::syntax::exprs::{
    ArgGroup, ArgGroupSyntax, ArrowParam, ArrowParamElems, ArrowParamElemsSyntax, ArrowParamGroup,
    ArrowParamGroupSyntax, ArrowParamSyntax, CompactExpr, CompactExprSyntax, ExprPairList,
    ExprPairListSyntax, FunExpr, FunExprSyntax, StructArg, StructArgElems, StructArgElemsSyntax,
    StructArgSyntax, TupleArg, TupleArgPairList, TupleArgPairListSyntax, TupleArgSyntax,
};
use compact_krs::syntax::stmts::{
    CompactBlock, CompactBlockSyntax, CompactPat, CompactPatSyntax, CompactStmt, IfStmtSyntax,
    NonIfStmt, NonIfStmtSyntax, PatElems, PatElemsSyntax, StmtSeq, StmtSeqSyntax, StructPatElems,
    StructPatElemsSyntax, StructPatField, StructPatFieldSyntax,
};
use compact_krs::syntax::types::{
    CompactType, GenericArgElemsSyntax, GenericArgList, GenericArgListSyntax,
};
use zkir_krs::ir::{
    EvalZIrCircuit, RenderZkirJson, ZIrCircuit, ZIrCircuitCtor, ZIrEvalRes, ZIrEvalResCtor,
    ZIrInputList, ZIrInputListCtor, ZIrInstrCtor, ZIrInstrListCtor, ZIrIntList, ZIrIntsOrErr,
    ZIrIntsOrErrCtor, ZIrOp, ZIrOpCtor, ZIrRepeatNativeTypes,
};

use crate::lower_ops::{
    ConstBytesToWVal, LowerAdd, LowerCast, LowerCmp, LowerIndexWVal, LowerMul, LowerSliceWVal,
    LowerSub, PackWValBytes, UnpackWBytesToElems, WValListOnlyRes, WValListOnlyResCtor,
};
use crate::wire::{
    AllocInputWVal, AllocPrivateWVal, AppendCInts, AppendZIrInputs, CondSelectWVal,
    ConsWValListRes, DecodeFrsToCVal, DefaultWVal, EmitCondSelect, EmitGuardedAssert, EmitNeg,
    EmitNot, EncodeEntryArgs, EncodeWitnessQueue, EqWVal, FlattenWVal, GuardAnd, GuardNot,
    InputBindRes, InputBindResCtor, LEnv, LEnvCtor, LState, LStateCtor, LookupLEnv, OpRes,
    OpResCtor, OptWBinding, OptWBindingCtor, PushInstr, ReverseZIrInstrs, UpdateLEnv, WFieldList,
    WFieldListCtor, WFieldListRes, WFieldListResCtor, WFieldLookup, WFieldSet, WVal, WValCtor,
    WValList, WValListAppend, WValListCtor, WValListLen, WValListRes, WValListResCtor, WValRes,
    WValResCtor, WireCount, WrapOpAsWAtom,
};

// ============================================================================
// Statement, column, and entry lowering result sorts
// ============================================================================

k::sorts! {
    LEnvOrErr: KResult;
    LStmtRes: KResult;
    LParamsRes: KResult;
    WColList: KResult;
    WColsRes: KResult;
    LowerCircuitRes: KResult;
    LowerEvalRes: KResult;
}

#[k::constructors(sort = LEnvOrErr, result = k::KResult, internal)]
pub enum LEnvOrErrCtor {
    #[k::syntax("#okLEnv ( {env} , {st} )")]
    OkLEnv { env: LEnv, st: LState },
    #[k::syntax("#errLEnv ( {msg} )")]
    ErrLEnv { msg: String },
}

/// Result of lowering a statement or block under a path guard.
///
/// Tracks:
/// - `env`: updated lexical environment,
/// - `active`: guard for subsequent statements in the current block (`outer_guard && !ret_flag`),
/// - `ret_flag`: 0/1 wire indicating whether a `return` executed on the active path,
/// - `ret_val`: accumulated return wire value (merged across branches via `CondSelect`),
/// - `st`: SSA lowering state.
#[k::constructors(sort = LStmtRes, result = k::KResult, internal)]
pub enum LStmtResCtor {
    #[k::syntax("#lsOk ( {env} , {active} , {ret_flag} , {ret_val} , {st} )")]
    LsOk {
        env: LEnv,
        active: ZIrOp,
        ret_flag: ZIrOp,
        ret_val: WVal,
        st: LState,
    },
    #[k::syntax("#lsErr ( {msg} )")]
    LsErr { msg: String },
}

#[k::constructors(sort = LParamsRes, result = k::KResult, internal)]
pub enum LParamsResCtor {
    #[k::syntax("#lpOk ( {env} , {inputs} , {st} )")]
    LpOk { env: LEnv, inputs: ZIrInputList, st: LState },
}

#[k::constructors(sort = WColList, result = k::KResult, internal)]
pub enum WColListCtor {
    #[k::syntax("#wcNil")]
    WcNil(),
    #[k::syntax("#wcCons ( {col} , {ety} , {tail} )")]
    WcCons { col: WValList, ety: CType, tail: WColList },
}

#[k::constructors(sort = WColsRes, result = k::KResult, internal)]
pub enum WColsResCtor {
    #[k::syntax("#wcsOk ( {cols} , {st} )")]
    WcsOk { cols: WColList, st: LState },
    #[k::syntax("#wcsErr ( {msg} )")]
    WcsErr { msg: String },
}

#[k::constructors(sort = LowerCircuitRes, result = k::KResult, internal)]
pub enum LowerCircuitResCtor {
    #[k::syntax("#lcOk ( {circ} , {params} , {ret_ty} )")]
    LcOk { circ: ZIrCircuit, params: ParamSigList, ret_ty: CType },
    #[k::syntax("#lcErr ( {msg} )")]
    LcErr { msg: String },
}

#[k::constructors(sort = LowerEvalRes, result = k::KResult, internal)]
pub enum LowerEvalResCtor {
    #[k::syntax("#leOk ( {val} , {zkir_json} )")]
    LeOk { val: CVal, zkir_json: String },
    #[k::syntax("#leErr ( {msg} , {zkir_json} )")]
    LeErr { msg: String, zkir_json: String },
}

// ============================================================================
// Pattern binding & environment merging across branches
// ============================================================================

#[k::function(total, internal)]
pub fn BindLPat(
    pat: Term<CompactPat>,
    w: Term<WVal>,
    ty: Term<CType>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPat;
    use CompactPatSyntax::*;
    use LEnvCtor::*;
    use LEnvOrErrCtor::*;

    blp_id: (PatId(id), w, ty, env, st) => OkLEnv(LEnvCons(IdToStr(id), w, ty, env), st);
    blp_tup: (PatTuple(ps), w, ty, env, st) => BindLPatTuple(ps, w, PeelNewType(ty), env, st);
    blp_st: (PatStruct(fs), w, ty, env, st) => BindLPatStruct(fs, w, PeelNewType(ty), env, st);
}

#[k::function(total, internal)]
pub fn BindLPatTuple(
    ps: Term<PatElems>,
    w: Term<WVal>,
    ty: Term<CType>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatTuple;
    use WValCtor::*;
    use CTypeCtor::*;
    use LEnvOrErrCtor::*;

    blpt_tup: (ps, WTuple(ws), TTuple(ts), env, st) => BindLPatElems(ps, ws, ts, env, st);
    blpt_vec: (ps, WTuple(ws), TVector(n, ety), env, st) =>
        BindLPatElems(ps, ws, RepeatType(n, ety), env, st);
    #[k::equation(owise)]
    blpt_err: (_, _, _, _, _) => ErrLEnv("tuple pattern on non-tuple value");
}

#[k::function(total, internal)]
pub fn BindLPatElems(
    ps: Term<PatElems>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatElems;
    use PatElemsSyntax::*;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use LEnvOrErrCtor::*;

    blpe_cons: (Cons(p, pt), WCons(w, wt), TyCons(ty, tt), env, st) =>
        BindLPatElemsNext(BindLPat(p, w, ty, env, st), pt, wt, tt);
    blpe_cons_nw: (Cons(_, _), WNil(), _, _, _) => ErrLEnv("tuple pattern arity mismatch");
    blpe_cons_nt: (Cons(_, _), WCons(_, _), TyNil(), _, _) => ErrLEnv("tuple pattern arity mismatch");
    #[k::equation(owise)]
    blpe_single: (p, ws, ts, env, st) => BindLPatLast(p, ws, ts, env, st);
}

#[k::function(total, internal)]
pub fn BindLPatElemsNext(
    head: Term<LEnvOrErr>,
    pt: Term<PatElems>,
    wt: Term<WValList>,
    tt: Term<CTypeList>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatElemsNext;
    use LEnvOrErrCtor::*;
    blpen_err: (ErrLEnv(m), _, _, _) => ErrLEnv(m);
    blpen_ok: (OkLEnv(env, st), pt, wt, tt) => BindLPatElems(pt, wt, tt, env, st);
}

#[k::function(total, internal)]
pub fn BindLPatLast(
    p: Term<CompactPat>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatLast;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use LEnvOrErrCtor::*;
    blpl_ok: (p, WCons(w, WNil()), TyCons(ty, TyNil()), env, st) => BindLPat(p, w, ty, env, st);
    #[k::equation(owise)]
    blpl_err: (_, _, _, _, _) => ErrLEnv("tuple pattern arity mismatch");
}

#[k::function(total, internal)]
pub fn BindLPatStruct(
    pfs: Term<StructPatElems>,
    w: Term<WVal>,
    ty: Term<CType>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatStruct;
    use WValCtor::*;
    use CTypeCtor::*;
    use LEnvOrErrCtor::*;
    blps_ok: (pfs, WStruct(wfs), TStruct(_, fts), env, st) =>
        BindLPatStructElems(pfs, wfs, fts, env, st);
    #[k::equation(owise)]
    blps_err: (_, _, _, _, _) => ErrLEnv("struct pattern on non-struct value");
}

#[k::function(total, internal)]
pub fn BindLPatStructElems(
    pfs: Term<StructPatElems>,
    wfs: Term<WFieldList>,
    fts: Term<CFieldTyList>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatStructElems;
    use StructPatElemsSyntax::*;
    blpse_cons: (Cons(h, t), wfs, fts, env, st) =>
        BindLPatStructNext(BindLPatStructOne(h, wfs, fts, env, st), t, wfs, fts);
    #[k::equation(owise)]
    blpse_single: (h, wfs, fts, env, st) => BindLPatStructOne(h, wfs, fts, env, st);
}

#[k::function(total, internal)]
pub fn BindLPatStructNext(
    head: Term<LEnvOrErr>,
    tail: Term<StructPatElems>,
    wfs: Term<WFieldList>,
    fts: Term<CFieldTyList>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatStructNext;
    use LEnvOrErrCtor::*;
    blpsn_err: (ErrLEnv(m), _, _, _) => ErrLEnv(m);
    blpsn_ok: (OkLEnv(env, st), t, wfs, fts) => BindLPatStructElems(t, wfs, fts, env, st);
}

#[k::function(total, internal)]
pub fn BindLPatStructOne(
    pf: Term<StructPatField>,
    wfs: Term<WFieldList>,
    fts: Term<CFieldTyList>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatStructOne;
    use StructPatFieldSyntax::*;
    blpso_short: (SpShort(id), wfs, fts, env, st) =>
        BindLPatStructField(
            IdToStr(id),
            CompactPatSyntax::PatId(id),
            FieldTyLookup(IdToStr(id), fts),
            WFieldLookup(IdToStr(id), wfs),
            env,
            st,
        );
    blpso_bind: (SpBind(id, pat), wfs, fts, env, st) =>
        BindLPatStructField(
            IdToStr(id),
            pat,
            FieldTyLookup(IdToStr(id), fts),
            WFieldLookup(IdToStr(id), wfs),
            env,
            st,
        );
}

#[k::function(total, internal)]
pub fn BindLPatStructField(
    name: Term<String>,
    pat: Term<CompactPat>,
    fty: Term<OptType>,
    fw: Term<WVal>,
    env: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLPatStructField;
    use OptTypeCtor::*;
    use LEnvOrErrCtor::*;
    blpsf_none: (_, _, NoTy(), _, _, _) => ErrLEnv("unknown struct field in pattern");
    blpsf_some: (_, pat, SomeTy(ty), fw, env, st) => BindLPat(pat, fw, ty, env, st);
}

/// Restrict `inner` env back to outer scope names while keeping updates to outer variables.
#[k::function(total, internal)]
pub fn RestoreOuterLEnv(outer: Term<LEnv>, inner: Term<LEnv>) -> Term<LEnv>;

k::equations! {
    for RestoreOuterLEnv;
    use LEnvCtor::*;
    role_nil: (LEnvNil(), _) => LEnvNil();
    role_cons: (LEnvCons(n, ow, ty, t), inner) =>
        LEnvCons(n, LookupWValOr(n, inner, ow), ty, RestoreOuterLEnv(t, inner));
}

#[k::function(total, internal)]
pub fn LookupWValOr(name: Term<String>, env: Term<LEnv>, fallback: Term<WVal>) -> Term<WVal> {
    ExtractOptWVal(LookupLEnv(name, env), fallback)
}

#[k::function(total, internal)]
pub fn ExtractOptWVal(opt: Term<OptWBinding>, fallback: Term<WVal>) -> Term<WVal>;

k::equations! {
    for ExtractOptWVal;
    use OptWBindingCtor::*;
    eowv_none: (NoWBind(), fb) => fb;
    eowv_some: (SomeWBind(w, _), _) => w;
}

/// Merge two branch environments (`env_t`, `env_e`) for every variable in `base` using `CondSelectWVal`.
#[k::function(total, internal)]
pub fn MergeLEnvs(
    bit: Term<ZIrOp>,
    base: Term<LEnv>,
    env_t: Term<LEnv>,
    env_e: Term<LEnv>,
    st: Term<LState>,
) -> Term<LEnvOrErr>;

k::equations! {
    for MergeLEnvs;
    use LEnvCtor::*;
    use LEnvOrErrCtor::*;
    mle_nil: (_, LEnvNil(), _, _, st) => OkLEnv(LEnvNil(), st);
    mle_cons: (bit, LEnvCons(n, ow, ty, t), env_t, env_e, st) =>
        MergeLEnvsStep(
            bit,
            n,
            CondSelectWVal(bit, LookupWValOr(n, env_t, ow), LookupWValOr(n, env_e, ow), ty, st),
            t,
            env_t,
            env_e,
        );
}

#[k::function(total, internal)]
pub fn MergeLEnvsStep(
    bit: Term<ZIrOp>,
    name: Term<String>,
    sel: Term<WValRes>,
    tail: Term<LEnv>,
    env_t: Term<LEnv>,
    env_e: Term<LEnv>,
) -> Term<LEnvOrErr>;

k::equations! {
    for MergeLEnvsStep;
    use WValResCtor::*;
    use LEnvOrErrCtor::*;
    mles_err: (_, _, WvErr(m), _, _, _) => ErrLEnv(m);
    mles_ok: (bit, n, WvOk(w, ty, st), t, env_t, env_e) =>
        ConsMergeLEnv(n, w, ty, MergeLEnvs(bit, t, env_t, env_e, st));
}

#[k::function(total, internal)]
pub fn ConsMergeLEnv(
    name: Term<String>,
    w: Term<WVal>,
    ty: Term<CType>,
    tail: Term<LEnvOrErr>,
) -> Term<LEnvOrErr>;

k::equations! {
    for ConsMergeLEnv;
    use LEnvOrErrCtor::*;
    use LEnvCtor::*;
    cmle_err: (_, _, _, ErrLEnv(m)) => ErrLEnv(m);
    cmle_ok: (n, w, ty, OkLEnv(t, st)) => OkLEnv(LEnvCons(n, w, ty, t), st);
}

// ============================================================================
// Expression lowering (`LowerExpr`)
// ============================================================================

#[k::function(total, internal)]
pub fn LowerExpr(
    expr: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerExpr;
    use CompactExprSyntax::*;
    use DeclTableCtor::*;
    use WValCtor::*;
    use WValListCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    use ZIrOpCtor::*;
    use WValResCtor::*;

    // Literals
    #[k::requires(k::is!(Bool, b))]
    le_bool: (b, _, _, _, st, _) => LowerBoolLit(b, st);

    le_nat: (NatLit(tok), _, _, _, st, _) => LowerNatLit(ParseNat(tok), st);

    le_str: (StrLit(tok), _, _, _, st, _) => LowerStrLit(ParseStrBytes(tok), st);

    le_var: (VarRef(id), env, _, _, st, _) => LowerVarRef(LookupLEnv(IdToStr(id), env), st);

    // Tuples / vectors
    le_tup_empty: (TupleEmpty(), _, _, _, st, _) => WvOk(WTuple(WNil()), TTuple(TyNil()), st);
    le_tup_one: (TupleOne(arg), env, genv, g, st, tbl) =>
        FinishTupleArgs(LowerTupleArg(arg, env, genv, g, st, tbl));
    le_tup_many: (TupleMany(es), env, genv, g, st, tbl) =>
        FinishTupleArgs(LowerTupleArgPairList(es, env, genv, g, st, tbl));

    // Bytes[...]
    le_bytes_empty: (BytesEmpty(), _, _, _, st, _) =>
        WvOk(WBytes(0, zkir_krs::ir::ZIrOpListCtor::ZOpNil()), TBytes(0), st);
    le_bytes_one: (BytesOne(arg), env, genv, g, st, tbl) =>
        FinishBytesLit(LowerBytesArg(arg, env, genv, g, st, tbl));
    le_bytes_many: (BytesMany(es), env, genv, g, st, tbl) =>
        FinishBytesLit(LowerBytesArgPairList(es, env, genv, g, st, tbl));

    // Struct literals
    le_struct_empty: (StructLitEmpty(id), _, genv, _, st, Decls(td, _, _, _, _, _, std)) =>
        LowerStructLitEmpty(IdToStr(id), LookupTypeDecl(IdToStr(id), td), genv, td, std, st);
    le_struct: (StructLit(id, fs), env, genv, g, st, tbl) =>
        LowerStructLit(IdToStr(id), fs, env, genv, g, st, tbl);
    le_gstruct_empty: (GenericStructLitEmpty(id, ga), _, genv, _, st, Decls(td, _, _, _, _, _, std)) =>
        LowerGenericStructEmpty(IdToStr(id), LookupTypeDecl(IdToStr(id), td), ga, genv, td, std, st);
    le_gstruct: (GenericStructLit(id, ga, fs), env, genv, g, st, tbl) =>
        LowerGenericStructLit(IdToStr(id), ga, fs, env, genv, g, st, tbl);

    // Builtins: assert, disclose, default, pad, slice, map, fold
    le_assert: (AssertExpr(cond, _), env, genv, g, st, tbl) =>
        LowerAssertStep(LowerExpr(cond, env, genv, g, st, tbl), g);
    le_disclose: (DiscloseExpr(inner), env, genv, g, st, tbl) =>
        LowerExpr(inner, env, genv, g, st, tbl);
    le_default: (DefaultExpr(ty), _, genv, _, st, Decls(td, _, _, _, _, _, std)) =>
        LowerDefaultTy(ResolveValueType(ty, genv, td, std), st);
    le_pad: (PadExpr(len_sz, str_tok), _, genv, _, st, _) =>
        LowerPadSize(ResolveTSize(len_sz, genv), ParseStrBytes(str_tok), st);
    le_slice: (SliceExpr(len_sz, base, start), env, genv, g, st, tbl) =>
        LowerSliceStep1(
            ResolveTSize(len_sz, genv),
            LowerExpr(base, env, genv, g, st, tbl),
            start,
            env,
            genv,
            g,
            tbl,
        );
    le_map_one: (MapOne(func, vec), env, genv, g, st, tbl) =>
        LowerMapOne(func, LowerExpr(vec, env, genv, g, st, tbl), env, genv, g, tbl);
    le_map_many: (MapMany(func, vecs), env, genv, g, st, tbl) =>
        LowerMapMany(func, LowerVecCols(vecs, env, genv, g, st, tbl), env, genv, g, tbl);
    le_fold_one: (FoldOne(func, init, vec), env, genv, g, st, tbl) =>
        LowerFoldOne(func, LowerExpr(init, env, genv, g, st, tbl), vec, env, genv, g, tbl);
    le_fold_many: (FoldMany(func, init, vecs), env, genv, g, st, tbl) =>
        LowerFoldMany(func, LowerExpr(init, env, genv, g, st, tbl), vecs, env, genv, g, tbl);

    // Postfix
    le_index: (Index(base, idx), env, genv, g, st, tbl) =>
        LowerIndexStep1(LowerExpr(base, env, genv, g, st, tbl), idx, env, genv, g, tbl);
    le_field: (FieldAccess(base, field), env, genv, g, st, tbl) =>
        LowerFieldAccess(base, IdToStr(field), env, genv, g, st, tbl);
    le_method: (MethodCall(base, _, args), env, genv, g, st, tbl) =>
        LowerMethodCallWriteOnly(base, args, env, genv, g, st, tbl);
    le_call: (Call(callee, args), env, genv, g, st, tbl) =>
        LowerCallStep(IdToStr(callee), LowerArgGroup(args, env, genv, g, st, tbl), genv, g, tbl);
    le_gcall: (GenericCall(callee, ga, args), env, genv, g, st, tbl) =>
        LowerGenericCallStep(
            IdToStr(callee),
            ga,
            LowerArgGroup(args, env, genv, g, st, tbl),
            genv,
            g,
            tbl,
        );

    // Unary
    le_not: (Not(inner), env, genv, g, st, tbl) =>
        LowerNotStep(LowerExpr(inner, env, genv, g, st, tbl));
    le_neg: (Neg(inner), env, genv, g, st, tbl) =>
        LowerNegStep(LowerExpr(inner, env, genv, g, st, tbl));

    // Binary arithmetic
    le_add: (Add(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(0, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_sub: (Sub(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(1, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_mul: (Mul(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(2, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);

    // Cast
    le_cast: (Cast(inner, ty), env, genv, g, st, tbl) =>
        LowerCastStep1(LowerExpr(inner, env, genv, g, st, tbl), ty, genv, g, tbl);

    // Comparisons & equality
    le_lt: (Lt(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(10, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_le: (Le(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(11, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_gt: (Gt(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(12, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_ge: (Ge(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(13, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_eq: (Eq(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(20, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_neq: (Neq(a, b), env, genv, g, st, tbl) =>
        LowerBinStep1(21, LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);

    // Short-circuit &&, ||, and ternary ?:
    le_and: (And(a, b), env, genv, g, st, tbl) =>
        LowerAndStep1(LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_or: (Or(a, b), env, genv, g, st, tbl) =>
        LowerOrStep1(LowerExpr(a, env, genv, g, st, tbl), b, env, genv, g, tbl);
    le_ternary: (Ternary(c, t, e), env, genv, g, st, tbl) =>
        LowerTernaryStep1(LowerExpr(c, env, genv, g, st, tbl), t, e, env, genv, g, tbl);
    #[k::equation(owise)]
    le_other: (_, _, _, _, _, _) => WvErr("unsupported expression in lowering");
}

#[k::function(total, internal)]
pub fn LowerBoolLit(b: Term<Bool>, st: Term<LState>) -> Term<WValRes> {
    if b {
        WValResCtor::WvOk(WValCtor::WAtom(ZIrOpCtor::ZOpImm(1)), CTypeCtor::TBool(), st)
    } else {
        WValResCtor::WvOk(WValCtor::WAtom(ZIrOpCtor::ZOpImm(0)), CTypeCtor::TBool(), st)
    }
}

#[k::function(total, internal)]
pub fn LowerNatLit(n: Term<Int>, st: Term<LState>) -> Term<WValRes> {
    WValResCtor::WvOk(WValCtor::WAtom(ZIrOpCtor::ZOpImm(n)), CTypeCtor::TUint(n), st)
}

#[k::function(total, internal)]
pub fn LowerStrLit(bs: Term<compact_krs::semantics::values::CIntList>, st: Term<LState>) -> Term<WValRes> {
    WValResCtor::WvOk(
        ConstBytesToWVal(bs, IntListLen(bs)),
        CTypeCtor::TBytes(IntListLen(bs)),
        st,
    )
}

#[k::function(total, internal)]
pub fn LowerVarRef(found: Term<OptWBinding>, st: Term<LState>) -> Term<WValRes>;

k::equations! {
    for LowerVarRef;
    use OptWBindingCtor::*;
    use WValResCtor::*;
    lvr_none: (NoWBind(), _) => WvErr("unbound variable in lowering");
    lvr_some: (SomeWBind(w, ty), st) => WvOk(w, ty, st);
}

#[k::function(total, internal)]
pub fn LowerAssertStep(cond_res: Term<WValRes>, guard: Term<ZIrOp>) -> Term<WValRes>;

k::equations! {
    for LowerAssertStep;
    use WValResCtor::*;
    use WValCtor::*;
    use WValListCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    las_err: (WvErr(m), _) => WvErr(m);
    las_ok: (WvOk(WAtom(c), _, st), g) =>
        WvOk(WTuple(WNil()), TTuple(TyNil()), EmitGuardedAssert(g, c, st));
    #[k::equation(owise)]
    las_bad: (_, _) => WvErr("assert condition must be boolean");
}

#[k::function(total, internal)]
pub fn LowerDefaultTy(ty_res: Term<TypeOrErr>, st: Term<LState>) -> Term<WValRes>;

k::equations! {
    for LowerDefaultTy;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    ldt_err: (ErrTy(m), _) => WvErr(m);
    ldt_ok: (OkTy(ty), st) => WvOk(DefaultWVal(ty), ty, st);
}

#[k::function(total, internal)]
pub fn LowerPadSize(
    sz: Term<IntOrErr>,
    bs: Term<compact_krs::semantics::values::CIntList>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerPadSize;
    use IntOrErrCtor::*;
    use WValResCtor::*;
    lps_err: (ErrInt(m), _, _) => WvErr(m);
    lps_ok: (OkInt(n), bs, st) => LowerPadChecked(n, bs, IntListLen(bs), st);
}

#[k::function(total, internal)]
pub fn LowerPadChecked(
    n: Term<Int>,
    bs: Term<compact_krs::semantics::values::CIntList>,
    blen: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    if n < blen {
        WValResCtor::WvErr("pad length shorter than string literal")
    } else {
        WValResCtor::WvOk(
            ConstBytesToWVal(AppendCInts(bs, ZeroBytes(n - blen)), n),
            CTypeCtor::TBytes(n),
            st,
        )
    }
}

#[k::function(total, internal)]
pub fn LowerNotStep(res: Term<WValRes>) -> Term<WValRes>;

k::equations! {
    for LowerNotStep;
    use WValResCtor::*;
    use WValCtor::*;
    use CTypeCtor::*;
    lns_err: WvErr(m) => WvErr(m);
    lns_ok: WvOk(WAtom(op), _, st) => WrapOpAsWAtom(EmitNot(op, st), TBool());
    #[k::equation(owise)]
    lns_bad: _ => WvErr("! expects boolean");
}

#[k::function(total, internal)]
pub fn LowerNegStep(res: Term<WValRes>) -> Term<WValRes>;

k::equations! {
    for LowerNegStep;
    use WValResCtor::*;
    use WValCtor::*;
    use CTypeCtor::*;
    lnegs_err: WvErr(m) => WvErr(m);
    lnegs_ok: WvOk(WAtom(op), _, st) => WrapOpAsWAtom(EmitNeg(op, st), TField());
    #[k::equation(owise)]
    lnegs_bad: _ => WvErr("unary - expects Field");
}

#[k::function(total, internal)]
pub fn LowerBinStep1(
    op: Term<Int>,
    lhs_res: Term<WValRes>,
    rhs: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerBinStep1;
    use WValResCtor::*;
    lbs1_err: (_, WvErr(m), _, _, _, _, _) => WvErr(m);
    lbs1_ok: (op, WvOk(wa, ta, st), rhs, env, genv, g, tbl) =>
        LowerBinStep2(op, wa, ta, LowerExpr(rhs, env, genv, g, st, tbl), g);
}

#[k::function(total, internal)]
pub fn LowerBinStep2(
    op: Term<Int>,
    wa: Term<WVal>,
    ta: Term<CType>,
    rhs_res: Term<WValRes>,
    guard: Term<ZIrOp>,
) -> Term<WValRes>;

k::equations! {
    for LowerBinStep2;
    use WValResCtor::*;
    lbs2_err: (_, _, _, WvErr(m), _) => WvErr(m);
    lbs2_add: (0, wa, ta, WvOk(wb, tb, st), _) => LowerAdd(wa, ta, wb, tb, st);
    lbs2_sub: (1, wa, ta, WvOk(wb, tb, st), g) => LowerSub(wa, ta, wb, tb, g, st);
    lbs2_mul: (2, wa, ta, WvOk(wb, tb, st), _) => LowerMul(wa, ta, wb, tb, st);
    lbs2_lt: (10, wa, ta, WvOk(wb, tb, st), _) => LowerCmp(0, wa, ta, wb, tb, st);
    lbs2_le: (11, wa, ta, WvOk(wb, tb, st), _) => LowerCmp(1, wa, ta, wb, tb, st);
    lbs2_gt: (12, wa, ta, WvOk(wb, tb, st), _) => LowerCmp(2, wa, ta, wb, tb, st);
    lbs2_ge: (13, wa, ta, WvOk(wb, tb, st), _) => LowerCmp(3, wa, ta, wb, tb, st);
    lbs2_eq: (20, wa, _, WvOk(wb, _, st), _) => WrapOpAsWAtom(EqWVal(wa, wb, st), CTypeCtor::TBool());
    lbs2_neq: (21, wa, _, WvOk(wb, _, st), _) => LowerNotEqRes(EqWVal(wa, wb, st));
    #[k::equation(owise)]
    lbs2_other: (_, _, _, _, _) => WvErr("unknown binary op");
}

#[k::function(total, internal)]
pub fn LowerNotEqRes(eq_res: Term<OpRes>) -> Term<WValRes>;

k::equations! {
    for LowerNotEqRes;
    use OpResCtor::*;
    use WValResCtor::*;
    lner_err: OpErr(m) => WvErr(m);
    lner_ok: OpOk(eq_op, st) => WrapOpAsWAtom(EmitNot(eq_op, st), CTypeCtor::TBool());
}

#[k::function(total, internal)]
pub fn LowerCastStep1(
    inner: Term<WValRes>,
    dst_syn: Term<CompactType>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerCastStep1;
    use WValResCtor::*;
    use DeclTableCtor::*;
    lcs1_err: (WvErr(m), _, _, _, _) => WvErr(m);
    lcs1_ok: (WvOk(w, sty, st), dst_syn, genv, g, Decls(td, _, _, _, _, _, std)) =>
        LowerCastStep2(w, sty, ResolveValueType(dst_syn, genv, td, std), g, st);
}

#[k::function(total, internal)]
pub fn LowerCastStep2(
    w: Term<WVal>,
    sty: Term<CType>,
    dty_res: Term<TypeOrErr>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerCastStep2;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    lcs2_err: (_, _, ErrTy(m), _, _) => WvErr(m);
    lcs2_ok: (w, sty, OkTy(dty), g, st) => LowerCast(w, sty, dty, g, st);
}

// ----------------------------------------------------------------------------
// Short-circuit &&, ||, and Ternary ?:
// ----------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn LowerAndStep1(
    lhs_res: Term<WValRes>,
    rhs: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerAndStep1;
    use WValResCtor::*;
    use WValCtor::*;
    lands1_err: (WvErr(m), _, _, _, _, _) => WvErr(m);
    lands1_ok: (WvOk(WAtom(va), _, st), rhs, env, genv, g, tbl) =>
        LowerAndStep2(va, GuardAnd(g, va, st), rhs, env, genv, tbl);
    #[k::equation(owise)]
    lands1_bad: (_, _, _, _, _, _) => WvErr("&& expects boolean lhs");
}

#[k::function(total, internal)]
pub fn LowerAndStep2(
    va: Term<ZIrOp>,
    g_rhs: Term<OpRes>,
    rhs: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerAndStep2;
    use OpResCtor::*;
    use WValResCtor::*;
    lands2_err: (_, OpErr(m), _, _, _, _) => WvErr(m);
    lands2_ok: (va, OpOk(gb, st), rhs, env, genv, tbl) =>
        LowerAndStep3(va, LowerExpr(rhs, env, genv, gb, st, tbl));
}

#[k::function(total, internal)]
pub fn LowerAndStep3(va: Term<ZIrOp>, rhs_res: Term<WValRes>) -> Term<WValRes>;

k::equations! {
    for LowerAndStep3;
    use WValResCtor::*;
    use WValCtor::*;
    use ZIrOpCtor::*;
    use CTypeCtor::*;
    lands3_err: (_, WvErr(m)) => WvErr(m);
    lands3_ok: (va, WvOk(WAtom(vb), _, st)) =>
        WrapOpAsWAtom(EmitCondSelect(va, vb, ZOpImm(0), st), TBool());
    #[k::equation(owise)]
    lands3_bad: (_, _) => WvErr("&& expects boolean rhs");
}

#[k::function(total, internal)]
pub fn LowerOrStep1(
    lhs_res: Term<WValRes>,
    rhs: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerOrStep1;
    use WValResCtor::*;
    use WValCtor::*;
    lors1_err: (WvErr(m), _, _, _, _, _) => WvErr(m);
    lors1_ok: (WvOk(WAtom(va), _, st), rhs, env, genv, g, tbl) =>
        LowerOrStep1Not(va, GuardNot(va, st), rhs, env, genv, g, tbl);
    #[k::equation(owise)]
    lors1_bad: (_, _, _, _, _, _) => WvErr("|| expects boolean lhs");
}

#[k::function(total, internal)]
pub fn LowerOrStep1Not(
    va: Term<ZIrOp>,
    not_va: Term<OpRes>,
    rhs: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerOrStep1Not;
    use OpResCtor::*;
    use WValResCtor::*;
    lors1n_err: (_, OpErr(m), _, _, _, _, _) => WvErr(m);
    lors1n_ok: (va, OpOk(nva, st), rhs, env, genv, g, tbl) =>
        LowerOrStep2(va, GuardAnd(g, nva, st), rhs, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn LowerOrStep2(
    va: Term<ZIrOp>,
    g_rhs: Term<OpRes>,
    rhs: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerOrStep2;
    use OpResCtor::*;
    use WValResCtor::*;
    lors2_err: (_, OpErr(m), _, _, _, _) => WvErr(m);
    lors2_ok: (va, OpOk(gb, st), rhs, env, genv, tbl) =>
        LowerOrStep3(va, LowerExpr(rhs, env, genv, gb, st, tbl));
}

#[k::function(total, internal)]
pub fn LowerOrStep3(va: Term<ZIrOp>, rhs_res: Term<WValRes>) -> Term<WValRes>;

k::equations! {
    for LowerOrStep3;
    use WValResCtor::*;
    use WValCtor::*;
    use ZIrOpCtor::*;
    use CTypeCtor::*;
    lors3_err: (_, WvErr(m)) => WvErr(m);
    lors3_ok: (va, WvOk(WAtom(vb), _, st)) =>
        WrapOpAsWAtom(EmitCondSelect(va, ZOpImm(1), vb, st), TBool());
    #[k::equation(owise)]
    lors3_bad: (_, _) => WvErr("|| expects boolean rhs");
}

#[k::function(total, internal)]
pub fn LowerTernaryStep1(
    cond_res: Term<WValRes>,
    then_e: Term<CompactExpr>,
    else_e: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerTernaryStep1;
    use WValResCtor::*;
    use WValCtor::*;
    lts1_err: (WvErr(m), _, _, _, _, _, _) => WvErr(m);
    lts1_ok: (WvOk(WAtom(vc), _, st), te, ee, env, genv, g, tbl) =>
        LowerTernaryStep2(vc, GuardAnd(g, vc, st), te, ee, env, genv, g, tbl);
    #[k::equation(owise)]
    lts1_bad: (_, _, _, _, _, _, _) => WvErr("ternary condition must be boolean");
}

#[k::function(total, internal)]
pub fn LowerTernaryStep2(
    vc: Term<ZIrOp>,
    gt_res: Term<OpRes>,
    te: Term<CompactExpr>,
    ee: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerTernaryStep2;
    use OpResCtor::*;
    use WValResCtor::*;
    lts2_err: (_, OpErr(m), _, _, _, _, _, _) => WvErr(m);
    lts2_ok: (vc, OpOk(gt, st), te, ee, env, genv, g, tbl) =>
        LowerTernaryStep3(vc, LowerExpr(te, env, genv, gt, st, tbl), ee, env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn LowerTernaryStep3(
    vc: Term<ZIrOp>,
    t_res: Term<WValRes>,
    ee: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerTernaryStep3;
    use WValResCtor::*;
    lts3_err: (_, WvErr(m), _, _, _, _, _) => WvErr(m);
    lts3_ok: (vc, WvOk(wt, tt, st), ee, env, genv, g, tbl) =>
        LowerTernaryStep3Not(vc, wt, tt, GuardNot(vc, st), ee, env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn LowerTernaryStep3Not(
    vc: Term<ZIrOp>,
    wt: Term<WVal>,
    tt: Term<CType>,
    nvc_res: Term<OpRes>,
    ee: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerTernaryStep3Not;
    use OpResCtor::*;
    use WValResCtor::*;
    lts3n_err: (_, _, _, OpErr(m), _, _, _, _, _) => WvErr(m);
    lts3n_ok: (vc, wt, tt, OpOk(nvc, st), ee, env, genv, g, tbl) =>
        LowerTernaryStep4(vc, wt, tt, GuardAnd(g, nvc, st), ee, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn LowerTernaryStep4(
    vc: Term<ZIrOp>,
    wt: Term<WVal>,
    tt: Term<CType>,
    ge_res: Term<OpRes>,
    ee: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerTernaryStep4;
    use OpResCtor::*;
    use WValResCtor::*;
    lts4_err: (_, _, _, OpErr(m), _, _, _, _) => WvErr(m);
    lts4_ok: (vc, wt, tt, OpOk(ge, st), ee, env, genv, tbl) =>
        LowerTernaryStep5(vc, wt, tt, LowerExpr(ee, env, genv, ge, st, tbl));
}

#[k::function(total, internal)]
pub fn LowerTernaryStep5(
    vc: Term<ZIrOp>,
    wt: Term<WVal>,
    tt: Term<CType>,
    e_res: Term<WValRes>,
) -> Term<WValRes>;

k::equations! {
    for LowerTernaryStep5;
    use WValResCtor::*;
    lts5_err: (_, _, _, WvErr(m)) => WvErr(m);
    lts5_ok: (vc, wt, tt, WvOk(we, te, st)) =>
        LowerTernaryJoin(vc, wt, we, JoinTypes(tt, te), st);
}

#[k::function(total, internal)]
pub fn LowerTernaryJoin(
    vc: Term<ZIrOp>,
    wt: Term<WVal>,
    we: Term<WVal>,
    jty: Term<TypeOrErr>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerTernaryJoin;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    ltj_err: (_, _, _, ErrTy(m), _) => WvErr(m);
    ltj_ok: (vc, wt, we, OkTy(ty), st) => CondSelectWVal(vc, wt, we, ty, st);
}

// ----------------------------------------------------------------------------
// Tuple/Vector literals, Bytes[...] literals, and Struct literals (with spread)
// ----------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn FinishTupleArgs(res: Term<WValListRes>) -> Term<WValRes>;

k::equations! {
    for FinishTupleArgs;
    use WValListResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use CTypeCtor::*;
    fta_err: WvlErr(m) => WvErr(m);
    fta_ok: WvlOk(ws, ts, st) => WvOk(WTuple(ws), TTuple(ts), st);
}

#[k::function(total, internal)]
pub fn LowerTupleArg(
    arg: Term<TupleArg>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for LowerTupleArg;
    use TupleArgSyntax::*;
    lta_spread: (SpreadArg(e), env, genv, g, st, tbl) =>
        ExpandTupleSpread(LowerExpr(e, env, genv, g, st, tbl));
    #[k::equation(owise)]
    lta_expr: (e, env, genv, g, st, tbl) =>
        WrapSingleWValAsList(LowerExpr(e, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn WrapSingleWValAsList(res: Term<WValRes>) -> Term<WValListRes>;

k::equations! {
    for WrapSingleWValAsList;
    use WValResCtor::*;
    use WValListResCtor::*;
    use WValListCtor::*;
    use CTypeListCtor::*;
    wswl_err: WvErr(m) => WvlErr(m);
    wswl_ok: WvOk(w, ty, st) => WvlOk(WCons(w, WNil()), TyCons(ty, TyNil()), st);
}

#[k::function(total, internal)]
pub fn ExpandTupleSpread(res: Term<WValRes>) -> Term<WValListRes>;

k::equations! {
    for ExpandTupleSpread;
    use WValResCtor::*;
    use WValListResCtor::*;
    use WValCtor::*;
    use CTypeCtor::*;
    ets_err: WvErr(m) => WvlErr(m);
    ets_ok: WvOk(w, ty, st) => ExpandTupleSpreadTy(w, PeelNewType(ty), st);
}

#[k::function(total, internal)]
pub fn ExpandTupleSpreadTy(w: Term<WVal>, ty: Term<CType>, st: Term<LState>) -> Term<WValListRes>;

k::equations! {
    for ExpandTupleSpreadTy;
    use WValCtor::*;
    use CTypeCtor::*;
    use WValListResCtor::*;
    etst_tup: (WTuple(ws), TTuple(ts), st) => WvlOk(ws, ts, st);
    etst_vec: (WTuple(ws), TVector(n, ety), st) => WvlOk(ws, RepeatType(n, ety), st);
    #[k::equation(owise)]
    etst_err: (_, _, _) => WvlErr("spread expects tuple or vector");
}

#[k::function(total, internal)]
pub fn LowerTupleArgPairList(
    es: Term<TupleArgPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for LowerTupleArgPairList;
    use TupleArgPairListSyntax::*;
    ltapl_pair: (TapPair(h, last), env, genv, g, st, tbl) =>
        JoinTupleArgLast(LowerTupleArg(h, env, genv, g, st, tbl), last, env, genv, g, tbl);
    ltapl_cons: (TapCons(h, tail), env, genv, g, st, tbl) =>
        JoinTupleArgTail(LowerTupleArg(h, env, genv, g, st, tbl), tail, env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn JoinTupleArgLast(
    head: Term<WValListRes>,
    last: Term<TupleArg>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for JoinTupleArgLast;
    use WValListResCtor::*;
    jtal_err: (WvlErr(m), _, _, _, _, _) => WvlErr(m);
    jtal_ok: (WvlOk(hs, hts, st), last, env, genv, g, tbl) =>
        AppendWValListRes(hs, hts, LowerTupleArg(last, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn JoinTupleArgTail(
    head: Term<WValListRes>,
    tail: Term<TupleArgPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for JoinTupleArgTail;
    use WValListResCtor::*;
    jtat_err: (WvlErr(m), _, _, _, _, _) => WvlErr(m);
    jtat_ok: (WvlOk(hs, hts, st), tail, env, genv, g, tbl) =>
        AppendWValListRes(hs, hts, LowerTupleArgPairList(tail, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn AppendWValListRes(
    hs: Term<WValList>,
    hts: Term<CTypeList>,
    tail: Term<WValListRes>,
) -> Term<WValListRes>;

k::equations! {
    for AppendWValListRes;
    use WValListResCtor::*;
    awvlr_err: (_, _, WvlErr(m)) => WvlErr(m);
    awvlr_ok: (hs, hts, WvlOk(ts, tts, st)) =>
        WvlOk(WValListAppend(hs, ts), TypeListAppend(hts, tts), st);
}

// Bytes[...] literal lowering (supports individual byte expressions AND `...bytes_expr`)
#[k::function(total, internal)]
pub fn FinishBytesLit(res: Term<WValListOnlyRes>) -> Term<WValRes>;

k::equations! {
    for FinishBytesLit;
    use WValListOnlyResCtor::*;
    use WValResCtor::*;
    fbl_err: WvloErr(m) => WvErr(m);
    fbl_ok: WvloOk(ws, st) => PackWValBytes(ws, WValListLen(ws), st);
}

#[k::function(total, internal)]
pub fn LowerBytesArg(
    arg: Term<TupleArg>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValListOnlyRes>;

k::equations! {
    for LowerBytesArg;
    use TupleArgSyntax::*;
    lba_spread: (SpreadArg(e), env, genv, g, st, tbl) =>
        ExpandBytesSpread(LowerExpr(e, env, genv, g, st, tbl));
    #[k::equation(owise)]
    lba_expr: (e, env, genv, g, st, tbl) =>
        WrapSingleByteWVal(LowerExpr(e, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn WrapSingleByteWVal(res: Term<WValRes>) -> Term<WValListOnlyRes>;

k::equations! {
    for WrapSingleByteWVal;
    use WValResCtor::*;
    use WValListOnlyResCtor::*;
    use WValListCtor::*;
    wsbw_err: WvErr(m) => WvloErr(m);
    wsbw_ok: WvOk(w, _, st) => WvloOk(WCons(w, WNil()), st);
}

#[k::function(total, internal)]
pub fn ExpandBytesSpread(res: Term<WValRes>) -> Term<WValListOnlyRes>;

k::equations! {
    for ExpandBytesSpread;
    use WValResCtor::*;
    use WValListOnlyResCtor::*;
    use WValCtor::*;
    ebs_err: WvErr(m) => WvloErr(m);
    ebs_bytes: WvOk(WBytes(n, limbs), _, st) => UnpackWBytesToElems(limbs, n, st);
    ebs_tup: WvOk(WTuple(ws), _, st) => WvloOk(ws, st);
    #[k::equation(owise)]
    ebs_bad: _ => WvloErr("invalid spread in Bytes literal");
}

#[k::function(total, internal)]
pub fn LowerBytesArgPairList(
    es: Term<TupleArgPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValListOnlyRes>;

k::equations! {
    for LowerBytesArgPairList;
    use TupleArgPairListSyntax::*;
    lbapl_pair: (TapPair(h, last), env, genv, g, st, tbl) =>
        JoinBytesArgLast(LowerBytesArg(h, env, genv, g, st, tbl), last, env, genv, g, tbl);
    lbapl_cons: (TapCons(h, tail), env, genv, g, st, tbl) =>
        JoinBytesArgTail(LowerBytesArg(h, env, genv, g, st, tbl), tail, env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn JoinBytesArgLast(
    head: Term<WValListOnlyRes>,
    last: Term<TupleArg>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValListOnlyRes>;

k::equations! {
    for JoinBytesArgLast;
    use WValListOnlyResCtor::*;
    jbal_err: (WvloErr(m), _, _, _, _, _) => WvloErr(m);
    jbal_ok: (WvloOk(hs, st), last, env, genv, g, tbl) =>
        crate::lower_ops::AppendWValListOnly(hs, LowerBytesArg(last, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn JoinBytesArgTail(
    head: Term<WValListOnlyRes>,
    tail: Term<TupleArgPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValListOnlyRes>;

k::equations! {
    for JoinBytesArgTail;
    use WValListOnlyResCtor::*;
    jbat_err: (WvloErr(m), _, _, _, _, _) => WvloErr(m);
    jbat_ok: (WvloOk(hs, st), tail, env, genv, g, tbl) =>
        crate::lower_ops::AppendWValListOnly(hs, LowerBytesArgPairList(tail, env, genv, g, st, tbl));
}

// Struct literals
#[k::function(total, internal)]
pub fn LowerStructLitEmpty(
    name: Term<String>,
    found: Term<OptTypeDecl>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerStructLitEmpty;
    use OptTypeDeclCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use WFieldListCtor::*;
    use CTypeCtor::*;
    use CFieldTyListCtor::*;
    lsle_ok: (_, SomeStructTd(canon, _, _, _, _), _, _, _, st) =>
        WvOk(WStruct(WfNil()), TStruct(canon, FtNil()), st);
    #[k::equation(owise)]
    lsle_err: (_, _, _, _, _, _) => WvErr("unknown empty struct");
}

#[k::function(total, internal)]
pub fn LowerGenericStructEmpty(
    name: Term<String>,
    found: Term<OptTypeDecl>,
    ga: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericStructEmpty;
    use OptTypeDeclCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use WFieldListCtor::*;
    use CTypeCtor::*;
    use CFieldTyListCtor::*;
    lgse_ok: (_, SomeStructTd(canon, _, _, _, _), _, _, _, _, st) =>
        WvOk(WStruct(WfNil()), TStruct(canon, FtNil()), st);
    #[k::equation(owise)]
    lgse_err: (_, _, _, _, _, _, _) => WvErr("unknown empty generic struct");
}

#[k::function(total, internal)]
pub fn LowerStructLit(
    name: Term<String>,
    args: Term<StructArgElems>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerStructLit;
    use DeclTableCtor::*;
    lsl_go: (name, args, env, genv, g, st, Decls(td, m, l, c, w, cr, std)) =>
        LowerStructLitFound(
            LookupTypeDecl(name, td),
            args,
            env,
            genv,
            g,
            st,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn LowerStructLitFound(
    found: Term<OptTypeDecl>,
    args: Term<StructArgElems>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerStructLitFound;
    use OptTypeDeclCtor::*;
    use DeclTableCtor::*;
    use WValResCtor::*;
    lslf_ok: (SomeStructTd(canon, _, _, body, cap_genv), args, env, genv, g, st, Decls(td, m, l, c, w, cr, std)) =>
        LowerStructFieldsResolved(
            canon,
            compact_krs::semantics::type_res::ResolveStructBody(body, cap_genv, td, std, 32),
            args,
            env,
            genv,
            g,
            st,
            Decls(td, m, l, c, w, cr, std),
        );
    #[k::equation(owise)]
    lslf_err: (_, _, _, _, _, _, _) => WvErr("unknown struct in literal");
}

#[k::function(total, internal)]
pub fn LowerGenericStructLit(
    name: Term<String>,
    ga: Term<GenericArgList>,
    args: Term<StructArgElems>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericStructLit;
    use DeclTableCtor::*;
    lgsl_go: (name, ga, args, env, genv, g, st, Decls(td, m, l, c, w, cr, std)) =>
        LowerGenericStructFound(
            LookupTypeDecl(name, td),
            ga,
            args,
            env,
            genv,
            g,
            st,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn LowerGenericStructFound(
    found: Term<OptTypeDecl>,
    ga: Term<GenericArgList>,
    args: Term<StructArgElems>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericStructFound;
    use OptTypeDeclCtor::*;
    use DeclTableCtor::*;
    use WValResCtor::*;
    lgsf_ok: (SomeStructTd(canon, _, gps, body, cap_genv), ga, args, env, genv, g, st, Decls(td, m, l, c, w, cr, std)) =>
        LowerGenericStructBound(
            canon,
            BindGenericArgs(gps, ga, genv, cap_genv, td, std, 32),
            body,
            args,
            env,
            genv,
            g,
            st,
            Decls(td, m, l, c, w, cr, std),
        );
    #[k::equation(owise)]
    lgsf_err: (_, _, _, _, _, _, _, _) => WvErr("unknown generic struct in literal");
}

#[k::function(total, internal)]
pub fn LowerGenericStructBound(
    canon: Term<String>,
    bound: Term<GenericEnvOrErr>,
    body: Term<compact_krs::syntax::decls::StructBody>,
    args: Term<StructArgElems>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericStructBound;
    use GenericEnvOrErrCtor::*;
    use DeclTableCtor::*;
    use WValResCtor::*;
    lgsb_err: (_, ErrGEnv(m), _, _, _, _, _, _, _) => WvErr(m);
    lgsb_ok: (canon, OkGEnv(inst_env), body, args, env, genv, g, st, Decls(td, m, l, c, w, cr, std)) =>
        LowerStructFieldsResolved(
            canon,
            compact_krs::semantics::type_res::ResolveStructBody(body, inst_env, td, std, 32),
            args,
            env,
            genv,
            g,
            st,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn LowerStructFieldsResolved(
    canon: Term<String>,
    fts_res: Term<compact_krs::semantics::values::FieldTyListOrErr>,
    args: Term<StructArgElems>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerStructFieldsResolved;
    use compact_krs::semantics::values::FieldTyListOrErrCtor::*;
    use WValResCtor::*;
    lsfr_err: (_, ErrFtList(m), _, _, _, _, _, _) => WvErr(m);
    lsfr_ok: (canon, OkFtList(fts), args, env, genv, g, st, tbl) =>
        FinishStructLit(
            canon,
            fts,
            LowerStructArgElems(args, fts, crate::wire::DefaultWFieldList(fts), 0, env, genv, g, st, tbl),
        );
}

#[k::function(total, internal)]
pub fn FinishStructLit(
    canon: Term<String>,
    fts: Term<CFieldTyList>,
    res: Term<WFieldListRes>,
) -> Term<WValRes>;

k::equations! {
    for FinishStructLit;
    use WFieldListResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use CTypeCtor::*;
    fsl_err: (_, _, WflErr(m)) => WvErr(m);
    fsl_ok: (canon, fts, WflOk(fs, _, st)) => WvOk(WStruct(fs), TStruct(canon, fts), st);
}

#[k::function(total, internal)]
pub fn FieldNameAt(fts: Term<CFieldTyList>, idx: Term<Int>) -> Term<String>;

k::equations! {
    for FieldNameAt;
    use CFieldTyListCtor::*;
    fna_zero: (FtCons(n, _, _), 0) => n;
    #[k::requires(i > 0)]
    fna_succ: (FtCons(_, _, t), i) => FieldNameAt(t, i - 1);
    #[k::equation(owise)]
    fna_oob: (_, _) => "";
}

#[k::function(total, internal)]
pub fn LowerStructArgElems(
    args: Term<StructArgElems>,
    fts: Term<CFieldTyList>,
    acc: Term<WFieldList>,
    pos: Term<Int>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WFieldListRes>;

k::equations! {
    for LowerStructArgElems;
    use StructArgElemsSyntax::*;
    lsae_cons: (Cons(h, t), fts, acc, pos, env, genv, g, st, tbl) =>
        LowerStructArgNext(
            LowerStructArgOne(h, fts, acc, pos, env, genv, g, st, tbl),
            t,
            fts,
            env,
            genv,
            g,
            tbl,
        );
    #[k::equation(owise)]
    lsae_single: (h, fts, acc, pos, env, genv, g, st, tbl) =>
        LowerStructArgOne(h, fts, acc, pos, env, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerStructArgNext(
    head: Term<WFieldListRes>,
    tail: Term<StructArgElems>,
    fts: Term<CFieldTyList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WFieldListRes>;

k::equations! {
    for LowerStructArgNext;
    use WFieldListResCtor::*;
    lsan_err: (WflErr(m), _, _, _, _, _, _) => WflErr(m);
    lsan_ok: (WflOk(acc, pos, st), t, fts, env, genv, g, tbl) =>
        LowerStructArgElems(t, fts, acc, pos, env, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerStructArgOne(
    arg: Term<StructArg>,
    fts: Term<CFieldTyList>,
    acc: Term<WFieldList>,
    pos: Term<Int>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WFieldListRes>;

k::equations! {
    for LowerStructArgOne;
    use StructArgSyntax::*;
    use TupleArgSyntax::*;

    lsao_named: (SaNamed(id, e), _, acc, pos, env, genv, g, st, tbl) =>
        ApplyNamedField(IdToStr(id), LowerExpr(e, env, genv, g, st, tbl), acc, pos);
    lsao_spread: (SpreadArg(e), _, _, pos, env, genv, g, st, tbl) =>
        ApplySpreadField(LowerExpr(e, env, genv, g, st, tbl), pos);
    #[k::equation(owise)]
    lsao_pos: (e, fts, acc, pos, env, genv, g, st, tbl) =>
        ApplyNamedField(FieldNameAt(fts, pos), LowerExpr(e, env, genv, g, st, tbl), acc, pos + 1);
}

#[k::function(total, internal)]
pub fn ApplyNamedField(
    name: Term<String>,
    val_res: Term<WValRes>,
    acc: Term<WFieldList>,
    next_pos: Term<Int>,
) -> Term<WFieldListRes>;

k::equations! {
    for ApplyNamedField;
    use WValResCtor::*;
    use WFieldListResCtor::*;
    anf_err: (_, WvErr(m), _, _) => WflErr(m);
    anf_ok: (n, WvOk(w, _, st), acc, pos) => WflOk(WFieldSet(n, w, acc), pos, st);
}

#[k::function(total, internal)]
pub fn ApplySpreadField(val_res: Term<WValRes>, pos: Term<Int>) -> Term<WFieldListRes>;

k::equations! {
    for ApplySpreadField;
    use WValResCtor::*;
    use WValCtor::*;
    use WFieldListResCtor::*;
    asf_err: (WvErr(m), _) => WflErr(m);
    asf_ok: (WvOk(WStruct(fs), _, st), pos) => WflOk(fs, pos, st);
    #[k::equation(owise)]
    asf_bad: (_, _) => WflErr("struct spread expects struct value");
}

// ----------------------------------------------------------------------------
// Indexing, Slicing, Field/Enum Access, Write-Only Ledger Methods
// ----------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn LowerIndexStep1(
    base_res: Term<WValRes>,
    idx_e: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerIndexStep1;
    use WValResCtor::*;
    lis1_err: (WvErr(m), _, _, _, _, _) => WvErr(m);
    lis1_ok: (WvOk(wb, tb, st), idx_e, env, genv, g, tbl) =>
        LowerIndexStep2(wb, tb, LowerExpr(idx_e, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn LowerIndexStep2(wb: Term<WVal>, tb: Term<CType>, idx_res: Term<WValRes>) -> Term<WValRes>;

k::equations! {
    for LowerIndexStep2;
    use WValResCtor::*;
    use WValCtor::*;
    lis2_err: (_, _, WvErr(m)) => WvErr(m);
    lis2_ok: (wb, tb, WvOk(WAtom(idx_op), _, st)) => LowerIndexWVal(wb, tb, idx_op, st);
    #[k::equation(owise)]
    lis2_bad: (_, _, _) => WvErr("index must be scalar integer");
}

#[k::function(total, internal)]
pub fn LowerSliceStep1(
    len_res: Term<IntOrErr>,
    base_res: Term<WValRes>,
    start_e: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerSliceStep1;
    use IntOrErrCtor::*;
    use WValResCtor::*;
    lss1_el: (ErrInt(m), _, _, _, _, _, _) => WvErr(m);
    lss1_eb: (OkInt(_), WvErr(m), _, _, _, _, _) => WvErr(m);
    lss1_ok: (OkInt(len), WvOk(wb, tb, st), start_e, env, genv, g, tbl) =>
        LowerSliceStep2(len, wb, tb, LowerExpr(start_e, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn LowerSliceStep2(
    len: Term<Int>,
    wb: Term<WVal>,
    tb: Term<CType>,
    start_res: Term<WValRes>,
) -> Term<WValRes>;

k::equations! {
    for LowerSliceStep2;
    use WValResCtor::*;
    use WValCtor::*;
    lss2_err: (_, _, _, WvErr(m)) => WvErr(m);
    lss2_ok: (len, wb, tb, WvOk(WAtom(start_op), _, st)) => LowerSliceWVal(wb, tb, start_op, len, st);
    #[k::equation(owise)]
    lss2_bad: (_, _, _, _) => WvErr("slice start must be scalar integer");
}

/// Struct `.field` OR Enum `Color.Green` access.
#[k::function(total, internal)]
pub fn LowerFieldAccess(
    base: Term<CompactExpr>,
    field: Term<String>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerFieldAccess;
    use CompactExprSyntax::*;
    use DeclTableCtor::*;

    lfa_var: (VarRef(id), field, env, genv, g, st, Decls(td, m, l, c, w, cr, std)) =>
        LowerFieldAccessVar(
            IdToStr(id),
            LookupLEnv(IdToStr(id), env),
            LookupTypeDecl(IdToStr(id), td),
            field,
            st,
        );
    #[k::equation(owise)]
    lfa_expr: (base, field, env, genv, g, st, tbl) =>
        LowerFieldAccessVal(LowerExpr(base, env, genv, g, st, tbl), field);
}

#[k::function(total, internal)]
pub fn LowerFieldAccessVar(
    name: Term<String>,
    var_found: Term<OptWBinding>,
    td_found: Term<OptTypeDecl>,
    field: Term<String>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerFieldAccessVar;
    use OptWBindingCtor::*;
    use OptTypeDeclCtor::*;
    use WValResCtor::*;

    lfav_var: (_, SomeWBind(w, ty), _, field, st) =>
        LowerFieldAccessVal(WvOk(w, ty, st), field);
    lfav_enum: (_, NoWBind(), SomeEnumTd(canon, _, vs), field, st) =>
        LowerEnumVariant(canon, vs, NameListIndexOf(field, vs, 0), st);
    #[k::equation(owise)]
    lfav_err: (_, _, _, _, _) => WvErr("unknown base for field/enum access");
}

#[k::function(total, internal)]
pub fn LowerEnumVariant(
    canon: Term<String>,
    vs: Term<compact_krs::semantics::values::CNameList>,
    idx: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    if idx < 0 {
        WValResCtor::WvErr("unknown enum variant")
    } else {
        WValResCtor::WvOk(
            WValCtor::WAtom(ZIrOpCtor::ZOpImm(idx)),
            CTypeCtor::TEnum(canon, vs),
            st,
        )
    }
}

#[k::function(total, internal)]
pub fn LowerFieldAccessVal(res: Term<WValRes>, field: Term<String>) -> Term<WValRes>;

k::equations! {
    for LowerFieldAccessVal;
    use WValResCtor::*;
    lfavl_err: (WvErr(m), _) => WvErr(m);
    lfavl_ok: (WvOk(w, ty, st), field) => LowerFieldAccessUnderlying(w, PeelNewType(ty), field, st);
}

#[k::function(total, internal)]
pub fn LowerFieldAccessUnderlying(
    w: Term<WVal>,
    ty: Term<CType>,
    field: Term<String>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerFieldAccessUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use WValResCtor::*;
    lfau_st: (WStruct(wfs), TStruct(_, fts), field, st) =>
        LowerFieldAccessFound(FieldTyLookup(field, fts), WFieldLookup(field, wfs), st);
    #[k::equation(owise)]
    lfau_err: (_, _, _, _) => WvErr("field access on non-struct");
}

#[k::function(total, internal)]
pub fn LowerFieldAccessFound(
    opt_ty: Term<OptType>,
    fw: Term<WVal>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerFieldAccessFound;
    use OptTypeCtor::*;
    use WValResCtor::*;
    lfaf_none: (NoTy(), _, _) => WvErr("unknown struct field");
    lfaf_some: (SomeTy(ty), fw, st) => WvOk(fw, ty, st);
}

/// Write-only ledger method calls (`cnt.increment(x)`, `seen.insert(k)`,
/// `counts.lookup(k).increment(1)`, etc.): lower any nested lookup keys & args
/// under `guard` (preserving asserts/witnesses) and return unit `[]`.
#[k::function(total, internal)]
pub fn LowerMethodCallWriteOnly(
    base: Term<CompactExpr>,
    args: Term<ArgGroup>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes> {
    LowerMethodCallArgs(
        LowerLedgerPathArgs(base, env, genv, guard, st, tbl),
        args,
        env,
        genv,
        guard,
        tbl,
    )
}

#[k::function(total, internal)]
pub fn LowerLedgerPathArgs(
    base: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerLedgerPathArgs;
    use CompactExprSyntax::*;
    use WValResCtor::*;
    use WValCtor::*;
    use WValListCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;

    llpa_var: (VarRef(_), _, _, _, st, _) => WvOk(WTuple(WNil()), TTuple(TyNil()), st);
    llpa_call: (MethodCall(inner, _, args), env, genv, g, st, tbl) =>
        LowerMethodCallWriteOnly(inner, args, env, genv, g, st, tbl);
    #[k::equation(owise)]
    llpa_other: (_, _, _, _, st, _) => WvOk(WTuple(WNil()), TTuple(TyNil()), st);
}

#[k::function(total, internal)]
pub fn LowerMethodCallArgs(
    base_res: Term<WValRes>,
    args: Term<ArgGroup>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerMethodCallArgs;
    use WValResCtor::*;
    lmca_err: (WvErr(m), _, _, _, _, _) => WvErr(m);
    lmca_ok: (WvOk(_, _, st), args, env, genv, g, tbl) =>
        FinishWriteOnlyMethod(LowerArgGroup(args, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn FinishWriteOnlyMethod(res: Term<WValListRes>) -> Term<WValRes>;

k::equations! {
    for FinishWriteOnlyMethod;
    use WValListResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use WValListCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    fwom_err: WvlErr(m) => WvErr(m);
    fwom_ok: WvlOk(_, _, st) => WvOk(WTuple(WNil()), TTuple(TyNil()), st);
}

// ----------------------------------------------------------------------------
// Call arguments, helper & generic circuit inlining, witnesses, stdlib constructors
// ----------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn LowerArgGroup(
    args: Term<ArgGroup>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for LowerArgGroup;
    use ArgGroupSyntax::*;
    use WValListResCtor::*;
    use WValListCtor::*;
    use CTypeListCtor::*;

    lag_empty: (EmptyArgs(), _, _, _, st, _) => WvlOk(WNil(), TyNil(), st);
    lag_one: (OneArg(e), env, genv, g, st, tbl) =>
        WrapSingleWValAsList(LowerExpr(e, env, genv, g, st, tbl));
    lag_many: (ManyArgs(es), env, genv, g, st, tbl) =>
        LowerExprPairList(es, env, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerExprPairList(
    es: Term<ExprPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for LowerExprPairList;
    use ExprPairListSyntax::*;
    lepl_pair: (EpPair(h, last), env, genv, g, st, tbl) =>
        JoinExprPairLast(LowerExpr(h, env, genv, g, st, tbl), last, env, genv, g, tbl);
    lepl_cons: (EpCons(h, tail), env, genv, g, st, tbl) =>
        JoinExprPairTail(LowerExpr(h, env, genv, g, st, tbl), tail, env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn JoinExprPairLast(
    head: Term<WValRes>,
    last: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for JoinExprPairLast;
    use WValResCtor::*;
    use WValListResCtor::*;
    jepl_err: (WvErr(m), _, _, _, _, _) => WvlErr(m);
    jepl_ok: (WvOk(w, ty, st), last, env, genv, g, tbl) =>
        ConsWValListRes(w, ty, WrapSingleWValAsList(LowerExpr(last, env, genv, g, st, tbl)));
}

#[k::function(total, internal)]
pub fn JoinExprPairTail(
    head: Term<WValRes>,
    tail: Term<ExprPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for JoinExprPairTail;
    use WValResCtor::*;
    use WValListResCtor::*;
    jept_err: (WvErr(m), _, _, _, _, _) => WvlErr(m);
    jept_ok: (WvOk(w, ty, st), tail, env, genv, g, tbl) =>
        ConsWValListRes(w, ty, LowerExprPairList(tail, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn LowerCallStep(
    name: Term<String>,
    args_res: Term<WValListRes>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerCallStep;
    use WValListResCtor::*;
    use DeclTableCtor::*;
    use WValResCtor::*;
    lcs_err: (_, WvlErr(m), _, _, _) => WvErr(m);
    lcs_ok: (name, WvlOk(ws, ts, st), genv, g, Decls(td, m, l, c, wits, cirs, std)) =>
        LowerCallDispatch(
            name,
            LookupCircuit(name, cirs),
            LookupWitness(name, wits),
            ws,
            ts,
            genv,
            g,
            st,
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn LowerCallDispatch(
    name: Term<String>,
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerCallDispatch;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use DeclTableCtor::*;

    lcd_wit: (_, NoCir(), SomeWit(_, _, ret, cg), _, _, _, g, st, Decls(td, _, _, _, _, _, std)) =>
        LowerWitnessCallTy(ResolveValueType(ret, cg, td, std), g, st);

    lcd_cir: (_, SomeCir(_, _, _, ps, ret, body, cg), _, ws, _, _, g, st, Decls(td, m, l, c, wits, cirs, std)) =>
        LowerHelperCircuitResolved(
            ResolveParams(ps, cg, td, std),
            ResolveValueType(ret, cg, td, std),
            ws,
            body,
            cg,
            g,
            st,
            Decls(td, m, l, c, wits, cirs, std),
        );

    #[k::equation(owise)]
    lcd_std: (name, _, _, ws, ts, _, _, st, _) => LowerStdlibCall(name, ws, ts, st);
}

#[k::function(total, internal)]
pub fn LowerWitnessCallTy(
    rty: Term<TypeOrErr>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerWitnessCallTy;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    lwct_err: (ErrTy(m), _, _) => WvErr(m);
    lwct_ok: (OkTy(ty), g, st) => AllocPrivateWVal(ty, g, st);
}

#[k::function(total, internal)]
pub fn LowerStdlibCall(
    name: Term<String>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    st: Term<LState>,
) -> Term<WValRes> {
    if name.eq::<String>("some") {
        LowerStdlibSome(ws, ts, st)
    } else {
        WValResCtor::WvErr("unknown callable in lowering")
    }
}

#[k::function(total, internal)]
pub fn LowerStdlibSome(ws: Term<WValList>, ts: Term<CTypeList>, st: Term<LState>) -> Term<WValRes>;

k::equations! {
    for LowerStdlibSome;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use WFieldListCtor::*;
    use CFieldTyListCtor::*;
    use WValCtor::*;
    use CTypeCtor::*;
    use ZIrOpCtor::*;
    use WValResCtor::*;
    lss_ok: (WCons(w, WNil()), TyCons(ty, TyNil()), st) =>
        WvOk(
            WStruct(WfCons("is_some", WAtom(ZOpImm(1)), WfCons("value", w, WfNil()))),
            TStruct("Maybe", FtCons("is_some", TBool(), FtCons("value", ty, FtNil()))),
            st,
        );
    #[k::equation(owise)]
    lss_err: (_, _, _) => WvErr("some expects 1 argument");
}

#[k::function(total, internal)]
pub fn LowerGenericCallStep(
    name: Term<String>,
    ga: Term<GenericArgList>,
    args_res: Term<WValListRes>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericCallStep;
    use WValListResCtor::*;
    use DeclTableCtor::*;
    use WValResCtor::*;
    lgcs_err: (_, _, WvlErr(m), _, _, _) => WvErr(m);
    lgcs_ok: (name, ga, WvlOk(ws, ts, st), genv, g, Decls(td, m, l, c, wits, cirs, std)) =>
        LowerGenericCallDispatch(
            name,
            ga,
            LookupCircuit(name, cirs),
            LookupWitness(name, wits),
            ws,
            ts,
            genv,
            g,
            st,
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn LowerGenericCallDispatch(
    name: Term<String>,
    ga: Term<GenericArgList>,
    cir: Term<OptCircuit>,
    wit: Term<OptWitness>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericCallDispatch;
    use OptCircuitCtor::*;
    use OptWitnessCtor::*;
    use DeclTableCtor::*;

    lgcd_wit: (_, ga, NoCir(), SomeWit(gps, _, ret, cg), _, _, genv, g, st, Decls(td, _, _, _, _, _, std)) =>
        LowerGenericWitnessBound(BindGenericArgs(gps, ga, genv, cg, td, std, 32), ret, td, std, g, st);

    lgcd_cir: (_, ga, SomeCir(_, _, gps, ps, ret, body, cg), _, ws, _, genv, g, st, Decls(td, m, l, c, wits, cirs, std)) =>
        LowerGenericCircuitBound(
            BindGenericArgs(gps, ga, genv, cg, td, std, 32),
            ps,
            ret,
            body,
            ws,
            g,
            st,
            Decls(td, m, l, c, wits, cirs, std),
        );

    #[k::equation(owise)]
    lgcd_std: (name, ga, _, _, ws, ts, genv, _, st, Decls(td, _, _, _, _, _, std)) =>
        LowerStdlibGenericCall(name, ga, ws, ts, genv, td, std, st);
}

#[k::function(total, internal)]
pub fn LowerGenericWitnessBound(
    bound: Term<GenericEnvOrErr>,
    ret: Term<CompactType>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericWitnessBound;
    use GenericEnvOrErrCtor::*;
    use WValResCtor::*;
    lgwb_err: (ErrGEnv(m), _, _, _, _, _) => WvErr(m);
    lgwb_ok: (OkGEnv(inst_env), ret, td, std, g, st) =>
        LowerWitnessCallTy(ResolveValueType(ret, inst_env, td, std), g, st);
}

#[k::function(total, internal)]
pub fn LowerGenericCircuitBound(
    bound: Term<GenericEnvOrErr>,
    ps: Term<ParamGroup>,
    ret: Term<CompactType>,
    body: Term<CompactBlock>,
    ws: Term<WValList>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerGenericCircuitBound;
    use GenericEnvOrErrCtor::*;
    use DeclTableCtor::*;
    use WValResCtor::*;
    lgcb_err: (ErrGEnv(m), _, _, _, _, _, _, _) => WvErr(m);
    lgcb_ok: (OkGEnv(inst_env), ps, ret, body, ws, g, st, Decls(td, m, l, c, wits, cirs, std)) =>
        LowerHelperCircuitResolved(
            ResolveParams(ps, inst_env, td, std),
            ResolveValueType(ret, inst_env, td, std),
            ws,
            body,
            inst_env,
            g,
            st,
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn LowerStdlibGenericCall(
    name: Term<String>,
    ga: Term<GenericArgList>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    st: Term<LState>,
) -> Term<WValRes> {
    if name.eq::<String>("some") {
        LowerStdlibSome(ws, ts, st)
    } else if name.eq::<String>("none") {
        LowerStdlibNone(ga, genv, td, std, st)
    } else if name.eq::<String>("left") {
        LowerStdlibEither(true, ga, ws, genv, td, std, st)
    } else if name.eq::<String>("right") {
        LowerStdlibEither(false, ga, ws, genv, td, std, st)
    } else {
        WValResCtor::WvErr("unknown generic callable in lowering")
    }
}

#[k::function(total, internal)]
pub fn LowerStdlibNone(
    ga: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerStdlibNone;
    use GenericArgListSyntax::*;
    use WValResCtor::*;
    lsnone_ok: (GArgs(a), genv, td, std, st) =>
        LowerStdlibNoneTy(ResolveGenericArgAsValueType(a, genv, td, std, 32), st);
    #[k::equation(owise)]
    lsnone_err: (_, _, _, _, _) => WvErr("none expects 1 type argument");
}

#[k::function(total, internal)]
pub fn LowerStdlibNoneTy(ty: Term<TypeOrErr>, st: Term<LState>) -> Term<WValRes>;

k::equations! {
    for LowerStdlibNoneTy;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use WFieldListCtor::*;
    use CTypeCtor::*;
    use CFieldTyListCtor::*;
    use ZIrOpCtor::*;
    lsnt_err: (ErrTy(m), _) => WvErr(m);
    lsnt_ok: (OkTy(t), st) =>
        WvOk(
            WStruct(WfCons("is_some", WAtom(ZOpImm(0)), WfCons("value", DefaultWVal(t), WfNil()))),
            TStruct("Maybe", FtCons("is_some", TBool(), FtCons("value", t, FtNil()))),
            st,
        );
}

#[k::function(total, internal)]
pub fn LowerStdlibEither(
    is_left: Term<Bool>,
    ga: Term<GenericArgList>,
    ws: Term<WValList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerStdlibEither;
    use GenericArgListSyntax::*;
    use GenericArgElemsSyntax::*;
    use WValListCtor::*;
    use WValResCtor::*;
    lse_ok: (il, GArgs(Cons(a, b)), WCons(w, WNil()), genv, td, std, st) =>
        LowerStdlibEitherBuild(
            il,
            ResolveGenericArgAsValueType(a, genv, td, std, 32),
            ResolveGenericArgAsValueType(b, genv, td, std, 32),
            w,
            st,
        );
    #[k::equation(owise)]
    lse_err: (_, _, _, _, _, _, _) => WvErr("left/right invalid arguments");
}

#[k::function(total, internal)]
pub fn LowerStdlibEitherBuild(
    is_left: Term<Bool>,
    ta: Term<TypeOrErr>,
    tb: Term<TypeOrErr>,
    w: Term<WVal>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerStdlibEitherBuild;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use WFieldListCtor::*;
    use CTypeCtor::*;
    use CFieldTyListCtor::*;
    use ZIrOpCtor::*;

    lseb_ea: (_, ErrTy(m), _, _, _) => WvErr(m);
    lseb_eb: (_, OkTy(_), ErrTy(m), _, _) => WvErr(m);
    lseb_l: (true, OkTy(a), OkTy(b), w, st) =>
        WvOk(
            WStruct(WfCons(
                "is_left",
                WAtom(ZOpImm(1)),
                WfCons("left", w, WfCons("right", DefaultWVal(b), WfNil())),
            )),
            TStruct(
                "Either",
                FtCons("is_left", TBool(), FtCons("left", a, FtCons("right", b, FtNil()))),
            ),
            st,
        );
    lseb_r: (false, OkTy(a), OkTy(b), w, st) =>
        WvOk(
            WStruct(WfCons(
                "is_left",
                WAtom(ZOpImm(0)),
                WfCons("left", DefaultWVal(a), WfCons("right", w, WfNil())),
            )),
            TStruct(
                "Either",
                FtCons("is_left", TBool(), FtCons("left", a, FtCons("right", b, FtNil()))),
            ),
            st,
        );
}

#[k::function(total, internal)]
pub fn LowerHelperCircuitResolved(
    ps: Term<ParamSigListOrErr>,
    ret: Term<TypeOrErr>,
    ws: Term<WValList>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerHelperCircuitResolved;
    use ParamSigListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    lhcr_ep: (ErrPs(m), _, _, _, _, _, _, _) => WvErr(m);
    lhcr_er: (OkPs(_), ErrTy(m), _, _, _, _, _, _) => WvErr(m);
    lhcr_ok: (OkPs(params), OkTy(rty), ws, body, genv, g, st, tbl) =>
        LowerHelperWithEnv(BindHelperArgs(ws, params), body, rty, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn BindHelperArgs(ws: Term<WValList>, params: Term<ParamSigList>) -> Term<LEnvOrErr>;

k::equations! {
    for BindHelperArgs;
    use WValListCtor::*;
    use ParamSigListCtor::*;
    use LEnvCtor::*;
    use LEnvOrErrCtor::*;
    bha_nil: (WNil(), PsNil()) => OkLEnv(LEnvNil(), LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil()));
    bha_cons: (WCons(w, wt), PsCons(pn, pty, pt)) =>
        ConsHelperArg(pn, w, pty, BindHelperArgs(wt, pt));
    #[k::equation(owise)]
    bha_arity: (_, _) => ErrLEnv("helper argument count mismatch");
}

#[k::function(total, internal)]
pub fn ConsHelperArg(
    name: Term<String>,
    w: Term<WVal>,
    ty: Term<CType>,
    tail: Term<LEnvOrErr>,
) -> Term<LEnvOrErr>;

k::equations! {
    for ConsHelperArg;
    use LEnvOrErrCtor::*;
    use LEnvCtor::*;
    cha_err: (_, _, _, ErrLEnv(m)) => ErrLEnv(m);
    cha_ok: (n, w, ty, OkLEnv(t, s)) => OkLEnv(LEnvCons(n, w, ty, t), s);
}

#[k::function(total, internal)]
pub fn LowerHelperWithEnv(
    env_res: Term<LEnvOrErr>,
    body: Term<CompactBlock>,
    ret_ty: Term<CType>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerHelperWithEnv;
    use LEnvOrErrCtor::*;
    use WValResCtor::*;
    use ZIrOpCtor::*;
    lhwe_err: (ErrLEnv(m), _, _, _, _, _, _) => WvErr(m);
    lhwe_ok: (OkLEnv(env, _), body, ret_ty, genv, g, st, tbl) =>
        FinishHelperLower(
            LowerBlock(body, env, genv, g, ZOpImm(0), DefaultWVal(ret_ty), ret_ty, st, tbl),
            ret_ty,
        );
}

#[k::function(total, internal)]
pub fn FinishHelperLower(res: Term<LStmtRes>, ret_ty: Term<CType>) -> Term<WValRes>;

k::equations! {
    for FinishHelperLower;
    use LStmtResCtor::*;
    use WValResCtor::*;
    fhl_err: (LsErr(m), _) => WvErr(m);
    fhl_ok: (LsOk(_, _, _, ret_val, st), ret_ty) => WvOk(ret_val, ret_ty, st);
}

// ----------------------------------------------------------------------------
// Higher-order `map` & `fold` unrolling
// ----------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn LowerVecCols(
    es: Term<ExprPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WColsRes>;

k::equations! {
    for LowerVecCols;
    use ExprPairListSyntax::*;
    lvc_pair: (EpPair(h, last), env, genv, g, st, tbl) =>
        LowerVecColsPair(LowerExpr(h, env, genv, g, st, tbl), last, env, genv, g, tbl);
    lvc_cons: (EpCons(h, tail), env, genv, g, st, tbl) =>
        LowerVecColsCons(LowerExpr(h, env, genv, g, st, tbl), tail, env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn LowerVecColsPair(
    head: Term<WValRes>,
    last: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WColsRes>;

k::equations! {
    for LowerVecColsPair;
    use WValResCtor::*;
    use WColsResCtor::*;
    lvcp_err: (WvErr(m), _, _, _, _, _) => WcsErr(m);
    lvcp_ok: (WvOk(w, ty, st), last, env, genv, g, tbl) =>
        PrependVecCol(w, PeelNewType(ty), WrapSingleLVecCol(LowerExpr(last, env, genv, g, st, tbl)));
}

#[k::function(total, internal)]
pub fn LowerVecColsCons(
    head: Term<WValRes>,
    tail: Term<ExprPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WColsRes>;

k::equations! {
    for LowerVecColsCons;
    use WValResCtor::*;
    use WColsResCtor::*;
    lvcc_err: (WvErr(m), _, _, _, _, _) => WcsErr(m);
    lvcc_ok: (WvOk(w, ty, st), tail, env, genv, g, tbl) =>
        PrependVecCol(w, PeelNewType(ty), LowerVecCols(tail, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn WrapSingleLVecCol(res: Term<WValRes>) -> Term<WColsRes>;

k::equations! {
    for WrapSingleLVecCol;
    use WValResCtor::*;
    use WColsResCtor::*;
    use WColListCtor::*;
    wsvc_err: WvErr(m) => WcsErr(m);
    wsvc_ok: WvOk(w, ty, st) => PrependVecCol(w, PeelNewType(ty), WcsOk(WcNil(), st));
}

#[k::function(total, internal)]
pub fn PrependVecCol(w: Term<WVal>, ty: Term<CType>, tail: Term<WColsRes>) -> Term<WColsRes>;

k::equations! {
    for PrependVecCol;
    use WValCtor::*;
    use CTypeCtor::*;
    use WColsResCtor::*;
    use WColListCtor::*;
    pvc_err: (_, _, WcsErr(m)) => WcsErr(m);
    pvc_vec: (WTuple(ws), TVector(_, ety), WcsOk(cols, st)) => WcsOk(WcCons(ws, ety, cols), st);
    #[k::equation(owise)]
    pvc_bad: (_, _, _) => WcsErr("map/fold expects Vector argument");
}

#[k::function(total, internal)]
pub fn ColsHaveEmpty(cols: Term<WColList>) -> Term<Bool>;

k::equations! {
    for ColsHaveEmpty;
    use WColListCtor::*;
    use WValListCtor::*;
    che_nil: WcNil() => true;
    che_empty: WcCons(WNil(), _, _) => true;
    che_cons: WcCons(WCons(_, _), _, WcNil()) => false;
    che_more: WcCons(WCons(_, _), _, WcCons(c2, e2, t)) => ColsHaveEmpty(WcCons(c2, e2, t));
}

#[k::function(total, internal)]
pub fn ColsHeadsVals(cols: Term<WColList>) -> Term<WValList>;

k::equations! {
    for ColsHeadsVals;
    use WColListCtor::*;
    use WValListCtor::*;
    chv_nil: WcNil() => WNil();
    chv_cons: WcCons(WCons(h, _), _, t) => WCons(h, ColsHeadsVals(t));
    #[k::equation(owise)]
    chv_other: _ => WNil();
}

#[k::function(total, internal)]
pub fn ColsHeadsTys(cols: Term<WColList>) -> Term<CTypeList>;

k::equations! {
    for ColsHeadsTys;
    use WColListCtor::*;
    use WValListCtor::*;
    use CTypeListCtor::*;
    cht_nil: WcNil() => TyNil();
    cht_cons: WcCons(WCons(_, _), ety, t) => TyCons(ety, ColsHeadsTys(t));
    #[k::equation(owise)]
    cht_other: _ => TyNil();
}

#[k::function(total, internal)]
pub fn ColsTails(cols: Term<WColList>) -> Term<WColList>;

k::equations! {
    for ColsTails;
    use WColListCtor::*;
    use WValListCtor::*;
    ct_nil: WcNil() => WcNil();
    ct_cons: WcCons(WCons(_, t), ety, rest) => WcCons(t, ety, ColsTails(rest));
    #[k::equation(owise)]
    ct_other: _ => WcNil();
}

#[k::function(total, internal)]
pub fn LowerMapOne(
    func: Term<FunExpr>,
    vec_res: Term<WValRes>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerMapOne;
    use WValResCtor::*;
    use WColsResCtor::*;
    use WColListCtor::*;
    lmo_err: (_, WvErr(m), _, _, _, _) => WvErr(m);
    lmo_ok: (func, WvOk(w, ty, st), env, genv, g, tbl) =>
        LowerMapMany(func, PrependVecCol(w, PeelNewType(ty), WcsOk(WcNil(), st)), env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn LowerMapMany(
    func: Term<FunExpr>,
    cols_res: Term<WColsRes>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerMapMany;
    use WColsResCtor::*;
    use WValResCtor::*;
    lmm_err: (_, WcsErr(m), _, _, _, _) => WvErr(m);
    lmm_ok: (func, WcsOk(cols, st), env, genv, g, tbl) =>
        FinishMapLoop(LowerMapLoop(func, cols, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn FinishMapLoop(res: Term<WValListRes>) -> Term<WValRes>;

k::equations! {
    for FinishMapLoop;
    use WValListResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use CTypeCtor::*;
    use CTypeListCtor::*;
    fml_err: WvlErr(m) => WvErr(m);
    fml_empty: WvlOk(ws, TyNil(), st) => WvOk(WTuple(ws), TTuple(TyNil()), st);
    fml_nonempty: WvlOk(ws, TyCons(ety, t), st) =>
        WvOk(WTuple(ws), TVector(1 + TypeListLen(t), ety), st);
}

#[k::function(total, internal)]
pub fn LowerMapLoop(
    func: Term<FunExpr>,
    cols: Term<WColList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes> {
    if ColsHaveEmpty(cols) {
        WValListResCtor::WvlOk(WValListCtor::WNil(), CTypeListCtor::TyNil(), st)
    } else {
        LowerMapLoopStep(
            LowerFunApply(func, ColsHeadsVals(cols), ColsHeadsTys(cols), env, genv, guard, st, tbl),
            func,
            ColsTails(cols),
            env,
            genv,
            guard,
            tbl,
        )
    }
}

#[k::function(total, internal)]
pub fn LowerMapLoopStep(
    head: Term<WValRes>,
    func: Term<FunExpr>,
    rest: Term<WColList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValListRes>;

k::equations! {
    for LowerMapLoopStep;
    use WValResCtor::*;
    use WValListResCtor::*;
    lmls_err: (WvErr(m), _, _, _, _, _, _) => WvlErr(m);
    lmls_ok: (WvOk(w, ty, st), func, rest, env, genv, g, tbl) =>
        ConsWValListRes(w, ty, LowerMapLoop(func, rest, env, genv, g, st, tbl));
}

#[k::function(total, internal)]
pub fn LowerFoldOne(
    func: Term<FunExpr>,
    init_res: Term<WValRes>,
    vec: Term<CompactExpr>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerFoldOne;
    use WValResCtor::*;
    lfo_err: (_, WvErr(m), _, _, _, _, _) => WvErr(m);
    lfo_ok: (func, WvOk(acc, aty, st), vec, env, genv, g, tbl) =>
        LowerFoldRun(func, acc, aty, WrapSingleLVecCol(LowerExpr(vec, env, genv, g, st, tbl)), env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn LowerFoldMany(
    func: Term<FunExpr>,
    init_res: Term<WValRes>,
    vecs: Term<ExprPairList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerFoldMany;
    use WValResCtor::*;
    lfm_err: (_, WvErr(m), _, _, _, _, _) => WvErr(m);
    lfm_ok: (func, WvOk(acc, aty, st), vecs, env, genv, g, tbl) =>
        LowerFoldRun(func, acc, aty, LowerVecCols(vecs, env, genv, g, st, tbl), env, genv, g, tbl);
}

#[k::function(total, internal)]
pub fn LowerFoldRun(
    func: Term<FunExpr>,
    acc: Term<WVal>,
    aty: Term<CType>,
    cols_res: Term<WColsRes>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerFoldRun;
    use WColsResCtor::*;
    use WValResCtor::*;
    lfr_err: (_, _, _, WcsErr(m), _, _, _, _) => WvErr(m);
    lfr_ok: (func, acc, aty, WcsOk(cols, st), env, genv, g, tbl) =>
        LowerFoldLoop(func, acc, aty, cols, env, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerFoldLoop(
    func: Term<FunExpr>,
    acc: Term<WVal>,
    aty: Term<CType>,
    cols: Term<WColList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes> {
    if ColsHaveEmpty(cols) {
        WValResCtor::WvOk(acc, aty, st)
    } else {
        LowerFoldLoopStep(
            LowerFunApply(
                func,
                WValListCtor::WCons(acc, ColsHeadsVals(cols)),
                CTypeListCtor::TyCons(aty, ColsHeadsTys(cols)),
                env,
                genv,
                guard,
                st,
                tbl,
            ),
            func,
            ColsTails(cols),
            env,
            genv,
            guard,
            tbl,
        )
    }
}

#[k::function(total, internal)]
pub fn LowerFoldLoopStep(
    step_res: Term<WValRes>,
    func: Term<FunExpr>,
    rest: Term<WColList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerFoldLoopStep;
    use WValResCtor::*;
    lfls_err: (WvErr(m), _, _, _, _, _, _) => WvErr(m);
    lfls_ok: (WvOk(new_acc, new_ty, st), func, rest, env, genv, g, tbl) =>
        LowerFoldLoop(func, new_acc, new_ty, rest, env, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerFunApply(
    func: Term<FunExpr>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerFunApply;
    use FunExprSyntax::*;
    use WValListResCtor::*;

    lfa_ref: (FnRef(id), ws, ts, _, genv, g, st, tbl) =>
        LowerCallStep(IdToStr(id), WvlOk(ws, ts, st), genv, g, tbl);
    lfa_gref: (FnGenericRef(id, ga), ws, ts, _, genv, g, st, tbl) =>
        LowerGenericCallStep(IdToStr(id), ga, WvlOk(ws, ts, st), genv, g, tbl);
    lfa_aexpr: (FnArrowExpr(ps, body), ws, ts, env, genv, g, st, tbl) =>
        LowerArrowExprBound(BindLArrowParams(ps, ws, ts, env, genv, tbl), body, genv, g, st, tbl);
    lfa_taexpr: (FnArrowTypedExpr(ps, _, body), ws, ts, env, genv, g, st, tbl) =>
        LowerArrowExprBound(BindLArrowParams(ps, ws, ts, env, genv, tbl), body, genv, g, st, tbl);
    lfa_ablock: (FnArrowBlock(ps, body), ws, ts, env, genv, g, st, tbl) =>
        LowerArrowBlockBound(
            BindLArrowParams(ps, ws, ts, env, genv, tbl),
            body,
            CTypeCtor::TField(),
            genv,
            g,
            st,
            tbl,
        );
    lfa_tablock: (FnArrowTypedBlock(ps, ret, body), ws, ts, env, genv, g, st, tbl) =>
        LowerArrowTypedBlock(
            BindLArrowParams(ps, ws, ts, env, genv, tbl),
            ret,
            body,
            genv,
            g,
            st,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn BindLArrowParams(
    ps: Term<ArrowParamGroup>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLArrowParams;
    use ArrowParamGroupSyntax::*;
    use WValListCtor::*;
    use LEnvOrErrCtor::*;
    bap_empty: (EmptyArrowParams(), WNil(), _, env, _, _) =>
        OkLEnv(env, LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil()));
    bap_some: (ArrowParams(es), ws, ts, env, genv, tbl) =>
        BindLArrowParamElems(es, ws, ts, env, genv, tbl);
    #[k::equation(owise)]
    bap_err: (_, _, _, _, _, _) => ErrLEnv("arrow param count mismatch");
}

#[k::function(total, internal)]
pub fn BindLArrowParamElems(
    es: Term<ArrowParamElems>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLArrowParamElems;
    use ArrowParamElemsSyntax::*;
    use WValListCtor::*;
    use CTypeListCtor::*;
    bape_cons: (Cons(h, t), WCons(w, wt), TyCons(ty, tt), env, genv, tbl) =>
        BindLArrowParamNext(BindLArrowParamOne(h, w, ty, env, genv, tbl), t, wt, tt, genv, tbl);
    bape_cons_nw: (Cons(_, _), WNil(), _, _, _, _) => LEnvOrErrCtor::ErrLEnv("arrow param count mismatch");
    bape_cons_nt: (Cons(_, _), WCons(_, _), TyNil(), _, _, _) => LEnvOrErrCtor::ErrLEnv("arrow param count mismatch");
    #[k::equation(owise)]
    bape_last: (h, ws, ts, env, genv, tbl) => BindLArrowParamLast(h, ws, ts, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn BindLArrowParamNext(
    head: Term<LEnvOrErr>,
    t: Term<ArrowParamElems>,
    wt: Term<WValList>,
    tt: Term<CTypeList>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLArrowParamNext;
    use LEnvOrErrCtor::*;
    bapn_err: (ErrLEnv(m), _, _, _, _, _) => ErrLEnv(m);
    bapn_ok: (OkLEnv(env, _), t, wt, tt, genv, tbl) =>
        BindLArrowParamElems(t, wt, tt, env, genv, tbl);
}

#[k::function(total, internal)]
pub fn BindLArrowParamLast(
    h: Term<ArrowParam>,
    ws: Term<WValList>,
    ts: Term<CTypeList>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLArrowParamLast;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use LEnvOrErrCtor::*;
    bapl_ok: (h, WCons(w, WNil()), TyCons(ty, TyNil()), env, genv, tbl) =>
        BindLArrowParamOne(h, w, ty, env, genv, tbl);
    #[k::equation(owise)]
    bapl_err: (_, _, _, _, _, _) => ErrLEnv("arrow param count mismatch");
}

#[k::function(total, internal)]
pub fn BindLArrowParamOne(
    p: Term<ArrowParam>,
    w: Term<WVal>,
    ty: Term<CType>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLArrowParamOne;
    use ArrowParamSyntax::*;
    use DeclTableCtor::*;
    use LEnvCtor::*;
    use LEnvOrErrCtor::*;
    bapo_untyped: (ApUntyped(id), w, ty, env, _, _) =>
        OkLEnv(LEnvCons(IdToStr(id), w, ty, env), LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil()));
    bapo_typed: (ApTyped(id, syn_ty), w, _, env, genv, Decls(td, _, _, _, _, _, std)) =>
        BindLArrowParamTyped(IdToStr(id), w, ResolveValueType(syn_ty, genv, td, std), env);
}

#[k::function(total, internal)]
pub fn BindLArrowParamTyped(
    name: Term<String>,
    w: Term<WVal>,
    rty: Term<TypeOrErr>,
    env: Term<LEnv>,
) -> Term<LEnvOrErr>;

k::equations! {
    for BindLArrowParamTyped;
    use TypeOrErrCtor::*;
    use LEnvCtor::*;
    use LEnvOrErrCtor::*;
    bapt_err: (_, _, ErrTy(m), _) => ErrLEnv(m);
    bapt_ok: (n, w, OkTy(ty), env) =>
        OkLEnv(LEnvCons(n, w, ty, env), LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil()));
}

#[k::function(total, internal)]
pub fn LowerArrowExprBound(
    env_res: Term<LEnvOrErr>,
    body: Term<CompactExpr>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerArrowExprBound;
    use LEnvOrErrCtor::*;
    use WValResCtor::*;
    laeb_err: (ErrLEnv(m), _, _, _, _, _) => WvErr(m);
    laeb_ok: (OkLEnv(env, _), body, genv, g, st, tbl) => LowerExpr(body, env, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerArrowTypedBlock(
    env_res: Term<LEnvOrErr>,
    ret_syn: Term<CompactType>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerArrowTypedBlock;
    use DeclTableCtor::*;
    latb_go: (env_res, ret_syn, body, genv, g, st, Decls(td, m, l, c, w, cr, std)) =>
        LowerArrowTypedBlockRes(
            env_res,
            ResolveValueType(ret_syn, genv, td, std),
            body,
            genv,
            g,
            st,
            Decls(td, m, l, c, w, cr, std),
        );
}

#[k::function(total, internal)]
pub fn LowerArrowTypedBlockRes(
    env_res: Term<LEnvOrErr>,
    rty: Term<TypeOrErr>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerArrowTypedBlockRes;
    use TypeOrErrCtor::*;
    use WValResCtor::*;
    latbr_err: (_, ErrTy(m), _, _, _, _, _) => WvErr(m);
    latbr_ok: (env_res, OkTy(ret_ty), body, genv, g, st, tbl) =>
        LowerArrowBlockBound(env_res, body, ret_ty, genv, g, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerArrowBlockBound(
    env_res: Term<LEnvOrErr>,
    body: Term<CompactBlock>,
    ret_ty: Term<CType>,
    genv: Term<GenericEnv>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<WValRes>;

k::equations! {
    for LowerArrowBlockBound;
    use LEnvOrErrCtor::*;
    use WValResCtor::*;
    use ZIrOpCtor::*;
    labb_err: (ErrLEnv(m), _, _, _, _, _, _) => WvErr(m);
    labb_ok: (OkLEnv(env, _), body, ret_ty, genv, g, st, tbl) =>
        FinishHelperLower(
            LowerBlock(body, env, genv, g, ZOpImm(0), DefaultWVal(ret_ty), ret_ty, st, tbl),
            ret_ty,
        );
}

// ============================================================================
// Statement & Block lowering with SSA path-condition guards
// ============================================================================

#[k::function(total, internal)]
pub fn LowerBlock(
    blk: Term<CompactBlock>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    ret_flag: Term<ZIrOp>,
    ret_val: Term<WVal>,
    ret_ty: Term<CType>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerBlock;
    use CompactBlockSyntax::*;
    use LStmtResCtor::*;
    lb_empty: (EmptyBlock(), env, _, active, rf, rv, _, st, _) => LsOk(env, active, rf, rv, st);
    lb_stmts: (Block(ss), env, genv, active, rf, rv, rty, st, tbl) =>
        RestoreBlockScope(
            env,
            LowerStmtSeq(ss, env, genv, active, rf, rv, rty, st, tbl),
        );
}

#[k::function(total, internal)]
pub fn RestoreBlockScope(outer: Term<LEnv>, res: Term<LStmtRes>) -> Term<LStmtRes>;

k::equations! {
    for RestoreBlockScope;
    use LStmtResCtor::*;
    rbs_err: (_, LsErr(m)) => LsErr(m);
    rbs_ok: (outer, LsOk(_, active, rf, rv, st)) => LsOk(outer, active, rf, rv, st);
}

#[k::function(total, internal)]
pub fn LowerStmtSeq(
    ss: Term<StmtSeq>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    ret_flag: Term<ZIrOp>,
    ret_val: Term<WVal>,
    ret_ty: Term<CType>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerStmtSeq;
    use StmtSeqSyntax::*;
    lss_cons: (Cons(h, t), env, genv, active, rf, rv, rty, st, tbl) =>
        LowerStmtSeqNext(
            LowerStmt(h, env, genv, active, rf, rv, rty, st, tbl),
            t,
            genv,
            rty,
            tbl,
        );
    #[k::equation(owise)]
    lss_single: (s, env, genv, active, rf, rv, rty, st, tbl) =>
        LowerStmt(s, env, genv, active, rf, rv, rty, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerStmtSeqNext(
    head: Term<LStmtRes>,
    tail: Term<StmtSeq>,
    genv: Term<GenericEnv>,
    ret_ty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerStmtSeqNext;
    use LStmtResCtor::*;
    lssn_err: (LsErr(m), _, _, _, _) => LsErr(m);
    lssn_ok: (LsOk(env, active, rf, rv, st), tail, genv, rty, tbl) =>
        LowerStmtSeq(tail, env, genv, active, rf, rv, rty, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerStmt(
    stmt: Term<CompactStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    ret_flag: Term<ZIrOp>,
    ret_val: Term<WVal>,
    ret_ty: Term<CType>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerStmt;
    use NonIfStmtSyntax::*;
    use IfStmtSyntax::*;
    use LStmtResCtor::*;
    use ZIrOpCtor::*;

    ls_const_infer: (ConstInfer(pat, init), env, genv, active, rf, rv, _, st, tbl) =>
        LowerConstStep(pat, LowerExpr(init, env, genv, active, st, tbl), env, active, rf, rv);

    ls_const_typed: (ConstTyped(pat, ty_syn, init), env, genv, active, rf, rv, _, st, tbl) =>
        LowerConstTypedStep(
            pat,
            ty_syn,
            LowerExpr(init, env, genv, active, st, tbl),
            env,
            genv,
            active,
            rf,
            rv,
            tbl,
        );

    ls_ret_unit: (ReturnUnit(), env, _, active, rf, rv, _, st, _) =>
        LowerReturnValDone(
            WValResCtor::WvOk(
                WValCtor::WTuple(WValListCtor::WNil()),
                CTypeCtor::TTuple(CTypeListCtor::TyNil()),
                st,
            ),
            env,
            active,
            rf,
            rv,
            CTypeCtor::TTuple(CTypeListCtor::TyNil()),
        );

    ls_ret_val: (ReturnVal(e), env, genv, active, rf, rv, rty, st, tbl) =>
        LowerReturnValDone(LowerExpr(e, env, genv, active, st, tbl), env, active, rf, rv, rty);

    ls_assign: (AssignStmt(target, rhs), env, genv, active, rf, rv, _, st, tbl) =>
        LowerAssignStep(0, target, LowerExpr(rhs, env, genv, active, st, tbl), env, active, rf, rv);

    ls_add_assign: (AddAssignStmt(target, rhs), env, genv, active, rf, rv, _, st, tbl) =>
        LowerAssignStep(1, target, LowerExpr(rhs, env, genv, active, st, tbl), env, active, rf, rv);

    ls_sub_assign: (SubAssignStmt(target, rhs), env, genv, active, rf, rv, _, st, tbl) =>
        LowerAssignStep(2, target, LowerExpr(rhs, env, genv, active, st, tbl), env, active, rf, rv);

    ls_for_range: (ForRangeStmt(id, lo_sz, hi_sz, body), env, genv, active, rf, rv, rty, st, tbl) =>
        LowerForRangeStart(
            IdToStr(id),
            ResolveTSize(lo_sz, genv),
            ResolveTSize(hi_sz, genv),
            body,
            env,
            genv,
            active,
            rf,
            rv,
            rty,
            st,
            tbl,
        );

    ls_for_each: (ForEachStmt(id, iter_e, body), env, genv, active, rf, rv, rty, st, tbl) =>
        LowerForEachStart(
            IdToStr(id),
            LowerExpr(iter_e, env, genv, active, st, tbl),
            body,
            env,
            genv,
            active,
            rf,
            rv,
            rty,
            tbl,
        );

    ls_expr: (ExprStmt(e), env, genv, active, rf, rv, _, st, tbl) =>
        LowerExprStmtDone(LowerExpr(e, env, genv, active, st, tbl), env, active, rf, rv);

    ls_block: (BlockStmt(blk), env, genv, active, rf, rv, rty, st, tbl) =>
        LowerBlock(blk, env, genv, active, rf, rv, rty, st, tbl);

    ls_if_only: (IfOnly(cond, then_s), env, genv, active, rf, rv, rty, st, tbl) =>
        LowerIfStep1(
            LowerExpr(cond, env, genv, active, st, tbl),
            then_s,
            NonIfStmtSyntax::BlockStmt(CompactBlockSyntax::EmptyBlock()),
            env,
            genv,
            active,
            rf,
            rv,
            rty,
            tbl,
        );

    ls_if_else: (IfElse(cond, then_s, else_s), env, genv, active, rf, rv, rty, st, tbl) =>
        LowerIfStep1(
            LowerExpr(cond, env, genv, active, st, tbl),
            then_s,
            else_s,
            env,
            genv,
            active,
            rf,
            rv,
            rty,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn LowerConstStep(
    pat: Term<CompactPat>,
    init_res: Term<WValRes>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerConstStep;
    use WValResCtor::*;
    use LStmtResCtor::*;
    lcst_err: (_, WvErr(m), _, _, _, _) => LsErr(m);
    lcst_ok: (pat, WvOk(w, ty, st), env, active, rf, rv) =>
        WrapBindLPatStmt(BindLPat(pat, w, ty, env, st), active, rf, rv);
}

#[k::function(total, internal)]
pub fn LowerConstTypedStep(
    pat: Term<CompactPat>,
    ty_syn: Term<CompactType>,
    init_res: Term<WValRes>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerConstTypedStep;
    use WValResCtor::*;
    use DeclTableCtor::*;
    use LStmtResCtor::*;
    lcts_err: (_, _, WvErr(m), _, _, _, _, _, _) => LsErr(m);
    lcts_ok: (pat, ty_syn, WvOk(w, _, st), env, genv, active, rf, rv, Decls(td, _, _, _, _, _, std)) =>
        LowerConstTypedRes(pat, w, ResolveValueType(ty_syn, genv, td, std), env, active, rf, rv, st);
}

#[k::function(total, internal)]
pub fn LowerConstTypedRes(
    pat: Term<CompactPat>,
    w: Term<WVal>,
    rty: Term<TypeOrErr>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    st: Term<LState>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerConstTypedRes;
    use TypeOrErrCtor::*;
    use LStmtResCtor::*;
    lctr_err: (_, _, ErrTy(m), _, _, _, _, _) => LsErr(m);
    lctr_ok: (pat, w, OkTy(ty), env, active, rf, rv, st) =>
        WrapBindLPatStmt(BindLPat(pat, w, ty, env, st), active, rf, rv);
}

#[k::function(total, internal)]
pub fn WrapBindLPatStmt(
    res: Term<LEnvOrErr>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
) -> Term<LStmtRes>;

k::equations! {
    for WrapBindLPatStmt;
    use LEnvOrErrCtor::*;
    use LStmtResCtor::*;
    wbps_err: (ErrLEnv(m), _, _, _) => LsErr(m);
    wbps_ok: (OkLEnv(env, st), active, rf, rv) => LsOk(env, active, rf, rv, st);
}

#[k::function(total, internal)]
pub fn LowerExprStmtDone(
    res: Term<WValRes>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerExprStmtDone;
    use WValResCtor::*;
    use LStmtResCtor::*;
    lesd_err: (WvErr(m), _, _, _, _) => LsErr(m);
    lesd_ok: (WvOk(_, _, st), env, active, rf, rv) => LsOk(env, active, rf, rv, st);
}

/// Update `ret_val` and `ret_flag` under `active`, and set subsequent `active` to `0`
/// (since control in this block has now returned on any path that was `active`).
#[k::function(total, internal)]
pub fn LowerReturnValDone(
    val_res: Term<WValRes>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    old_rv: Term<WVal>,
    ret_ty: Term<CType>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerReturnValDone;
    use WValResCtor::*;
    use LStmtResCtor::*;
    lrvd_err: (WvErr(m), _, _, _, _, _) => LsErr(m);
    lrvd_ok: (WvOk(w, _, st), env, active, rf, old_rv, rty) =>
        LowerReturnValMerged(
            CondSelectWVal(active, w, old_rv, rty, st),
            env,
            active,
            rf,
        );
}

#[k::function(total, internal)]
pub fn LowerReturnValMerged(
    sel_res: Term<WValRes>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerReturnValMerged;
    use WValResCtor::*;
    use ZIrOpCtor::*;
    use LStmtResCtor::*;
    lrvm_err: (WvErr(m), _, _, _) => LsErr(m);
    lrvm_ok: (WvOk(new_rv, _, st), env, active, rf) =>
        LowerReturnFlagMerged(EmitCondSelect(active, ZOpImm(1), rf, st), env, new_rv);
}

#[k::function(total, internal)]
pub fn LowerReturnFlagMerged(
    rf_res: Term<OpRes>,
    env: Term<LEnv>,
    new_rv: Term<WVal>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerReturnFlagMerged;
    use OpResCtor::*;
    use ZIrOpCtor::*;
    use LStmtResCtor::*;
    lrfm_err: (OpErr(m), _, _) => LsErr(m);
    lrfm_ok: (OpOk(new_rf, st), env, new_rv) => LsOk(env, ZOpImm(0), new_rf, new_rv, st);
}

/// Guarded assignment (`=`, `+=`, `-=`) to local variable (or write-only ledger no-op).
#[k::function(total, internal)]
pub fn LowerAssignStep(
    kind: Term<Int>,
    target: Term<CompactExpr>,
    rhs_res: Term<WValRes>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerAssignStep;
    use WValResCtor::*;
    use CompactExprSyntax::*;
    use LStmtResCtor::*;
    lasg_err: (_, _, WvErr(m), _, _, _, _) => LsErr(m);
    lasg_var: (kind, VarRef(id), WvOk(wr, tr, st), env, active, rf, rv) =>
        LowerAssignVar(kind, IdToStr(id), LookupLEnv(IdToStr(id), env), wr, tr, env, active, rf, rv, st);
    #[k::equation(owise)]
    lasg_led: (_, _, WvOk(_, _, st), env, active, rf, rv) => LsOk(env, active, rf, rv, st);
}

#[k::function(total, internal)]
pub fn LowerAssignVar(
    kind: Term<Int>,
    name: Term<String>,
    found: Term<OptWBinding>,
    wr: Term<WVal>,
    tr: Term<CType>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    st: Term<LState>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerAssignVar;
    use OptWBindingCtor::*;
    use LStmtResCtor::*;
    // Ledger variable (not in local LEnv): write-only no-op
    lav_led: (_, _, NoWBind(), _, _, env, active, rf, rv, st) => LsOk(env, active, rf, rv, st);
    lav_set: (0, n, SomeWBind(ow, ty), wr, _, env, active, rf, rv, st) =>
        LowerAssignApply(n, CondSelectWVal(active, wr, ow, ty, st), env, active, rf, rv);
    lav_add: (1, n, SomeWBind(ow, ty), wr, tr, env, active, rf, rv, st) =>
        LowerAssignComputed(n, ow, ty, LowerAdd(ow, ty, wr, tr, st), env, active, rf, rv);
    lav_sub: (2, n, SomeWBind(ow, ty), wr, tr, env, active, rf, rv, st) =>
        LowerAssignComputed(n, ow, ty, LowerSub(ow, ty, wr, tr, active, st), env, active, rf, rv);
    #[k::equation(owise)]
    lav_err: (_, _, _, _, _, _, _, _, _, _) => LsErr("invalid assignment kind");
}

#[k::function(total, internal)]
pub fn LowerAssignComputed(
    name: Term<String>,
    ow: Term<WVal>,
    ty: Term<CType>,
    res: Term<WValRes>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerAssignComputed;
    use WValResCtor::*;
    use LStmtResCtor::*;
    lac_err: (_, _, _, WvErr(m), _, _, _, _) => LsErr(m);
    lac_ok: (n, ow, ty, WvOk(nw, _, st), env, active, rf, rv) =>
        LowerAssignApply(n, CondSelectWVal(active, nw, ow, ty, st), env, active, rf, rv);
}

#[k::function(total, internal)]
pub fn LowerAssignApply(
    name: Term<String>,
    sel: Term<WValRes>,
    env: Term<LEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerAssignApply;
    use WValResCtor::*;
    use LStmtResCtor::*;
    laa_err: (_, WvErr(m), _, _, _, _) => LsErr(m);
    laa_ok: (n, WvOk(w, _, st), env, active, rf, rv) =>
        LsOk(UpdateLEnv(n, w, env), active, rf, rv, st);
}

// ----------------------------------------------------------------------------
// If / Else SSA lowering with branch guard splitting and merging
// ----------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn LowerIfStep1(
    cond_res: Term<WValRes>,
    then_s: Term<NonIfStmt>,
    else_s: Term<CompactStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfStep1;
    use WValResCtor::*;
    use WValCtor::*;
    use LStmtResCtor::*;
    lifs1_err: (WvErr(m), _, _, _, _, _, _, _, _, _) => LsErr(m);
    lifs1_ok: (WvOk(WAtom(vc), _, st), ts, es, env, genv, active, rf, rv, rty, tbl) =>
        LowerIfStep2(vc, GuardAnd(active, vc, st), ts, es, env, genv, active, rf, rv, rty, tbl);
    #[k::equation(owise)]
    lifs1_bad: (_, _, _, _, _, _, _, _, _, _) => LsErr("if condition must be boolean");
}

#[k::function(total, internal)]
pub fn LowerIfStep2(
    vc: Term<ZIrOp>,
    gt_res: Term<OpRes>,
    ts: Term<NonIfStmt>,
    es: Term<CompactStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfStep2;
    use OpResCtor::*;
    use LStmtResCtor::*;
    lifs2_err: (_, OpErr(m), _, _, _, _, _, _, _, _, _) => LsErr(m);
    lifs2_ok: (vc, OpOk(gt, st), ts, es, env, genv, active, rf, rv, rty, tbl) =>
        LowerIfStep3(
            vc,
            LowerStmt(ts, env, genv, gt, rf, rv, rty, st, tbl),
            es,
            env,
            genv,
            active,
            rf,
            rv,
            rty,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn LowerIfStep3(
    vc: Term<ZIrOp>,
    then_res: Term<LStmtRes>,
    es: Term<CompactStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfStep3;
    use LStmtResCtor::*;
    lifs3_err: (_, LsErr(m), _, _, _, _, _, _, _, _) => LsErr(m);
    lifs3_ok: (vc, LsOk(env_t, _, rf_t, rv_t, st), es, env, genv, active, rf, rv, rty, tbl) =>
        LowerIfStep3Not(vc, env_t, rf_t, rv_t, GuardNot(vc, st), es, env, genv, active, rf, rv, rty, tbl);
}

#[k::function(total, internal)]
pub fn LowerIfStep3Not(
    vc: Term<ZIrOp>,
    env_t: Term<LEnv>,
    rf_t: Term<ZIrOp>,
    rv_t: Term<WVal>,
    nvc_res: Term<OpRes>,
    es: Term<CompactStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfStep3Not;
    use OpResCtor::*;
    use LStmtResCtor::*;
    lifs3n_err: (_, _, _, _, OpErr(m), _, _, _, _, _, _, _, _) => LsErr(m);
    lifs3n_ok: (vc, env_t, rf_t, rv_t, OpOk(nvc, st), es, env, genv, active, rf, rv, rty, tbl) =>
        LowerIfStep4(vc, env_t, rf_t, rv_t, GuardAnd(active, nvc, st), es, env, genv, active, rf, rv, rty, tbl);
}

#[k::function(total, internal)]
pub fn LowerIfStep4(
    vc: Term<ZIrOp>,
    env_t: Term<LEnv>,
    rf_t: Term<ZIrOp>,
    rv_t: Term<WVal>,
    ge_res: Term<OpRes>,
    es: Term<CompactStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfStep4;
    use OpResCtor::*;
    use LStmtResCtor::*;
    lifs4_err: (_, _, _, _, OpErr(m), _, _, _, _, _, _, _, _) => LsErr(m);
    lifs4_ok: (vc, env_t, rf_t, rv_t, OpOk(ge, st), es, env, genv, active, rf, rv, rty, tbl) =>
        LowerIfMerge1(
            vc,
            env,
            env_t,
            rf_t,
            rv_t,
            LowerStmt(es, env, genv, ge, rf, rv, rty, st, tbl),
            active,
            rty,
        );
}

#[k::function(total, internal)]
pub fn LowerIfMerge1(
    vc: Term<ZIrOp>,
    base: Term<LEnv>,
    env_t: Term<LEnv>,
    rf_t: Term<ZIrOp>,
    rv_t: Term<WVal>,
    else_res: Term<LStmtRes>,
    outer_active: Term<ZIrOp>,
    rty: Term<CType>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfMerge1;
    use LStmtResCtor::*;
    lifm1_err: (_, _, _, _, _, LsErr(m), _, _) => LsErr(m);
    lifm1_ok: (vc, base, env_t, rf_t, rv_t, LsOk(env_e, _, rf_e, rv_e, st), outer_active, rty) =>
        LowerIfMerge2(
            vc,
            MergeLEnvs(vc, base, env_t, env_e, st),
            rf_t,
            rf_e,
            rv_t,
            rv_e,
            outer_active,
            rty,
        );
}

#[k::function(total, internal)]
pub fn LowerIfMerge2(
    vc: Term<ZIrOp>,
    env_res: Term<LEnvOrErr>,
    rf_t: Term<ZIrOp>,
    rf_e: Term<ZIrOp>,
    rv_t: Term<WVal>,
    rv_e: Term<WVal>,
    outer_active: Term<ZIrOp>,
    rty: Term<CType>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfMerge2;
    use LEnvOrErrCtor::*;
    use LStmtResCtor::*;
    lifm2_err: (_, ErrLEnv(m), _, _, _, _, _, _) => LsErr(m);
    lifm2_ok: (vc, OkLEnv(menv, st), rf_t, rf_e, rv_t, rv_e, outer_active, rty) =>
        LowerIfMerge3(
            vc,
            menv,
            EmitCondSelect(vc, rf_t, rf_e, st),
            rv_t,
            rv_e,
            outer_active,
            rty,
        );
}

#[k::function(total, internal)]
pub fn LowerIfMerge3(
    vc: Term<ZIrOp>,
    menv: Term<LEnv>,
    rf_res: Term<OpRes>,
    rv_t: Term<WVal>,
    rv_e: Term<WVal>,
    outer_active: Term<ZIrOp>,
    rty: Term<CType>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfMerge3;
    use OpResCtor::*;
    use LStmtResCtor::*;
    lifm3_err: (_, _, OpErr(m), _, _, _, _) => LsErr(m);
    lifm3_ok: (vc, menv, OpOk(mrf, st), rv_t, rv_e, outer_active, rty) =>
        LowerIfMerge4(menv, mrf, CondSelectWVal(vc, rv_t, rv_e, rty, st), outer_active);
}

#[k::function(total, internal)]
pub fn LowerIfMerge4(
    menv: Term<LEnv>,
    mrf: Term<ZIrOp>,
    rv_res: Term<WValRes>,
    outer_active: Term<ZIrOp>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfMerge4;
    use WValResCtor::*;
    use LStmtResCtor::*;
    lifm4_err: (_, _, WvErr(m), _) => LsErr(m);
    lifm4_ok: (menv, mrf, WvOk(mrv, _, st), outer_active) =>
        LowerIfMerge5(menv, mrf, mrv, GuardNot(mrf, st), outer_active);
}

#[k::function(total, internal)]
pub fn LowerIfMerge5(
    menv: Term<LEnv>,
    mrf: Term<ZIrOp>,
    mrv: Term<WVal>,
    not_rf: Term<OpRes>,
    outer_active: Term<ZIrOp>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfMerge5;
    use OpResCtor::*;
    use LStmtResCtor::*;
    lifm5_err: (_, _, _, OpErr(m), _) => LsErr(m);
    lifm5_ok: (menv, mrf, mrv, OpOk(nmrf, st), outer_active) =>
        LowerIfMergeDone(menv, mrf, mrv, GuardAnd(outer_active, nmrf, st));
}

#[k::function(total, internal)]
pub fn LowerIfMergeDone(
    menv: Term<LEnv>,
    mrf: Term<ZIrOp>,
    mrv: Term<WVal>,
    next_active: Term<OpRes>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerIfMergeDone;
    use OpResCtor::*;
    use LStmtResCtor::*;
    lifmd_err: (_, _, _, OpErr(m)) => LsErr(m);
    lifmd_ok: (menv, mrf, mrv, OpOk(na, st)) => LsOk(menv, na, mrf, mrv, st);
}

// ----------------------------------------------------------------------------
// Static `for` loop unrolling (`lo..hi` and `for (const x of vec)`)
// ----------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn LowerForRangeStart(
    name: Term<String>,
    lo: Term<IntOrErr>,
    hi: Term<IntOrErr>,
    body: Term<NonIfStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerForRangeStart;
    use IntOrErrCtor::*;
    use LStmtResCtor::*;
    lfrs_elo: (_, ErrInt(m), _, _, _, _, _, _, _, _, _, _) => LsErr(m);
    lfrs_ehi: (_, OkInt(_), ErrInt(m), _, _, _, _, _, _, _, _, _) => LsErr(m);
    lfrs_ok: (n, OkInt(lo), OkInt(hi), body, env, genv, active, rf, rv, rty, st, tbl) =>
        LowerForRangeLoop(n, lo, hi, body, env, genv, active, rf, rv, rty, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerForRangeLoop(
    name: Term<String>,
    cur: Term<Int>,
    hi: Term<Int>,
    body: Term<NonIfStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes> {
    if cur >= hi {
        LStmtResCtor::LsOk(env, active, rf, rv, st)
    } else {
        LowerForRangeNext(
            name,
            cur,
            hi,
            body,
            env,
            LowerStmt(
                body,
                LEnvCtor::LEnvCons(
                    name,
                    WValCtor::WAtom(ZIrOpCtor::ZOpImm(cur)),
                    CTypeCtor::TUint(hi - 1),
                    env,
                ),
                genv,
                active,
                rf,
                rv,
                rty,
                st,
                tbl,
            ),
            genv,
            rty,
            tbl,
        )
    }
}

#[k::function(total, internal)]
pub fn LowerForRangeNext(
    name: Term<String>,
    cur: Term<Int>,
    hi: Term<Int>,
    body: Term<NonIfStmt>,
    outer: Term<LEnv>,
    step_res: Term<LStmtRes>,
    genv: Term<GenericEnv>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerForRangeNext;
    use LStmtResCtor::*;
    lfrn_err: (_, _, _, _, _, LsErr(m), _, _, _) => LsErr(m);
    lfrn_ok: (n, cur, hi, body, outer, LsOk(_, active, rf, rv, st), genv, rty, tbl) =>
        LowerForRangeLoop(n, cur + 1, hi, body, outer, genv, active, rf, rv, rty, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerForEachStart(
    name: Term<String>,
    iter_res: Term<WValRes>,
    body: Term<NonIfStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerForEachStart;
    use WValResCtor::*;
    use LStmtResCtor::*;
    lfes_err: (_, WvErr(m), _, _, _, _, _, _, _, _) => LsErr(m);
    lfes_ok: (n, WvOk(w, ty, st), body, env, genv, active, rf, rv, rty, tbl) =>
        LowerForEachUnpack(n, w, PeelNewType(ty), body, env, genv, active, rf, rv, rty, st, tbl);
}

#[k::function(total, internal)]
pub fn LowerForEachUnpack(
    name: Term<String>,
    w: Term<WVal>,
    ty: Term<CType>,
    body: Term<NonIfStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerForEachUnpack;
    use WValCtor::*;
    use CTypeCtor::*;
    use LStmtResCtor::*;
    lfeu_vec: (n, WTuple(ws), TVector(_, ety), body, env, genv, active, rf, rv, rty, st, tbl) =>
        LowerForEachLoop(n, ws, ety, body, env, genv, active, rf, rv, rty, st, tbl);
    #[k::equation(owise)]
    lfeu_err: (_, _, _, _, _, _, _, _, _, _, _, _) => LsErr("for-of expects Vector");
}

#[k::function(total, internal)]
pub fn LowerForEachLoop(
    name: Term<String>,
    ws: Term<WValList>,
    ety: Term<CType>,
    body: Term<NonIfStmt>,
    env: Term<LEnv>,
    genv: Term<GenericEnv>,
    active: Term<ZIrOp>,
    rf: Term<ZIrOp>,
    rv: Term<WVal>,
    rty: Term<CType>,
    st: Term<LState>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerForEachLoop;
    use WValListCtor::*;
    use LEnvCtor::*;
    use LStmtResCtor::*;
    lfel_nil: (_, WNil(), _, _, env, _, active, rf, rv, _, st, _) =>
        LsOk(env, active, rf, rv, st);
    lfel_cons: (n, WCons(h, t), ety, body, env, genv, active, rf, rv, rty, st, tbl) =>
        LowerForEachNext(
            n,
            t,
            ety,
            body,
            env,
            LowerStmt(body, LEnvCons(n, h, ety, env), genv, active, rf, rv, rty, st, tbl),
            genv,
            rty,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn LowerForEachNext(
    name: Term<String>,
    rest: Term<WValList>,
    ety: Term<CType>,
    body: Term<NonIfStmt>,
    outer: Term<LEnv>,
    step_res: Term<LStmtRes>,
    genv: Term<GenericEnv>,
    rty: Term<CType>,
    tbl: Term<DeclTable>,
) -> Term<LStmtRes>;

k::equations! {
    for LowerForEachNext;
    use LStmtResCtor::*;
    lfen_err: (_, _, _, _, _, LsErr(m), _, _, _) => LsErr(m);
    lfen_ok: (n, rest, ety, body, outer, LsOk(_, active, rf, rv, st), genv, rty, tbl) =>
        LowerForEachLoop(n, rest, ety, body, outer, genv, active, rf, rv, rty, st, tbl);
}

// ============================================================================
// Top-level entry circuit lowering & ZKIR evaluation
// ============================================================================

#[k::function(total, internal)]
pub fn AllocEntryParams(params: Term<ParamSigList>, st: Term<LState>) -> Term<LParamsRes>;

k::equations! {
    for AllocEntryParams;
    use ParamSigListCtor::*;
    use LEnvCtor::*;
    use ZIrInputListCtor::*;
    use LParamsResCtor::*;
    aep_nil: (PsNil(), st) => LpOk(LEnvNil(), ZInNil(), st);
    aep_cons: (PsCons(pn, pty, pt), st) =>
        AllocEntryParamsStep(pn, pty, AllocInputWVal(pty, st), pt);
}

#[k::function(total, internal)]
pub fn AllocEntryParamsStep(
    pn: Term<String>,
    pty: Term<CType>,
    head: Term<InputBindRes>,
    pt: Term<ParamSigList>,
) -> Term<LParamsRes>;

k::equations! {
    for AllocEntryParamsStep;
    use InputBindResCtor::*;
    aeps_go: (pn, pty, InBind(w, ins, st), pt) =>
        JoinEntryParam(pn, w, pty, ins, AllocEntryParams(pt, st));
}

#[k::function(total, internal)]
pub fn JoinEntryParam(
    pn: Term<String>,
    w: Term<WVal>,
    pty: Term<CType>,
    hins: Term<ZIrInputList>,
    tail: Term<LParamsRes>,
) -> Term<LParamsRes>;

k::equations! {
    for JoinEntryParam;
    use LParamsResCtor::*;
    use LEnvCtor::*;
    jep_go: (pn, w, pty, hins, LpOk(env, tins, st)) =>
        LpOk(LEnvCons(pn, w, pty, env), AppendZIrInputs(hins, tins), st);
}

/// Lower an exported entry circuit into a standalone ZKIR v3.1 `ZIrCircuit`.
#[k::function(total, internal)]
pub fn LowerEntryCircuit(entry: Term<String>, tbl: Term<DeclTable>) -> Term<LowerCircuitRes>;

k::equations! {
    for LowerEntryCircuit;
    use DeclTableCtor::*;
    lec_go: (entry, Decls(td, m, l, c, wits, cirs, std)) =>
        LowerEntryFound(LookupCircuit(entry, cirs), Decls(td, m, l, c, wits, cirs, std));
}

#[k::function(total, internal)]
pub fn LowerEntryFound(cir: Term<OptCircuit>, tbl: Term<DeclTable>) -> Term<LowerCircuitRes>;

k::equations! {
    for LowerEntryFound;
    use OptCircuitCtor::*;
    use DeclTableCtor::*;
    use LowerCircuitResCtor::*;

    lef_none: (NoCir(), _) => LcErr("unknown entry circuit");
    lef_unexported: (SomeCir(false, _, _, _, _, _, _), _) => LcErr("entry circuit is not exported");
    lef_ok: (SomeCir(true, _, _, ps, ret, body, cg), Decls(td, m, l, c, wits, cirs, std)) =>
        LowerEntryResolved(
            ResolveParams(ps, cg, td, std),
            ResolveValueType(ret, cg, td, std),
            body,
            cg,
            Decls(td, m, l, c, wits, cirs, std),
        );
}

#[k::function(total, internal)]
pub fn LowerEntryResolved(
    ps_res: Term<ParamSigListOrErr>,
    ret_res: Term<TypeOrErr>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<LowerCircuitRes>;

k::equations! {
    for LowerEntryResolved;
    use ParamSigListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use LowerCircuitResCtor::*;
    ler_ep: (ErrPs(m), _, _, _, _) => LcErr(m);
    ler_er: (OkPs(_), ErrTy(m), _, _, _) => LcErr(m);
    ler_ok: (OkPs(params), OkTy(ret_ty), body, genv, tbl) =>
        LowerEntryWithParams(
            params,
            ret_ty,
            AllocEntryParams(params, LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil())),
            body,
            genv,
            tbl,
        );
}

#[k::function(total, internal)]
pub fn LowerEntryWithParams(
    params: Term<ParamSigList>,
    ret_ty: Term<CType>,
    alloc: Term<LParamsRes>,
    body: Term<CompactBlock>,
    genv: Term<GenericEnv>,
    tbl: Term<DeclTable>,
) -> Term<LowerCircuitRes>;

k::equations! {
    for LowerEntryWithParams;
    use LParamsResCtor::*;
    use ZIrOpCtor::*;
    lewp_go: (params, ret_ty, LpOk(env, in_decls, st), body, genv, tbl) =>
        FinishEntryCircuit(
            params,
            ret_ty,
            in_decls,
            LowerBlock(body, env, genv, ZOpImm(1), ZOpImm(0), DefaultWVal(ret_ty), ret_ty, st, tbl),
        );
}

#[k::function(total, internal)]
pub fn FinishEntryCircuit(
    params: Term<ParamSigList>,
    ret_ty: Term<CType>,
    in_decls: Term<ZIrInputList>,
    body_res: Term<LStmtRes>,
) -> Term<LowerCircuitRes>;

k::equations! {
    for FinishEntryCircuit;
    use LStmtResCtor::*;
    use LStateCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use ZIrCircuitCtor::*;
    use LowerCircuitResCtor::*;

    fec_err: (_, _, _, LsErr(m)) => LcErr(m);
    fec_ok: (params, ret_ty, in_decls, LsOk(_, _, _, ret_val, st)) =>
        FinishEntryCircuitEmit(
            params,
            ret_ty,
            in_decls,
            ret_val,
            PushInstr(ZOutput(FlattenWVal(ret_val)), st),
        );
}

#[k::function(total, internal)]
pub fn FinishEntryCircuitEmit(
    params: Term<ParamSigList>,
    ret_ty: Term<CType>,
    in_decls: Term<ZIrInputList>,
    ret_val: Term<WVal>,
    final_st: Term<LState>,
) -> Term<LowerCircuitRes>;

k::equations! {
    for FinishEntryCircuitEmit;
    use LStateCtor::*;
    use ZIrInstrListCtor::*;
    use ZIrCircuitCtor::*;
    use LowerCircuitResCtor::*;

    fece_ok: (params, ret_ty, in_decls, _, LState(_, rev_instrs)) =>
        LcOk(
            ZCircuit(
                in_decls,
                ZIrRepeatNativeTypes(WireCount(ret_ty)),
                false,
                ReverseZIrInstrs(rev_instrs, ZInsNil()),
            ),
            params,
            ret_ty,
        );
}

// ============================================================================
// End-to-end Lower + Encode + EvalZIrCircuit + Decode
// ============================================================================

#[k::function(total, internal)]
pub fn LowerAndEvalEntryNoWits(
    entry: Term<String>,
    args: Term<TestArgGroup>,
    tbl: Term<DeclTable>,
) -> Term<LowerEvalRes> {
    LowerAndEvalWithCircuit(
        LowerEntryCircuit(entry, tbl),
        args,
        WitnessQueueOrErrCtor::OkWq(WitnessQueueCtor::WqNil()),
        tbl,
    )
}

#[k::function(total, internal)]
pub fn LowerAndEvalEntry(
    entry: Term<String>,
    args: Term<TestArgGroup>,
    wits: Term<WitnessGroup>,
    tbl: Term<DeclTable>,
) -> Term<LowerEvalRes> {
    LowerAndEvalWithCircuit(
        LowerEntryCircuit(entry, tbl),
        args,
        BuildWitnessQueue(wits, tbl),
        tbl,
    )
}

#[k::function(total, internal)]
pub fn LowerAndEvalWithCircuit(
    circ_res: Term<LowerCircuitRes>,
    args: Term<TestArgGroup>,
    wq_res: Term<WitnessQueueOrErr>,
    tbl: Term<DeclTable>,
) -> Term<LowerEvalRes>;

k::equations! {
    for LowerAndEvalWithCircuit;
    use LowerCircuitResCtor::*;
    use LowerEvalResCtor::*;
    laewc_err: (LcErr(m), _, _, _) => LeErr(m, "");
    laewc_ok: (LcOk(circ, params, ret_ty), args, wq_res, tbl) =>
        LowerAndEvalBind(circ, RenderZkirJson(circ), params, ret_ty, BindTestArgs(args, params), wq_res, tbl);
}

#[k::function(total, internal)]
pub fn LowerAndEvalBind(
    circ: Term<ZIrCircuit>,
    json: Term<String>,
    params: Term<ParamSigList>,
    ret_ty: Term<CType>,
    args_env: Term<ValEnvOrErr>,
    wq_res: Term<WitnessQueueOrErr>,
    tbl: Term<DeclTable>,
) -> Term<LowerEvalRes>;

k::equations! {
    for LowerAndEvalBind;
    use ValEnvOrErrCtor::*;
    use WitnessQueueOrErrCtor::*;
    use LowerEvalResCtor::*;

    laebd_ea: (_, json, _, _, ErrVEnv(m), _, _) => LeErr(m, json);
    laebd_ew: (_, json, _, _, OkVEnv(_), ErrWq(m), _) => LeErr(m, json);
    laebd_ok: (circ, json, params, ret_ty, OkVEnv(env), OkWq(wq), tbl) =>
        LowerAndEvalRun(circ, json, ret_ty, EncodeEntryArgs(env, params), EncodeWitnessQueue(wq, tbl));
}

#[k::function(total, internal)]
pub fn LowerAndEvalRun(
    circ: Term<ZIrCircuit>,
    json: Term<String>,
    ret_ty: Term<CType>,
    in_frs: Term<ZIrIntList>,
    priv_res: Term<ZIrIntsOrErr>,
) -> Term<LowerEvalRes>;

k::equations! {
    for LowerAndEvalRun;
    use ZIrIntsOrErrCtor::*;
    use LowerEvalResCtor::*;

    laer_ep: (_, json, _, _, ZErrInts(m)) => LeErr(m, json);
    laer_ok: (circ, json, ret_ty, in_frs, ZOkInts(priv_frs)) =>
        LowerAndEvalDecode(EvalZIrCircuit(circ, in_frs, priv_frs), ret_ty, json);
}

#[k::function(total, internal)]
pub fn LowerAndEvalDecode(
    eval_res: Term<ZIrEvalRes>,
    ret_ty: Term<CType>,
    json: Term<String>,
) -> Term<LowerEvalRes>;

k::equations! {
    for LowerAndEvalDecode;
    use ZIrEvalResCtor::*;
    use LowerEvalResCtor::*;

    laed_err: (ZEvalErr(m), _, json) => LeErr(m, json);
    laed_ok: (ZEvalOk(out_frs, _), ret_ty, json) =>
        WrapDecodedLowerRes(DecodeFrsToCVal(out_frs, ret_ty), json);
}

#[k::function(total, internal)]
pub fn WrapDecodedLowerRes(res: Term<ValOrErr>, json: Term<String>) -> Term<LowerEvalRes>;

k::equations! {
    for WrapDecodedLowerRes;
    use ValOrErrCtor::*;
    use LowerEvalResCtor::*;

    wdlr_err: (ErrVal(m), json) => LeErr(m, json);
    wdlr_ok: (OkVal(v), json) => LeOk(v, json);
}
