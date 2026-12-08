//! Lowering helpers for arithmetic, comparisons, casts, `Bytes<n>` packing/unpacking,
//! and constant/dynamic indexing & slicing into ZKIR v3.1 SSA instructions.

use k::builtin::string::String;
use k::builtin::Int;
use k::{KResult, Term};

use compact_krs::semantics::values::{
    CFieldTyList, CFieldTyListCtor, CIntList, CIntListCtor, CType, CTypeCtor, CTypeList,
    CTypeListCtor, NameListLen, PeelNewType, Pow2, TypeListLen, TypeListSlice,
};
use zkir_krs::ir::{ZIrOp, ZIrOpCtor, ZIrOpList, ZIrOpListCtor};

use crate::wire::{
    BitWidthOf, BytesChunkSizesRev, CondSelectWVal, ConsWFieldListRes, ConsWValListRes,
    DefaultWVal, EmitAdd, EmitCondSelect, EmitDivModPow2, EmitGuardedAssert, EmitGuardedRangeCheck,
    EmitLessThan, EmitMul, EmitNeg, EmitNot, EmitTestEq, EncodeBytesToLimbsRev, LState, MaxInt2,
    OpListRes, OpListResCtor, OpPairRes, OpPairResCtor, OpRes, OpResCtor, RepeatZeroOps,
    ReverseZIrOps, WFieldList, WFieldListCtor, WFieldListRes, WFieldListResCtor, WVal, WValCtor,
    WValList, WValListCtor, WValListRes, WValListResCtor, WValListSlice, WValRes, WValResCtor,
    WrapOpAsWAtom, WrapOpListAsWBytes, WrapWFieldListAsWStruct, WrapWValListAsWTuple,
};

k::sorts! {
    WValListOnlyRes: KResult;
}

#[k::constructors(sort = WValListOnlyRes, result = k::KResult, internal)]
pub enum WValListOnlyResCtor {
    #[k::syntax("#wvloOk ( {vals} , {st} )")]
    WvloOk { vals: WValList, st: LState },
    #[k::syntax("#wvloErr ( {msg} )")]
    WvloErr { msg: String },
}

// ============================================================================
// Constant bytes -> WBytes helper
// ============================================================================

#[k::function(total, internal)]
pub fn IntListToImmOps(xs: Term<zkir_krs::ir::ZIrIntList>) -> Term<ZIrOpList>;

k::equations! {
    for IntListToImmOps;
    use zkir_krs::ir::ZIrIntListCtor::*;
    use ZIrOpListCtor::*;
    use ZIrOpCtor::*;
    ilio_nil: ZIntNil() => ZOpNil();
    ilio_cons: ZIntCons(h, t) => ZOpCons(ZOpImm(h), IntListToImmOps(t));
}

#[k::function(total, internal)]
pub fn ConstBytesToWVal(bs: Term<CIntList>, n: Term<Int>) -> Term<WVal> {
    WValCtor::WBytes(n, IntListToImmOps(EncodeBytesToLimbsRev(bs, zkir_krs::ir::ZIrIntListCtor::ZIntNil())))
}

// ============================================================================
// Arithmetic & comparison lowering
// ============================================================================

#[k::function(total, internal)]
pub fn LowerAdd(
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerAddUnderlying(wa, PeelNewType(ta), wb, PeelNewType(tb), st)
}

#[k::function(total, internal)]
pub fn LowerAddUnderlying(
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerAddUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use WValResCtor::*;
    lau_uu: (WAtom(a), TUint(m1), WAtom(b), TUint(m2), st) =>
        WrapOpAsWAtom(EmitAdd(a, b, st), TUint(m1 + m2));
    lau_ff: (WAtom(a), TField(), WAtom(b), TField(), st) =>
        WrapOpAsWAtom(EmitAdd(a, b, st), TField());
    lau_fu: (WAtom(a), TField(), WAtom(b), TUint(_), st) =>
        WrapOpAsWAtom(EmitAdd(a, b, st), TField());
    lau_uf: (WAtom(a), TUint(_), WAtom(b), TField(), st) =>
        WrapOpAsWAtom(EmitAdd(a, b, st), TField());
    #[k::equation(owise)]
    lau_err: (_, _, _, _, _) => WvErr("invalid operands for +");
}

#[k::function(total, internal)]
pub fn LowerMul(
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerMulUnderlying(wa, PeelNewType(ta), wb, PeelNewType(tb), st)
}

#[k::function(total, internal)]
pub fn LowerMulUnderlying(
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerMulUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use WValResCtor::*;
    lmu_uu: (WAtom(a), TUint(m1), WAtom(b), TUint(m2), st) =>
        WrapOpAsWAtom(EmitMul(a, b, st), TUint(m1 * m2));
    lmu_ff: (WAtom(a), TField(), WAtom(b), TField(), st) =>
        WrapOpAsWAtom(EmitMul(a, b, st), TField());
    lmu_fu: (WAtom(a), TField(), WAtom(b), TUint(_), st) =>
        WrapOpAsWAtom(EmitMul(a, b, st), TField());
    lmu_uf: (WAtom(a), TUint(_), WAtom(b), TField(), st) =>
        WrapOpAsWAtom(EmitMul(a, b, st), TField());
    #[k::equation(owise)]
    lmu_err: (_, _, _, _, _) => WvErr("invalid operands for *");
}

#[k::function(total, internal)]
pub fn LowerSub(
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerSubUnderlying(wa, PeelNewType(ta), wb, PeelNewType(tb), guard, st)
}

#[k::function(total, internal)]
pub fn LowerSubUnderlying(
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerSubUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use WValResCtor::*;
    lsu_uu: (WAtom(a), TUint(m1), WAtom(b), TUint(m2), g, st) =>
        LowerUintSub(a, m1, b, m2, g, st);
    lsu_ff: (WAtom(a), TField(), WAtom(b), TField(), _, st) =>
        LowerFieldSub(a, EmitNeg(b, st));
    lsu_fu: (WAtom(a), TField(), WAtom(b), TUint(_), _, st) =>
        LowerFieldSub(a, EmitNeg(b, st));
    lsu_uf: (WAtom(a), TUint(_), WAtom(b), TField(), _, st) =>
        LowerFieldSub(a, EmitNeg(b, st));
    #[k::equation(owise)]
    lsu_err: (_, _, _, _, _, _) => WvErr("invalid operands for -");
}

#[k::function(total, internal)]
pub fn LowerFieldSub(a: Term<ZIrOp>, neg_b: Term<OpRes>) -> Term<WValRes>;

k::equations! {
    for LowerFieldSub;
    use OpResCtor::*;
    use WValResCtor::*;
    lfs_err: (_, OpErr(m)) => WvErr(m);
    lfs_ok: (a, OpOk(nb, st)) => WrapOpAsWAtom(EmitAdd(a, nb, st), CTypeCtor::TField());
}

/// Guarded Uint subtraction: asserts `a >= b` when active, computes `a + (-b)`,
/// and clamps inactive result to `0` so untaken branches stay within `Uint` bounds.
#[k::function(total, internal)]
pub fn LowerUintSub(
    a: Term<ZIrOp>,
    m1: Term<Int>,
    b: Term<ZIrOp>,
    m2: Term<Int>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerUintSubStep1(
        a,
        b,
        m1,
        guard,
        EmitLessThan(a, b, MaxInt2(1, BitWidthOf(MaxInt2(m1, m2))), st),
    )
}

#[k::function(total, internal)]
pub fn LowerUintSubStep1(
    a: Term<ZIrOp>,
    b: Term<ZIrOp>,
    m1: Term<Int>,
    guard: Term<ZIrOp>,
    lt_res: Term<OpRes>,
) -> Term<WValRes>;

k::equations! {
    for LowerUintSubStep1;
    use OpResCtor::*;
    use WValResCtor::*;
    lus1_err: (_, _, _, _, OpErr(m)) => WvErr(m);
    lus1_ok: (a, b, m1, g, OpOk(underflow, st)) =>
        LowerUintSubStep2(a, b, m1, g, EmitNot(underflow, st));
}

#[k::function(total, internal)]
pub fn LowerUintSubStep2(
    a: Term<ZIrOp>,
    b: Term<ZIrOp>,
    m1: Term<Int>,
    guard: Term<ZIrOp>,
    ok_res: Term<OpRes>,
) -> Term<WValRes>;

k::equations! {
    for LowerUintSubStep2;
    use OpResCtor::*;
    use WValResCtor::*;
    lus2_err: (_, _, _, _, OpErr(m)) => WvErr(m);
    lus2_ok: (a, b, m1, g, OpOk(ok_bit, st)) =>
        LowerUintSubStep3(a, m1, g, EmitNeg(b, EmitGuardedAssert(g, ok_bit, st)));
}

#[k::function(total, internal)]
pub fn LowerUintSubStep3(
    a: Term<ZIrOp>,
    m1: Term<Int>,
    guard: Term<ZIrOp>,
    neg_res: Term<OpRes>,
) -> Term<WValRes>;

k::equations! {
    for LowerUintSubStep3;
    use OpResCtor::*;
    use WValResCtor::*;
    lus3_err: (_, _, _, OpErr(m)) => WvErr(m);
    lus3_ok: (a, m1, g, OpOk(nb, st)) => LowerUintSubClamp(m1, g, EmitAdd(a, nb, st));
}

#[k::function(total, internal)]
pub fn LowerUintSubClamp(m1: Term<Int>, guard: Term<ZIrOp>, diff_res: Term<OpRes>) -> Term<WValRes>;

k::equations! {
    for LowerUintSubClamp;
    use OpResCtor::*;
    use ZIrOpCtor::*;
    use WValResCtor::*;
    lusc_err: (_, _, OpErr(m)) => WvErr(m);
    lusc_ok: (m1, g, OpOk(diff, st)) =>
        WrapOpAsWAtom(EmitCondSelect(g, diff, ZOpImm(0), st), CTypeCtor::TUint(m1));
}

/// Relational comparison on `Uint`: `kind`: 0=`<`, 1=`<=`, 2=`>`, 3=`>=`.
#[k::function(total, internal)]
pub fn LowerCmp(
    kind: Term<Int>,
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerCmpUnderlying(kind, wa, PeelNewType(ta), wb, PeelNewType(tb), st)
}

#[k::function(total, internal)]
pub fn LowerCmpUnderlying(
    kind: Term<Int>,
    wa: Term<WVal>,
    ta: Term<CType>,
    wb: Term<WVal>,
    tb: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerCmpUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use WValResCtor::*;

    // a < b
    lcu_lt: (0, WAtom(a), TUint(m1), WAtom(b), TUint(m2), st) =>
        WrapOpAsWAtom(EmitLessThan(a, b, MaxInt2(1, BitWidthOf(MaxInt2(m1, m2))), st), TBool());
    // a <= b  <=>  !(b < a)
    lcu_le: (1, WAtom(a), TUint(m1), WAtom(b), TUint(m2), st) =>
        LowerNegateBoolOp(EmitLessThan(b, a, MaxInt2(1, BitWidthOf(MaxInt2(m1, m2))), st));
    // a > b   <=>  b < a
    lcu_gt: (2, WAtom(a), TUint(m1), WAtom(b), TUint(m2), st) =>
        WrapOpAsWAtom(EmitLessThan(b, a, MaxInt2(1, BitWidthOf(MaxInt2(m1, m2))), st), TBool());
    // a >= b  <=>  !(a < b)
    lcu_ge: (3, WAtom(a), TUint(m1), WAtom(b), TUint(m2), st) =>
        LowerNegateBoolOp(EmitLessThan(a, b, MaxInt2(1, BitWidthOf(MaxInt2(m1, m2))), st));
    #[k::equation(owise)]
    lcu_err: (_, _, _, _, _, _) => WvErr("invalid operands for comparison");
}

#[k::function(total, internal)]
pub fn LowerNegateBoolOp(res: Term<OpRes>) -> Term<WValRes>;

k::equations! {
    for LowerNegateBoolOp;
    use OpResCtor::*;
    use WValResCtor::*;
    lnbo_err: OpErr(m) => WvErr(m);
    lnbo_ok: OpOk(op, st) => WrapOpAsWAtom(EmitNot(op, st), CTypeCtor::TBool());
}

// ============================================================================
// Dynamic byte packing (`Bytes[...]` / `Vector<n, Uint<8>> as Bytes<n>`) & unpacking
// ============================================================================

/// Pack a list of `WAtom(byte_op)` values into canonical `WBytes(n, limbs_rev)`.
#[k::function(total, internal)]
pub fn PackWValBytes(elems: Term<WValList>, n: Term<Int>, st: Term<LState>) -> Term<WValRes> {
    WrapOpListAsWBytes(
        PackByteOpsChunksRev(WValListToAtomOps(elems), ZIrOpListCtor::ZOpNil(), st),
        n,
        CTypeCtor::TBytes(n),
    )
}

#[k::function(total, internal)]
pub fn WValListToAtomOps(ws: Term<WValList>) -> Term<ZIrOpList>;

k::equations! {
    for WValListToAtomOps;
    use WValListCtor::*;
    use WValCtor::*;
    use ZIrOpListCtor::*;
    wlto_nil: WNil() => ZOpNil();
    wlto_cons: WCons(WAtom(op), t) => ZOpCons(op, WValListToAtomOps(t));
    #[k::equation(owise)]
    wlto_other: WCons(_, t) => ZOpCons(ZIrOpCtor::ZOpImm(0), WValListToAtomOps(t));
}

#[k::function(total, internal)]
pub fn TakeZOps(xs: Term<ZIrOpList>, n: Term<Int>) -> Term<ZIrOpList>;

k::equations! {
    for TakeZOps;
    use ZIrOpListCtor::*;
    #[k::requires(n <= 0)]
    tzo_zero: (_, n) => ZOpNil();
    tzo_nil: (ZOpNil(), _) => ZOpNil();
    #[k::requires(n > 0)]
    tzo_cons: (ZOpCons(h, t), n) => ZOpCons(h, TakeZOps(t, n - 1));
}

#[k::function(total, internal)]
pub fn DropZOps(xs: Term<ZIrOpList>, n: Term<Int>) -> Term<ZIrOpList>;

k::equations! {
    for DropZOps;
    use ZIrOpListCtor::*;
    #[k::requires(n <= 0)]
    dzo_zero: (xs, n) => xs;
    dzo_nil: (ZOpNil(), _) => ZOpNil();
    #[k::requires(n > 0)]
    dzo_cons: (ZOpCons(_, t), n) => DropZOps(t, n - 1);
}

#[k::function(total, internal)]
pub fn PackByteOpsChunksRev(
    ops: Term<ZIrOpList>,
    acc: Term<ZIrOpList>,
    st: Term<LState>,
) -> Term<OpListRes>;

k::equations! {
    for PackByteOpsChunksRev;
    use ZIrOpListCtor::*;
    use OpListResCtor::*;
    pbocr_nil: (ZOpNil(), acc, st) => OplOk(acc, st);
    pbocr_cons: (ZOpCons(h, t), acc, st) =>
        PackByteOpsChunkStep(
            PackOneChunkLE(TakeZOps(ZOpCons(h, t), 31), st),
            DropZOps(ZOpCons(h, t), 31),
            acc,
        );
}

#[k::function(total, internal)]
pub fn PackByteOpsChunkStep(
    limb_res: Term<OpRes>,
    rest: Term<ZIrOpList>,
    acc: Term<ZIrOpList>,
) -> Term<OpListRes>;

k::equations! {
    for PackByteOpsChunkStep;
    use OpResCtor::*;
    use OpListResCtor::*;
    use ZIrOpListCtor::*;
    pbocs_err: (OpErr(m), _, _) => OplErr(m);
    pbocs_ok: (OpOk(limb, st), rest, acc) => PackByteOpsChunksRev(rest, ZOpCons(limb, acc), st);
}

/// Horner-pack `<= 31` byte ops little-endian: `b0 + 256 * (b1 + 256 * (...))`.
#[k::function(total, internal)]
pub fn PackOneChunkLE(bs: Term<ZIrOpList>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for PackOneChunkLE;
    use ZIrOpListCtor::*;
    use ZIrOpCtor::*;
    use OpResCtor::*;
    pocl_nil: (ZOpNil(), st) => OpOk(ZOpImm(0), st);
    pocl_one: (ZOpCons(b, ZOpNil()), st) => OpOk(b, st);
    pocl_many: (ZOpCons(b, ZOpCons(b2, t)), st) =>
        PackOneChunkStep(b, PackOneChunkLE(ZOpCons(b2, t), st));
}

#[k::function(total, internal)]
pub fn PackOneChunkStep(b: Term<ZIrOp>, hi_res: Term<OpRes>) -> Term<OpRes>;

k::equations! {
    for PackOneChunkStep;
    use OpResCtor::*;
    use ZIrOpCtor::*;
    pocs_err: (_, OpErr(m)) => OpErr(m);
    pocs_ok: (b, OpOk(hi, st)) => PackOneChunkAdd(b, EmitMul(hi, ZOpImm(256), st));
}

#[k::function(total, internal)]
pub fn PackOneChunkAdd(b: Term<ZIrOp>, shifted_res: Term<OpRes>) -> Term<OpRes>;

k::equations! {
    for PackOneChunkAdd;
    use OpResCtor::*;
    poca_err: (_, OpErr(m)) => OpErr(m);
    poca_ok: (b, OpOk(shifted, st)) => EmitAdd(b, shifted, st);
}

/// Unpack `WBytes(n, limbs_rev)` into `n` individual byte `WAtom`s (`0..255`).
#[k::function(total, internal)]
pub fn UnpackWBytesToElems(
    limbs_rev: Term<ZIrOpList>,
    n: Term<Int>,
    st: Term<LState>,
) -> Term<WValListOnlyRes> {
    UnpackLimbsNormalOrder(
        ReverseZIrOps(limbs_rev, ZIrOpListCtor::ZOpNil()),
        ReverseCInts(BytesChunkSizesRev(n), CIntListCtor::IntNil()),
        st,
    )
}

#[k::function(total, internal)]
pub fn ReverseCInts(xs: Term<CIntList>, acc: Term<CIntList>) -> Term<CIntList>;

k::equations! {
    for ReverseCInts;
    use CIntListCtor::*;
    rci_nil: (IntNil(), acc) => acc;
    rci_cons: (IntCons(h, t), acc) => ReverseCInts(t, IntCons(h, acc));
}

#[k::function(total, internal)]
pub fn UnpackLimbsNormalOrder(
    limbs: Term<ZIrOpList>,
    chunk_lens: Term<CIntList>,
    st: Term<LState>,
) -> Term<WValListOnlyRes>;

k::equations! {
    for UnpackLimbsNormalOrder;
    use ZIrOpListCtor::*;
    use CIntListCtor::*;
    use WValListCtor::*;
    use WValListOnlyResCtor::*;
    ulno_nil: (ZOpNil(), IntNil(), st) => WvloOk(WNil(), st);
    ulno_cons: (ZOpCons(limb, lt), IntCons(k, kt), st) =>
        UnpackLimbsJoin(UnpackOneLimbBytes(limb, k, st), lt, kt);
    #[k::equation(owise)]
    ulno_err: (_, _, _) => WvloErr("bytes unpack limb count mismatch");
}

#[k::function(total, internal)]
pub fn UnpackLimbsJoin(
    head: Term<WValListOnlyRes>,
    lt: Term<ZIrOpList>,
    kt: Term<CIntList>,
) -> Term<WValListOnlyRes>;

k::equations! {
    for UnpackLimbsJoin;
    use WValListOnlyResCtor::*;
    ulj_err: (WvloErr(m), _, _) => WvloErr(m);
    ulj_ok: (WvloOk(hs, st), lt, kt) => AppendWValListOnly(hs, UnpackLimbsNormalOrder(lt, kt, st));
}

#[k::function(total, internal)]
pub fn AppendWValListOnly(
    hs: Term<WValList>,
    tail: Term<WValListOnlyRes>,
) -> Term<WValListOnlyRes>;

k::equations! {
    for AppendWValListOnly;
    use WValListOnlyResCtor::*;
    awlo_err: (_, WvloErr(m)) => WvloErr(m);
    awlo_ok: (hs, WvloOk(ts, st)) => WvloOk(crate::wire::WValListAppend(hs, ts), st);
}

#[k::function(total, internal)]
pub fn UnpackOneLimbBytes(limb: Term<ZIrOp>, k: Term<Int>, st: Term<LState>) -> Term<WValListOnlyRes> {
    if k <= 0 {
        WValListOnlyResCtor::WvloOk(WValListCtor::WNil(), st)
    } else if k == 1 {
        WValListOnlyResCtor::WvloOk(WValListCtor::WCons(WValCtor::WAtom(limb), WValListCtor::WNil()), st)
    } else {
        UnpackOneLimbStep(EmitDivModPow2(limb, 8, st), k - 1)
    }
}

#[k::function(total, internal)]
pub fn UnpackOneLimbStep(dm_res: Term<OpPairRes>, rem_k: Term<Int>) -> Term<WValListOnlyRes>;

k::equations! {
    for UnpackOneLimbStep;
    use OpPairResCtor::*;
    use WValListOnlyResCtor::*;
    uols_err: (OppErr(m), _) => WvloErr(m);
    uols_ok: (OppOk(q, byte_op, st), rem_k) =>
        ConsWValListOnly(WValCtor::WAtom(byte_op), UnpackOneLimbBytes(q, rem_k, st));
}

#[k::function(total, internal)]
pub fn ConsWValListOnly(w: Term<WVal>, tail: Term<WValListOnlyRes>) -> Term<WValListOnlyRes>;

k::equations! {
    for ConsWValListOnly;
    use WValListOnlyResCtor::*;
    use WValListCtor::*;
    cwlo_err: (_, WvloErr(m)) => WvloErr(m);
    cwlo_ok: (w, WvloOk(t, st)) => WvloOk(WCons(w, t), st);
}

// ============================================================================
// Cast lowering (`e as T`) matching `EvalCast` 100%
// ============================================================================

#[k::function(total, internal)]
pub fn LowerCast(
    w: Term<WVal>,
    src_ty: Term<CType>,
    dst_ty: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerCastUnderlying(w, PeelNewType(src_ty), dst_ty, PeelNewType(dst_ty), guard, st)
}

#[k::function(total, internal)]
pub fn LowerCastUnderlying(
    w: Term<WVal>,
    src: Term<CType>,
    orig_dst: Term<CType>,
    dst: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerCastUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use ZIrOpCtor::*;
    use ZIrOpListCtor::*;
    use WValResCtor::*;

    // Field -> *
    lc_ff: (WAtom(op), TField(), orig, TField(), _, st) => WvOk(WAtom(op), orig, st);
    lc_fu: (WAtom(op), TField(), orig, TUint(m), g, st) =>
        LowerCastRange(op, m, orig, g, st);
    lc_fb: (WAtom(op), TField(), orig, TBool(), _, st) =>
        LowerCastNonZero(op, orig, st);
    lc_fe: (WAtom(op), TField(), orig, TEnum(_, vs), g, st) =>
        LowerCastRange(op, NameListLen(vs) - 1, orig, g, st);
    lc_fbytes: (WAtom(op), TField(), orig, TBytes(n), g, st) =>
        LowerCastScalarToBytes(op, n, orig, g, st);

    // Uint -> *
    lc_uf: (WAtom(op), TUint(_), orig, TField(), _, st) => WvOk(WAtom(op), orig, st);
    lc_uu: (WAtom(op), TUint(m1), orig, TUint(m2), g, st) =>
        LowerCastUintToUint(op, m1, m2, orig, g, st);
    lc_ub: (WAtom(op), TUint(_), orig, TBool(), _, st) =>
        LowerCastNonZero(op, orig, st);
    lc_ue: (WAtom(op), TUint(m1), orig, TEnum(_, vs), g, st) =>
        LowerCastUintToUint(op, m1, NameListLen(vs) - 1, orig, g, st);
    lc_ubytes: (WAtom(op), TUint(_), orig, TBytes(n), g, st) =>
        LowerCastScalarToBytes(op, n, orig, g, st);

    // Bool -> *
    lc_bf: (WAtom(op), TBool(), orig, TField(), _, st) => WvOk(WAtom(op), orig, st);
    lc_bu: (WAtom(op), TBool(), orig, TUint(m), g, st) =>
        LowerCastUintToUint(op, 1, m, orig, g, st);
    lc_bb: (WAtom(op), TBool(), orig, TBool(), _, st) => WvOk(WAtom(op), orig, st);

    // Enum -> *
    lc_ef: (WAtom(op), TEnum(_, _), orig, TField(), _, st) => WvOk(WAtom(op), orig, st);
    lc_eu: (WAtom(op), TEnum(_, vs), orig, TUint(m), g, st) =>
        LowerCastUintToUint(op, NameListLen(vs) - 1, m, orig, g, st);
    lc_ee: (WAtom(op), TEnum(_, _), orig, TEnum(_, _), _, st) => WvOk(WAtom(op), orig, st);

    // Bytes -> *
    lc_bytes_bytes: (WBytes(n, ls), TBytes(_), orig, TBytes(_), _, st) =>
        WvOk(WBytes(n, ls), orig, st);
    lc_bytes_f_0: (WBytes(_, ZOpNil()), TBytes(_), orig, TField(), _, st) =>
        WvOk(WAtom(ZOpImm(0)), orig, st);
    lc_bytes_f_1: (WBytes(_, ZOpCons(w0, ZOpNil())), TBytes(_), orig, TField(), _, st) =>
        WvOk(WAtom(w0), orig, st);
    lc_bytes_u_0: (WBytes(_, ZOpNil()), TBytes(_), orig, TUint(_), _, st) =>
        WvOk(WAtom(ZOpImm(0)), orig, st);
    lc_bytes_u_1: (WBytes(n, ZOpCons(w0, ZOpNil())), TBytes(_), orig, TUint(m), g, st) =>
        LowerCastUintToUint(w0, Pow2(n * 8) - 1, m, orig, g, st);
    lc_bytes_vec: (WBytes(n, ls), TBytes(_), orig, TVector(_, _), _, st) =>
        WrapUnpackedBytes(UnpackWBytesToElems(ls, n, st), orig);
    lc_bytes_tup: (WBytes(n, ls), TBytes(_), orig, TTuple(_), _, st) =>
        WrapUnpackedBytes(UnpackWBytesToElems(ls, n, st), orig);

    // Tuple / Vector -> *
    lc_tup_bytes: (WTuple(es), _, orig, TBytes(n), _, st) =>
        ReTagWValRes(PackWValBytes(es, n, st), orig);
    lc_tup_vec: (WTuple(es), TTuple(sts), orig, TVector(_, de), g, st) =>
        WrapWValListAsWTuple(LowerCastListUniform(es, sts, de, g, st), orig);
    lc_vec_vec: (WTuple(es), TVector(_, se), orig, TVector(_, de), g, st) =>
        WrapWValListAsWTuple(LowerCastListSameSrc(es, se, de, g, st), orig);
    lc_tup_tup: (WTuple(es), TTuple(sts), orig, TTuple(dts), g, st) =>
        WrapWValListAsWTuple(LowerCastListPair(es, sts, dts, g, st), orig);
    lc_vec_tup: (WTuple(es), TVector(_, se), orig, TTuple(dts), g, st) =>
        WrapWValListAsWTuple(LowerCastListFromUniform(es, se, dts, g, st), orig);

    // Struct -> Struct & Opaque -> Opaque
    lc_st_st: (WStruct(fs), TStruct(_, sfts), orig, TStruct(_, dfts), g, st) =>
        WrapWFieldListAsWStruct(LowerCastStructFields(fs, sfts, dfts, g, st), orig);
    lc_op_op: (WAtom(op), TOpaque(_), orig, TOpaque(_), _, st) => WvOk(WAtom(op), orig, st);

    #[k::equation(owise)]
    lc_err: (_, _, _, _, _, _) => WvErr("unsupported cast in lowering");
}

#[k::function(total, internal)]
pub fn ReTagWValRes(res: Term<WValRes>, ty: Term<CType>) -> Term<WValRes>;

k::equations! {
    for ReTagWValRes;
    use WValResCtor::*;
    rtwr_err: (WvErr(m), _) => WvErr(m);
    rtwr_ok: (WvOk(w, _, st), ty) => WvOk(w, ty, st);
}

#[k::function(total, internal)]
pub fn WrapUnpackedBytes(res: Term<WValListOnlyRes>, orig: Term<CType>) -> Term<WValRes>;

k::equations! {
    for WrapUnpackedBytes;
    use WValListOnlyResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    wub_err: (WvloErr(m), _) => WvErr(m);
    wub_ok: (WvloOk(ws, st), orig) => WvOk(WTuple(ws), orig, st);
}

#[k::function(total, internal)]
pub fn LowerCastRange(
    op: Term<ZIrOp>,
    max_val: Term<Int>,
    orig: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerCastRangeClamp(
        EmitCondSelect(guard, op, ZIrOpCtor::ZOpImm(0), EmitGuardedRangeCheck(guard, op, max_val, st)),
        orig,
    )
}

#[k::function(total, internal)]
pub fn LowerCastRangeClamp(res: Term<OpRes>, orig: Term<CType>) -> Term<WValRes>;

k::equations! {
    for LowerCastRangeClamp;
    use OpResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    lcrc_err: (OpErr(m), _) => WvErr(m);
    lcrc_ok: (OpOk(op, st), orig) => WvOk(WAtom(op), orig, st);
}

#[k::function(total, internal)]
pub fn LowerCastUintToUint(
    op: Term<ZIrOp>,
    src_max: Term<Int>,
    dst_max: Term<Int>,
    orig: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    if src_max <= dst_max {
        WValResCtor::WvOk(WValCtor::WAtom(op), orig, st)
    } else {
        LowerCastRange(op, dst_max, orig, guard, st)
    }
}

#[k::function(total, internal)]
pub fn LowerCastNonZero(op: Term<ZIrOp>, orig: Term<CType>, st: Term<LState>) -> Term<WValRes> {
    LowerCastNonZeroStep(EmitTestEq(op, ZIrOpCtor::ZOpImm(0), st), orig)
}

#[k::function(total, internal)]
pub fn LowerCastNonZeroStep(res: Term<OpRes>, orig: Term<CType>) -> Term<WValRes>;

k::equations! {
    for LowerCastNonZeroStep;
    use OpResCtor::*;
    use WValResCtor::*;
    lcnzs_err: (OpErr(m), _) => WvErr(m);
    lcnzs_ok: (OpOk(is_zero, st), orig) => WrapOpAsWAtom(EmitNot(is_zero, st), orig);
}

#[k::function(total, internal)]
pub fn LowerCastScalarToBytes(
    op: Term<ZIrOp>,
    n: Term<Int>,
    orig: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    if n <= 0 {
        WValResCtor::WvOk(WValCtor::WBytes(0, ZIrOpListCtor::ZOpNil()), orig, st)
    } else if n <= 31 {
        LowerCastScalarToBytesSmall(
            EmitCondSelect(
                guard,
                op,
                ZIrOpCtor::ZOpImm(0),
                EmitGuardedRangeCheck(guard, op, Pow2(n * 8) - 1, st),
            ),
            n,
            orig,
        )
    } else {
        LowerCastScalarToBytesWide(EmitDivModPow2(op, 248, st), n, orig)
    }
}

#[k::function(total, internal)]
pub fn LowerCastScalarToBytesSmall(
    res: Term<OpRes>,
    n: Term<Int>,
    orig: Term<CType>,
) -> Term<WValRes>;

k::equations! {
    for LowerCastScalarToBytesSmall;
    use OpResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use ZIrOpListCtor::*;
    lcstbs_err: (OpErr(m), _, _) => WvErr(m);
    lcstbs_ok: (OpOk(v, st), n, orig) => WvOk(WBytes(n, ZOpCons(v, ZOpNil())), orig, st);
}

#[k::function(total, internal)]
pub fn LowerCastScalarToBytesWide(
    res: Term<OpPairRes>,
    n: Term<Int>,
    orig: Term<CType>,
) -> Term<WValRes>;

k::equations! {
    for LowerCastScalarToBytesWide;
    use OpPairResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use ZIrOpListCtor::*;
    lcstbw_err: (OppErr(m), _, _) => WvErr(m);
    lcstbw_ok: (OppOk(hi, lo, st), n, orig) =>
        WvOk(
            WBytes(
                n,
                zkir_krs::ir::ZIrOpAppend(
                    RepeatZeroOps(crate::wire::BytesWireCount(n) - 2),
                    ZOpCons(hi, ZOpCons(lo, ZOpNil())),
                ),
            ),
            orig,
            st,
        );
}

#[k::function(total, internal)]
pub fn LowerCastListUniform(
    ws: Term<WValList>,
    sts: Term<CTypeList>,
    de: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListUniform;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use WValListResCtor::*;
    lclu_nil: (WNil(), TyNil(), _, _, st) => WvlOk(WNil(), TyNil(), st);
    lclu_cons: (WCons(h, wt), TyCons(st1, stt), de, g, st) =>
        LowerCastListUniformStep(LowerCast(h, st1, de, g, st), wt, stt, de, g);
    #[k::equation(owise)]
    lclu_err: (_, _, _, _, _) => WvlErr("tuple cast length mismatch");
}

#[k::function(total, internal)]
pub fn LowerCastListUniformStep(
    head: Term<WValRes>,
    wt: Term<WValList>,
    stt: Term<CTypeList>,
    de: Term<CType>,
    guard: Term<ZIrOp>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListUniformStep;
    use WValResCtor::*;
    use WValListResCtor::*;
    lclus_err: (WvErr(m), _, _, _, _) => WvlErr(m);
    lclus_ok: (WvOk(w, ty, st), wt, stt, de, g) =>
        ConsWValListRes(w, ty, LowerCastListUniform(wt, stt, de, g, st));
}

#[k::function(total, internal)]
pub fn LowerCastListSameSrc(
    ws: Term<WValList>,
    se: Term<CType>,
    de: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListSameSrc;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use WValListResCtor::*;
    lclss_nil: (WNil(), _, _, _, st) => WvlOk(WNil(), TyNil(), st);
    lclss_cons: (WCons(h, wt), se, de, g, st) =>
        LowerCastListSameSrcStep(LowerCast(h, se, de, g, st), wt, se, de, g);
}

#[k::function(total, internal)]
pub fn LowerCastListSameSrcStep(
    head: Term<WValRes>,
    wt: Term<WValList>,
    se: Term<CType>,
    de: Term<CType>,
    guard: Term<ZIrOp>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListSameSrcStep;
    use WValResCtor::*;
    use WValListResCtor::*;
    lclsss_err: (WvErr(m), _, _, _, _) => WvlErr(m);
    lclsss_ok: (WvOk(w, ty, st), wt, se, de, g) =>
        ConsWValListRes(w, ty, LowerCastListSameSrc(wt, se, de, g, st));
}

#[k::function(total, internal)]
pub fn LowerCastListPair(
    ws: Term<WValList>,
    sts: Term<CTypeList>,
    dts: Term<CTypeList>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListPair;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use WValListResCtor::*;
    lclp_nil: (WNil(), TyNil(), TyNil(), _, st) => WvlOk(WNil(), TyNil(), st);
    lclp_cons: (WCons(h, wt), TyCons(st1, stt), TyCons(dt1, dtt), g, st) =>
        LowerCastListPairStep(LowerCast(h, st1, dt1, g, st), wt, stt, dtt, g);
    #[k::equation(owise)]
    lclp_err: (_, _, _, _, _) => WvlErr("tuple cast length mismatch");
}

#[k::function(total, internal)]
pub fn LowerCastListPairStep(
    head: Term<WValRes>,
    wt: Term<WValList>,
    stt: Term<CTypeList>,
    dtt: Term<CTypeList>,
    guard: Term<ZIrOp>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListPairStep;
    use WValResCtor::*;
    use WValListResCtor::*;
    lclps_err: (WvErr(m), _, _, _, _) => WvlErr(m);
    lclps_ok: (WvOk(w, ty, st), wt, stt, dtt, g) =>
        ConsWValListRes(w, ty, LowerCastListPair(wt, stt, dtt, g, st));
}

#[k::function(total, internal)]
pub fn LowerCastListFromUniform(
    ws: Term<WValList>,
    se: Term<CType>,
    dts: Term<CTypeList>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListFromUniform;
    use WValListCtor::*;
    use CTypeListCtor::*;
    use WValListResCtor::*;
    lclfu_nil: (WNil(), _, TyNil(), _, st) => WvlOk(WNil(), TyNil(), st);
    lclfu_cons: (WCons(h, wt), se, TyCons(dt1, dtt), g, st) =>
        LowerCastListFromUniformStep(LowerCast(h, se, dt1, g, st), wt, se, dtt, g);
    #[k::equation(owise)]
    lclfu_err: (_, _, _, _, _) => WvlErr("vector-to-tuple cast length mismatch");
}

#[k::function(total, internal)]
pub fn LowerCastListFromUniformStep(
    head: Term<WValRes>,
    wt: Term<WValList>,
    se: Term<CType>,
    dtt: Term<CTypeList>,
    guard: Term<ZIrOp>,
) -> Term<WValListRes>;

k::equations! {
    for LowerCastListFromUniformStep;
    use WValResCtor::*;
    use WValListResCtor::*;
    lclfus_err: (WvErr(m), _, _, _, _) => WvlErr(m);
    lclfus_ok: (WvOk(w, ty, st), wt, se, dtt, g) =>
        ConsWValListRes(w, ty, LowerCastListFromUniform(wt, se, dtt, g, st));
}

#[k::function(total, internal)]
pub fn LowerCastStructFields(
    fs: Term<WFieldList>,
    sfts: Term<CFieldTyList>,
    dfts: Term<CFieldTyList>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WFieldListRes>;

k::equations! {
    for LowerCastStructFields;
    use WFieldListCtor::*;
    use CFieldTyListCtor::*;
    use WFieldListResCtor::*;
    lcsf_nil: (WfNil(), FtNil(), FtNil(), _, st) => WflOk(WfNil(), 0, st);
    lcsf_cons: (WfCons(n, w, wt), FtCons(_, sty, stt), FtCons(_, dty, dtt), g, st) =>
        LowerCastStructFieldsStep(n, LowerCast(w, sty, dty, g, st), wt, stt, dtt, g);
    #[k::equation(owise)]
    lcsf_err: (_, _, _, _, _) => WflErr("struct cast field mismatch");
}

#[k::function(total, internal)]
pub fn LowerCastStructFieldsStep(
    name: Term<String>,
    head: Term<WValRes>,
    wt: Term<WFieldList>,
    stt: Term<CFieldTyList>,
    dtt: Term<CFieldTyList>,
    guard: Term<ZIrOp>,
) -> Term<WFieldListRes>;

k::equations! {
    for LowerCastStructFieldsStep;
    use WValResCtor::*;
    use WFieldListResCtor::*;
    lcsfs_err: (_, WvErr(m), _, _, _, _) => WflErr(m);
    lcsfs_ok: (n, WvOk(w, _, st), wt, stt, dtt, g) =>
        ConsWFieldListRes(n, w, LowerCastStructFields(wt, stt, dtt, g, st));
}

// ============================================================================
// Constant & dynamic indexing and slicing
// ============================================================================

#[k::function(total, internal)]
pub fn WValListGetConst(ws: Term<WValList>, idx: Term<Int>) -> Term<WVal>;

k::equations! {
    for WValListGetConst;
    use WValListCtor::*;
    wlgc_zero: (WCons(h, _), 0) => h;
    #[k::requires(n > 0)]
    wlgc_succ: (WCons(_, t), n) => WValListGetConst(t, n - 1);
    #[k::equation(owise)]
    wlgc_oob: (_, _) => WValCtor::WAtom(ZIrOpCtor::ZOpImm(0));
}

/// Index a tuple/vector `w` at either a constant immediate or dynamic bounded `Uint` wire `idx_op`.
#[k::function(total, internal)]
pub fn LowerIndexWVal(
    w: Term<WVal>,
    base_ty: Term<CType>,
    idx_op: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerIndexUnderlying(w, PeelNewType(base_ty), idx_op, st)
}

#[k::function(total, internal)]
pub fn LowerIndexUnderlying(
    w: Term<WVal>,
    base_ty: Term<CType>,
    idx_op: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerIndexUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use ZIrOpCtor::*;
    use WValResCtor::*;

    liu_vec_imm: (WTuple(es), TVector(n, ety), ZOpImm(i), st) =>
        LowerIndexVecImm(es, n, ety, i, st);

    liu_tup_imm: (WTuple(es), TTuple(ts), ZOpImm(i), st) =>
        LowerIndexTupleConst(es, ts, i, st);

    liu_vec_dyn: (WTuple(es), TVector(_, ety), ZOpVar(v), st) =>
        MuxWValList(es, ZOpVar(v), 0, DefaultWVal(ety), ety, st);

    liu_bytes_imm: (WBytes(n, ls), TBytes(_), ZOpImm(i), st) =>
        LowerIndexBytesImm(UnpackWBytesToElems(ls, n, st), n, i);

    liu_bytes_dyn: (WBytes(n, ls), TBytes(_), ZOpVar(v), st) =>
        LowerIndexBytesDyn(UnpackWBytesToElems(ls, n, st), ZOpVar(v));

    #[k::equation(owise)]
    liu_err: (_, _, _, _) => WvErr("invalid indexing target");
}

#[k::function(total, internal)]
pub fn LowerIndexBytesImm(res: Term<WValListOnlyRes>, n: Term<Int>, i: Term<Int>) -> Term<WValRes>;

k::equations! {
    for LowerIndexBytesImm;
    use WValListOnlyResCtor::*;
    use WValResCtor::*;
    libi_err: (WvloErr(m), _, _) => WvErr(m);
    libi_ok: (WvloOk(ws, st), n, i) => LowerIndexVecImm(ws, n, CTypeCtor::TUint(255), i, st);
}

#[k::function(total, internal)]
pub fn LowerIndexBytesDyn(res: Term<WValListOnlyRes>, idx: Term<ZIrOp>) -> Term<WValRes>;

k::equations! {
    for LowerIndexBytesDyn;
    use WValListOnlyResCtor::*;
    use WValResCtor::*;
    libd_err: (WvloErr(m), _) => WvErr(m);
    libd_ok: (WvloOk(ws, st), idx) =>
        MuxWValList(ws, idx, 0, DefaultWVal(CTypeCtor::TUint(255)), CTypeCtor::TUint(255), st);
}

#[k::function(total, internal)]
pub fn LowerIndexVecImm(
    es: Term<WValList>,
    n: Term<Int>,
    ety: Term<CType>,
    i: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    if i >= 0 && i < n {
        WValResCtor::WvOk(WValListGetConst(es, i), ety, st)
    } else {
        WValResCtor::WvErr("vector index out of bounds")
    }
}

#[k::function(total, internal)]
pub fn LowerIndexTupleConst(
    es: Term<WValList>,
    ts: Term<CTypeList>,
    i: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerIndexTupleConstCheck(es, compact_krs::semantics::values::TypeListGet(ts, i), i, st)
}

#[k::function(total, internal)]
pub fn LowerIndexTupleConstCheck(
    es: Term<WValList>,
    ty_res: Term<compact_krs::semantics::values::TypeOrErr>,
    i: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerIndexTupleConstCheck;
    use compact_krs::semantics::values::TypeOrErrCtor::*;
    use WValResCtor::*;
    litcc_err: (_, ErrTy(m), _, _) => WvErr(m);
    litcc_ok: (es, OkTy(ty), i, st) => WvOk(WValListGetConst(es, i), ty, st);
}

#[k::function(total, internal)]
pub fn MuxWValList(
    es: Term<WValList>,
    idx_op: Term<ZIrOp>,
    pos: Term<Int>,
    acc: Term<WVal>,
    ety: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for MuxWValList;
    use WValListCtor::*;
    use WValResCtor::*;
    mwvl_nil: (WNil(), _, _, acc, ety, st) => WvOk(acc, ety, st);
    mwvl_cons: (WCons(h, t), idx, pos, acc, ety, st) =>
        MuxWValListStep(EmitTestEq(idx, ZIrOpCtor::ZOpImm(pos), st), h, t, idx, pos, acc, ety);
}

#[k::function(total, internal)]
pub fn MuxWValListStep(
    eq_res: Term<OpRes>,
    h: Term<WVal>,
    t: Term<WValList>,
    idx: Term<ZIrOp>,
    pos: Term<Int>,
    acc: Term<WVal>,
    ety: Term<CType>,
) -> Term<WValRes>;

k::equations! {
    for MuxWValListStep;
    use OpResCtor::*;
    use WValResCtor::*;
    mwvls_err: (OpErr(m), _, _, _, _, _, _) => WvErr(m);
    mwvls_ok: (OpOk(is_pos, st), h, t, idx, pos, acc, ety) =>
        MuxWValListNext(CondSelectWVal(is_pos, h, acc, ety, st), t, idx, pos + 1);
}

#[k::function(total, internal)]
pub fn MuxWValListNext(
    sel_res: Term<WValRes>,
    t: Term<WValList>,
    idx: Term<ZIrOp>,
    next_pos: Term<Int>,
) -> Term<WValRes>;

k::equations! {
    for MuxWValListNext;
    use WValResCtor::*;
    mwvln_err: (WvErr(m), _, _, _) => WvErr(m);
    mwvln_ok: (WvOk(new_acc, ety, st), t, idx, next_pos) =>
        MuxWValList(t, idx, next_pos, new_acc, ety, st);
}

/// Slice `len` elements starting at `start_op` (constant immediate).
#[k::function(total, internal)]
pub fn LowerSliceWVal(
    w: Term<WVal>,
    base_ty: Term<CType>,
    start_op: Term<ZIrOp>,
    len: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    LowerSliceUnderlying(w, PeelNewType(base_ty), start_op, len, st)
}

#[k::function(total, internal)]
pub fn LowerSliceUnderlying(
    w: Term<WVal>,
    base_ty: Term<CType>,
    start_op: Term<ZIrOp>,
    len: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for LowerSliceUnderlying;
    use WValCtor::*;
    use CTypeCtor::*;
    use ZIrOpCtor::*;
    use WValResCtor::*;

    lslu_vec_imm: (WTuple(es), TVector(n, ety), ZOpImm(s), len, st) =>
        LowerSliceVecImm(es, n, ety, s, len, st);
    lslu_tup_imm: (WTuple(es), TTuple(ts), ZOpImm(s), len, st) =>
        LowerSliceTupImm(es, ts, s, len, st);
    lslu_vec_dyn: (WTuple(es), TVector(n, ety), ZOpVar(v), len, st) =>
        MuxSliceVec(es, ZOpVar(v), 0, n - len, len, DefaultWVal(TVector(len, ety)), TVector(len, ety), st);
    lslu_bytes_imm: (WBytes(n, ls), TBytes(_), ZOpImm(s), len, st) =>
        LowerSliceBytesImm(ls, n, s, len, st);
    #[k::equation(owise)]
    lslu_err: (_, _, _, _, _) => WvErr("invalid slice target");
}

#[k::function(total, internal)]
pub fn LowerSliceBytesImm(
    ls: Term<ZIrOpList>,
    n: Term<Int>,
    s: Term<Int>,
    len: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    if s < 0 || s + len > n {
        WValResCtor::WvErr("bytes slice out of bounds")
    } else {
        LowerSliceBytesUnpacked(UnpackWBytesToElems(ls, n, st), s, len)
    }
}

#[k::function(total, internal)]
pub fn LowerSliceBytesUnpacked(
    res: Term<WValListOnlyRes>,
    s: Term<Int>,
    len: Term<Int>,
) -> Term<WValRes>;

k::equations! {
    for LowerSliceBytesUnpacked;
    use WValListOnlyResCtor::*;
    use WValResCtor::*;
    lsbu_err: (WvloErr(m), _, _) => WvErr(m);
    lsbu_ok: (WvloOk(ws, st), s, len) => PackWValBytes(WValListSlice(ws, s, len), len, st);
}

#[k::function(total, internal)]
pub fn LowerSliceVecImm(
    es: Term<WValList>,
    n: Term<Int>,
    ety: Term<CType>,
    s: Term<Int>,
    len: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    if s < 0 || s + len > n {
        WValResCtor::WvErr("slice out of bounds")
    } else {
        WValResCtor::WvOk(WValCtor::WTuple(WValListSlice(es, s, len)), CTypeCtor::TVector(len, ety), st)
    }
}

#[k::function(total, internal)]
pub fn LowerSliceTupImm(
    es: Term<WValList>,
    ts: Term<CTypeList>,
    s: Term<Int>,
    len: Term<Int>,
    st: Term<LState>,
) -> Term<WValRes> {
    if s < 0 || s + len > TypeListLen(ts) {
        WValResCtor::WvErr("slice out of bounds")
    } else {
        WValResCtor::WvOk(
            WValCtor::WTuple(WValListSlice(es, s, len)),
            CTypeCtor::TTuple(TypeListSlice(ts, s, len)),
            st,
        )
    }
}

#[k::function(total, internal)]
pub fn MuxSliceVec(
    es: Term<WValList>,
    start_op: Term<ZIrOp>,
    pos: Term<Int>,
    max_s: Term<Int>,
    len: Term<Int>,
    acc: Term<WVal>,
    res_ty: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes> {
    if pos > max_s {
        WValResCtor::WvOk(acc, res_ty, st)
    } else {
        MuxSliceVecStep(
            EmitTestEq(start_op, ZIrOpCtor::ZOpImm(pos), st),
            es,
            start_op,
            pos,
            max_s,
            len,
            acc,
            res_ty,
        )
    }
}

#[k::function(total, internal)]
pub fn MuxSliceVecStep(
    eq_res: Term<OpRes>,
    es: Term<WValList>,
    start_op: Term<ZIrOp>,
    pos: Term<Int>,
    max_s: Term<Int>,
    len: Term<Int>,
    acc: Term<WVal>,
    res_ty: Term<CType>,
) -> Term<WValRes>;

k::equations! {
    for MuxSliceVecStep;
    use OpResCtor::*;
    use WValResCtor::*;
    msvs_err: (OpErr(m), _, _, _, _, _, _, _) => WvErr(m);
    msvs_ok: (OpOk(is_pos, st), es, start_op, pos, max_s, len, acc, res_ty) =>
        MuxSliceVecNext(
            CondSelectWVal(is_pos, WValCtor::WTuple(WValListSlice(es, pos, len)), acc, res_ty, st),
            es,
            start_op,
            pos + 1,
            max_s,
            len,
        );
}

#[k::function(total, internal)]
pub fn MuxSliceVecNext(
    sel_res: Term<WValRes>,
    es: Term<WValList>,
    start_op: Term<ZIrOp>,
    next_pos: Term<Int>,
    max_s: Term<Int>,
    len: Term<Int>,
) -> Term<WValRes>;

k::equations! {
    for MuxSliceVecNext;
    use WValResCtor::*;
    msvn_err: (WvErr(m), _, _, _, _, _) => WvErr(m);
    msvn_ok: (WvOk(new_acc, res_ty, st), es, start_op, next_pos, max_s, len) =>
        MuxSliceVec(es, start_op, next_pos, max_s, len, new_acc, res_ty, st);
}
