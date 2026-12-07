//! Elaboration and operational execution rules for `zkir-krs` (M1.1–M1.2).

use k::Term;
use k::builtin::{Bool, Int, Map, int, map, string};

use crate::lexical::{HexImmStr, VarStr};
use crate::semantics::bytes::{
    DecodeTypedFrs, DropIntList, EncodedLen, EvalBytes32FromLowHigh, EvalBytes32IntoLowHigh,
    EvalBytesFromNatives, EvalBytesIntoNatives, EvalConcat, EvalEncode, EvalFromBytes, EvalNth,
    EvalReverse, EvalSlice, EvalToBytes, IntListEq, IntListLen, TakeIntList,
};
use crate::semantics::curves::{
    CurveAddPoints, CurveNegPoint, EvalEcMul, EvalEcMulGenerator, EvalFromCoordinates,
    EvalJubjubScalarFromNative, FieldModulus, ModAdd, ModInv, ModMul, ModNeg,
};
use crate::semantics::field::{
    DecodeHexImm, DecodeNat, DecodeVar, FR_BITS, FR_STORED_BITS, FrAdd, FrInv, FrModulus, FrMul,
    FrNeg, Pow2,
};
use crate::semantics::hashes::{EvalKeccak256, EvalSha256, EvalSha512, FabDecodeAlignment};
use crate::semantics::poseidon::{EvalHashToCurve, PoseidonHash};
use crate::semantics::{
    AllInputTypesValid, AllOutputTypesValid, AppendIntList, AppendSkipList, AppendValList,
    DecodeHexImmList, DefaultValForType, EncodeValList, ExecControlCtor, ExecStatusCtor, HasBit,
    InputDeclCtor, InputDeclListCtor, InstrQueueCtor, IntList, IntListCtor, IntsOrErr,
    IntsOrErrCtor, IsTypeValid, LowerInputList, LowerInstrList, LowerOperandList, LowerType,
    LowerTypeList, LowerVarList, OpQueue, OpQueueCtor, OpQueueLen, OptCommCtor, RepeatZeros,
    RtType, RtTypeCtor, RtTypeListCtor, RtTypeOfVal, SkipItemCtor, SkipListCtor, StrList,
    StrListCtor, ValListCtor, ValOrErr, ValOrErrCtor, ZkirMachine, ZkirVal, ZkirValCtor,
};
use crate::syntax::byte_ops::ByteInstrSyntax;
use crate::syntax::core_ops::CoreInstrSyntax;
use crate::syntax::curve_ops::CurveInstrSyntax;
use crate::syntax::hash_ops::{AlignmentList, HashInstrSyntax};
use crate::syntax::{
    CircuitFieldSyntax, CircuitFieldsSeq, Operand, OptOperand, OptOperandSyntax,
    PreimageFieldSyntax, PreimageFieldsSeq, ZkirCircuitSyntax, ZkirPreimageSyntax, ZkirTestSyntax,
};

// ---------------------------------------------------------------------------
// Pure operand resolution & instruction helpers
// ---------------------------------------------------------------------------

#[k::function(total, assumed = "Operand is VarStr or HexImmStr", internal)]
pub fn ResolveOp(mem: Term<Map<string::String, ZkirVal>>, op: Term<Operand>) -> Term<ValOrErr>;

k::equations! {
    for ResolveOp;
    use ValOrErrCtor::*;

    #[k::requires(k::is!(VarStr, v))]
    resolve_var: (mem, v) => ResolveVarName(mem, DecodeVar(v));

    #[k::requires(k::is!(HexImmStr, h))]
    resolve_hex: (_, h) => ResolveHexInt(DecodeHexImm(h));
}

#[k::function(total, assumed = "map::get is guarded by map::in_keys", internal)]
pub fn ResolveVarName(
    mem: Term<Map<string::String, ZkirVal>>,
    name: Term<string::String>,
) -> Term<ValOrErr> {
    if map::in_keys(name, mem) {
        ValOrErrCtor::OkVal(map::get(mem, name))
    } else {
        ValOrErrCtor::ErrVal("variable not found")
    }
}

#[k::function(total, internal)]
pub fn ResolveHexInt(val: Term<Int>) -> Term<ValOrErr> {
    if val < 0 {
        ValOrErrCtor::ErrVal("out of range for field element")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(val))
    }
}

#[k::function(total, internal)]
pub fn EvalAdd(va: Term<ValOrErr>, vb: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalAdd;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_add_ok:       (OkVal(VNative(a)), OkVal(VNative(b))) => OkVal(VNative(FrAdd(a, b)));
    eval_add_field:    (OkVal(VField(t1, a)), OkVal(VField(t2, b))) => EvalAddField(t1, t2, a, b);
    eval_add_pt_aa:    (OkVal(VPointAffine(t1, x1, y1)), OkVal(VPointAffine(t2, x2, y2))) =>
        EvalAddPoint(t1, t2, VPointAffine(t1, x1, y1), VPointAffine(t2, x2, y2));
    eval_add_pt_ai:    (OkVal(VPointAffine(t1, x1, y1)), OkVal(VPointInf(t2))) =>
        EvalAddPoint(t1, t2, VPointAffine(t1, x1, y1), VPointInf(t2));
    eval_add_pt_ia:    (OkVal(VPointInf(t1)), OkVal(VPointAffine(t2, x2, y2))) =>
        EvalAddPoint(t1, t2, VPointInf(t1), VPointAffine(t2, x2, y2));
    eval_add_pt_ii:    (OkVal(VPointInf(t1)), OkVal(VPointInf(t2))) =>
        EvalAddPoint(t1, t2, VPointInf(t1), VPointInf(t2));
    eval_add_err_a:    (ErrVal(msg), _) => ErrVal(msg);
    eval_add_err_b:    (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    #[k::equation(owise)]
    eval_add_type: (_, _) => ErrVal("unsupported add types");
}

#[k::function(total, internal)]
pub fn EvalAddField(
    t1: Term<RtType>,
    t2: Term<RtType>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<ValOrErr> {
    if t1.eq::<K>(t2) {
        ValOrErrCtor::OkVal(ZkirValCtor::VField(t1, ModAdd(a, b, FieldModulus(t1))))
    } else {
        ValOrErrCtor::ErrVal("unsupported add types")
    }
}

#[k::function(total, internal)]
pub fn EvalAddPoint(
    t1: Term<RtType>,
    t2: Term<RtType>,
    p1: Term<ZkirVal>,
    p2: Term<ZkirVal>,
) -> Term<ValOrErr> {
    if t1.eq::<K>(t2) {
        ValOrErrCtor::OkVal(CurveAddPoints(t1, p1, p2))
    } else {
        ValOrErrCtor::ErrVal("unsupported add types")
    }
}

#[k::function(total, internal)]
pub fn EvalMul(va: Term<ValOrErr>, vb: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalMul;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_mul_ok:    (OkVal(VNative(a)), OkVal(VNative(b))) => OkVal(VNative(FrMul(a, b)));
    eval_mul_field: (OkVal(VField(t1, a)), OkVal(VField(t2, b))) => EvalMulField(t1, t2, a, b);
    eval_mul_err_a: (ErrVal(msg), _) => ErrVal(msg);
    eval_mul_err_b: (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    #[k::equation(owise)]
    eval_mul_type: (_, _) => ErrVal("unsupported mul types");
}

#[k::function(total, internal)]
pub fn EvalMulField(
    t1: Term<RtType>,
    t2: Term<RtType>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<ValOrErr> {
    if t1.eq::<K>(t2) {
        ValOrErrCtor::OkVal(ZkirValCtor::VField(t1, ModMul(a, b, FieldModulus(t1))))
    } else {
        ValOrErrCtor::ErrVal("unsupported mul types")
    }
}

#[k::function(total, internal)]
pub fn EvalNeg(va: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalNeg;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_neg_ok:     OkVal(VNative(a)) => OkVal(VNative(FrNeg(a)));
    eval_neg_bool:   OkVal(VBool(b)) => OkVal(VBool(!b));
    eval_neg_field:  OkVal(VField(ty, a)) => OkVal(VField(ty, ModNeg(a, FieldModulus(ty))));
    eval_neg_pt_aff: OkVal(VPointAffine(ty, x, y)) => OkVal(CurveNegPoint(VPointAffine(ty, x, y)));
    eval_neg_pt_inf: OkVal(VPointInf(ty)) => OkVal(VPointInf(ty));
    eval_neg_err:    ErrVal(msg) => ErrVal(msg);

    #[k::equation(owise)]
    eval_neg_type: _ => ErrVal("unsupported neg type");
}

#[k::function(total, internal)]
pub fn EvalInv(va: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalInv;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_inv_zero: OkVal(VNative(0)) => ErrVal("division by zero");

    #[k::requires(a != 0)]
    eval_inv_ok: OkVal(VNative(a)) => OkVal(VNative(FrInv(a)));

    eval_inv_field: OkVal(VField(ty, a)) => EvalInvField(ty, a);
    eval_inv_err: ErrVal(msg) => ErrVal(msg);

    #[k::equation(owise)]
    eval_inv_type: _ => ErrVal("unsupported inv type");
}

#[k::function(total, internal)]
pub fn EvalInvField(ty: Term<RtType>, a: Term<Int>) -> Term<ValOrErr> {
    if a == 0 {
        ValOrErrCtor::ErrVal("division by zero")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VField(ty, ModInv(a, FieldModulus(ty))))
    }
}

#[k::function(total, internal)]
pub fn EvalNot(va: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalNot;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_not_0:   OkVal(VNative(0)) => OkVal(VNative(1));
    eval_not_1:   OkVal(VNative(1)) => OkVal(VNative(0));
    eval_not_err: ErrVal(msg) => ErrVal(msg);

    #[k::equation(owise)]
    eval_not_bad: _ => ErrVal("expected boolean");
}

/// Evaluate n-ary `and` (`kind = 0`), `or` (`kind = 1`), or `xor` (`kind = 2`) over `Bool` operands.
#[k::function(total, internal)]
pub fn EvalBoolGate(
    kind: Term<Int>,
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
) -> Term<ValOrErr>;

k::equations! {
    for EvalBoolGate;
    use OpQueueCtor::*;
    use ValOrErrCtor::*;

    eval_bg_empty: (_, _, Nil()) => ErrVal("boolean gate requires at least one input");
    eval_bg_start: (kind, mem, Cons(h, t)) => EvalBoolGateStep(kind, mem, ResolveOp(mem, h), t);
}

#[k::function(total, internal)]
pub fn EvalBoolGateStep(
    kind: Term<Int>,
    mem: Term<Map<string::String, ZkirVal>>,
    cur: Term<ValOrErr>,
    rest: Term<OpQueue>,
) -> Term<ValOrErr>;

k::equations! {
    for EvalBoolGateStep;
    use OpQueueCtor::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_bgs_err:  (_, _, ErrVal(msg), _) => ErrVal(msg);
    eval_bgs_done: (_, _, OkVal(VBool(b)), Nil()) => OkVal(VBool(b));
    eval_bgs_next: (kind, mem, OkVal(VBool(acc)), Cons(h, t)) =>
        EvalBoolGateFold(kind, mem, acc, ResolveOp(mem, h), t);

    #[k::equation(owise)]
    eval_bgs_type: (_, _, _, _) => ErrVal("boolean gate expects Bool inputs");
}

#[k::function(total, internal)]
pub fn EvalBoolGateFold(
    kind: Term<Int>,
    mem: Term<Map<string::String, ZkirVal>>,
    acc: Term<Bool>,
    next: Term<ValOrErr>,
    rest: Term<OpQueue>,
) -> Term<ValOrErr>;

k::equations! {
    for EvalBoolGateFold;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_bgf_err: (_, _, _, ErrVal(msg), _) => ErrVal(msg);
    eval_bgf_and: (0, mem, acc, OkVal(VBool(b)), rest) =>
        EvalBoolGateStep(0, mem, OkVal(VBool(acc && b)), rest);
    eval_bgf_or:  (1, mem, acc, OkVal(VBool(b)), rest) =>
        EvalBoolGateStep(1, mem, OkVal(VBool(acc || b)), rest);
    eval_bgf_xor: (2, mem, acc, OkVal(VBool(b)), rest) =>
        EvalBoolGateStep(2, mem, OkVal(VBool(acc != b)), rest);

    #[k::equation(owise)]
    eval_bgf_type: (_, _, _, _, _) => ErrVal("boolean gate expects Bool inputs");
}

#[k::function(total, internal)]
pub fn BoolToInt(b: Term<Bool>) -> Term<Int> {
    if b { 1 } else { 0 }
}

#[k::function(total, internal)]
pub fn EvalTestEq(va: Term<ValOrErr>, vb: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalTestEq;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_teq_native: (OkVal(VNative(a)), OkVal(VNative(b))) =>
        OkVal(VNative(BoolToInt(a == b)));
    eval_teq_bool:   (OkVal(VBool(a)), OkVal(VBool(b))) =>
        OkVal(VNative(BoolToInt(a == b)));
    eval_teq_byte:   (OkVal(VByte(a)), OkVal(VByte(b))) =>
        OkVal(VNative(BoolToInt(a == b)));
    eval_teq_bytes:  (OkVal(VBytes(xs)), OkVal(VBytes(ys))) =>
        EvalTestEqBytes(xs, ys);
    eval_teq_field:  (OkVal(VField(t1, a)), OkVal(VField(t2, b))) =>
        EvalTestEqSameTy(t1, t2, a == b);
    eval_teq_pt_aa:  (OkVal(VPointAffine(t1, x1, y1)), OkVal(VPointAffine(t2, x2, y2))) =>
        EvalTestEqSameTy(t1, t2, x1 == x2 && y1 == y2);
    eval_teq_pt_ai:  (OkVal(VPointAffine(t1, _, _)), OkVal(VPointInf(t2))) =>
        EvalTestEqSameTy(t1, t2, false);
    eval_teq_pt_ia:  (OkVal(VPointInf(t1)), OkVal(VPointAffine(t2, _, _))) =>
        EvalTestEqSameTy(t1, t2, false);
    eval_teq_pt_ii:  (OkVal(VPointInf(t1)), OkVal(VPointInf(t2))) =>
        EvalTestEqSameTy(t1, t2, true);
    eval_teq_err_a:  (ErrVal(msg), _) => ErrVal(msg);
    eval_teq_err_b:  (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    #[k::equation(owise)]
    eval_teq_type: (_, _) => ErrVal("unsupported test_eq types");
}

#[k::function(total, internal)]
pub fn EvalTestEqSameTy(t1: Term<RtType>, t2: Term<RtType>, eq: Term<Bool>) -> Term<ValOrErr> {
    if t1.eq::<K>(t2) {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(BoolToInt(eq)))
    } else {
        ValOrErrCtor::ErrVal("unsupported test_eq types")
    }
}

#[k::function(total, internal)]
pub fn EvalTestEqBytes(xs: Term<IntList>, ys: Term<IntList>) -> Term<ValOrErr> {
    if IntListLen(xs) != IntListLen(ys) {
        ValOrErrCtor::ErrVal("unsupported test_eq types")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(BoolToInt(IntListEq(xs, ys))))
    }
}

/// Types supported by in-circuit `CondSelect` (every ZKIR v3 type except `Bytes<n>`).
#[k::function(total, internal)]
pub fn CondSelectSupported(ty: Term<RtType>) -> Term<Bool>;

k::equations! {
    for CondSelectSupported;
    use RtTypeCtor::*;

    cs_sup_bytes: TBytes(_) => false;

    #[k::equation(owise)]
    cs_sup_other: _ => true;
}

#[k::function(total, internal)]
pub fn EvalCondSelect(
    vbit: Term<ValOrErr>,
    va: Term<ValOrErr>,
    vb: Term<ValOrErr>,
) -> Term<ValOrErr>;

k::equations! {
    for EvalCondSelect;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_cs_err_bit: (ErrVal(msg), _, _) => ErrVal(msg);
    eval_cs_err_a:   (OkVal(_), ErrVal(msg), _) => ErrVal(msg);
    eval_cs_err_b:   (OkVal(_), OkVal(_), ErrVal(msg)) => ErrVal(msg);

    eval_cs_nat: (OkVal(VNative(b)), OkVal(a), OkVal(c)) => EvalCondSelectNat(b, a, c);

    #[k::equation(owise)]
    eval_cs_bad_bit: (_, _, _) => ErrVal("expected boolean");
}

#[k::function(total, internal)]
pub fn EvalCondSelectNat(bit: Term<Int>, a: Term<ZkirVal>, b: Term<ZkirVal>) -> Term<ValOrErr> {
    if bit != 0 && bit != 1 {
        ValOrErrCtor::ErrVal("expected boolean")
    } else if !CondSelectSupported(RtTypeOfVal(a)) || RtTypeOfVal(a).ne::<K>(RtTypeOfVal(b)) {
        ValOrErrCtor::ErrVal("unsupported cond_select types")
    } else if bit == 1 {
        ValOrErrCtor::OkVal(a)
    } else {
        ValOrErrCtor::OkVal(b)
    }
}

#[k::function(total, internal)]
pub fn EvalLessThan(
    va: Term<ValOrErr>,
    vb: Term<ValOrErr>,
    bits: Term<Int>,
) -> Term<ValOrErr>;

k::equations! {
    for EvalLessThan;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_lt_err_a: (ErrVal(msg), _, _) => ErrVal(msg);
    eval_lt_err_b: (OkVal(_), ErrVal(msg), _) => ErrVal(msg);
    eval_lt_nat:   (OkVal(VNative(a)), OkVal(VNative(b)), bits) => EvalLessThanNat(a, b, bits);

    #[k::equation(owise)]
    eval_lt_type: (_, _, _) => ErrVal("less_than expects Native operands");
}

#[k::function(total, internal)]
pub fn EvalLessThanNat(a: Term<Int>, b: Term<Int>, bits: Term<Int>) -> Term<ValOrErr> {
    if bits >= FR_BITS {
        ValOrErrCtor::ErrVal("excessive bit bound")
    } else if a >= Pow2(bits) || b >= Pow2(bits) {
        ValOrErrCtor::ErrVal("bit bound failed")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(BoolToInt(a < b)))
    }
}

#[k::function(total, internal)]
pub fn EvalReconstitute(
    vdiv: Term<ValOrErr>,
    vmod: Term<ValOrErr>,
    bits: Term<Int>,
) -> Term<ValOrErr>;

k::equations! {
    for EvalReconstitute;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_rec_err_d: (ErrVal(msg), _, _) => ErrVal(msg);
    eval_rec_err_m: (OkVal(_), ErrVal(msg), _) => ErrVal(msg);
    eval_rec_nat:   (OkVal(VNative(d)), OkVal(VNative(m)), bits) => EvalReconstituteNat(d, m, bits);

    #[k::equation(owise)]
    eval_rec_type: (_, _, _) => ErrVal("reconstitute_field expects Native operands");
}

#[k::function(total, internal)]
pub fn EvalReconstituteNat(d: Term<Int>, m: Term<Int>, bits: Term<Int>) -> Term<ValOrErr> {
    if bits > FR_STORED_BITS || bits <= 0 {
        ValOrErrCtor::ErrVal("excessive bit count")
    } else if m >= Pow2(bits) || d >= Pow2(FR_BITS - bits) {
        ValOrErrCtor::ErrVal("bit bound failed")
    } else if d * Pow2(bits) + m >= FrModulus() {
        ValOrErrCtor::ErrVal("reconstituted element overflows field")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(d * Pow2(bits) + m))
    }
}

#[k::function(total, internal)]
pub fn EvalLoadConstant(ty: Term<RtType>, encoded: Term<IntsOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalLoadConstant;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;

    eval_lc_err: (_, ErrInts(msg)) => ErrVal(msg);
    eval_lc_ok:  (ty, OkInts(xs)) => DecodeTypedFrs(ty, xs);
}

#[k::function(total, internal)]
pub fn EvalCheckBits(v: Term<ValOrErr>, bits: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for EvalCheckBits;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_cb_err: (ErrVal(msg), _) => ErrVal(msg);
    eval_cb_nat: (OkVal(VNative(v)), bits) => EvalCheckBitsNat(v, bits);

    #[k::equation(owise)]
    eval_cb_bad: (_, _) => ErrVal("constrain_bits expects Native operand");
}

#[k::function(total, internal)]
pub fn EvalCheckBitsNat(v: Term<Int>, bits: Term<Int>) -> Term<ValOrErr> {
    if bits >= FR_BITS {
        ValOrErrCtor::ErrVal("excessive bit bound")
    } else if v >= Pow2(bits) {
        ValOrErrCtor::ErrVal("bit bound failed")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(v))
    }
}

#[k::function(total, internal)]
pub fn EvalDivMod(v: Term<ValOrErr>, bits: Term<Int>) -> Term<IntsOrErr>;

k::equations! {
    for EvalDivMod;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use IntsOrErrCtor::*;

    eval_dm_err: (ErrVal(msg), _) => ErrInts(msg);
    eval_dm_nat: (OkVal(VNative(v)), bits) => EvalDivModNat(v, bits);

    #[k::equation(owise)]
    eval_dm_bad: (_, _) => ErrInts("div_mod_power_of_two expects Native operand");
}

#[k::function(total, assumed = "Pow2(bits) > 0 for bits >= 0", internal)]
pub fn EvalDivModNat(v: Term<Int>, bits: Term<Int>) -> Term<IntsOrErr> {
    if bits > FR_STORED_BITS {
        IntsOrErrCtor::ErrInts("excessive bit count")
    } else {
        IntsOrErrCtor::OkInts(IntListCtor::Cons(
            int::div_euclid(v, Pow2(bits)),
            IntListCtor::Cons(int::rem_euclid(v, Pow2(bits)), IntListCtor::Nil()),
        ))
    }
}

#[k::function(total, internal)]
pub fn CheckEqualVals(va: Term<ValOrErr>, vb: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for CheckEqualVals;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    check_eq_err_a: (ErrVal(msg), _) => ErrVal(msg);
    check_eq_err_b: (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    check_eq_nat:   (OkVal(VNative(a)), OkVal(VNative(b))) => CheckEqualNat(a, b);
    check_eq_bool:  (OkVal(VBool(a)), OkVal(VBool(b))) => CheckEqualBool(a, b);
    check_eq_byte:  (OkVal(VByte(a)), OkVal(VByte(b))) => CheckEqualByte(a, b);
    check_eq_bytes: (OkVal(VBytes(xs)), OkVal(VBytes(ys))) => CheckEqualBytes(xs, ys);
    check_eq_field: (OkVal(VField(t1, a)), OkVal(VField(t2, b))) =>
        CheckEqualSameTy(t1, t2, a == b, VField(t1, a));
    check_eq_pt_aa: (OkVal(VPointAffine(t1, x1, y1)), OkVal(VPointAffine(t2, x2, y2))) =>
        CheckEqualSameTy(t1, t2, x1 == x2 && y1 == y2, VPointAffine(t1, x1, y1));
    check_eq_pt_ai: (OkVal(VPointAffine(t1, _, _)), OkVal(VPointInf(t2))) =>
        CheckEqualSameTy(t1, t2, false, VPointInf(t2));
    check_eq_pt_ia: (OkVal(VPointInf(t1)), OkVal(VPointAffine(t2, _, _))) =>
        CheckEqualSameTy(t1, t2, false, VPointInf(t1));
    check_eq_pt_ii: (OkVal(VPointInf(t1)), OkVal(VPointInf(t2))) =>
        CheckEqualSameTy(t1, t2, true, VPointInf(t1));

    #[k::equation(owise)]
    check_eq_type: (_, _) => ErrVal("unsupported constrain_eq types");
}

#[k::function(total, internal)]
pub fn CheckEqualSameTy(
    t1: Term<RtType>,
    t2: Term<RtType>,
    eq: Term<Bool>,
    v: Term<ZkirVal>,
) -> Term<ValOrErr> {
    if t1.ne::<K>(t2) {
        ValOrErrCtor::ErrVal("unsupported constrain_eq types")
    } else if eq {
        ValOrErrCtor::OkVal(v)
    } else {
        ValOrErrCtor::ErrVal("equality constraint failed")
    }
}

#[k::function(total, internal)]
pub fn CheckEqualNat(a: Term<Int>, b: Term<Int>) -> Term<ValOrErr> {
    if a == b {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(a))
    } else {
        ValOrErrCtor::ErrVal("equality constraint failed")
    }
}

#[k::function(total, internal)]
pub fn CheckEqualBool(a: Term<Bool>, b: Term<Bool>) -> Term<ValOrErr> {
    if a == b {
        ValOrErrCtor::OkVal(ZkirValCtor::VBool(a))
    } else {
        ValOrErrCtor::ErrVal("equality constraint failed")
    }
}

#[k::function(total, internal)]
pub fn CheckEqualByte(a: Term<Int>, b: Term<Int>) -> Term<ValOrErr> {
    if a == b {
        ValOrErrCtor::OkVal(ZkirValCtor::VByte(a))
    } else {
        ValOrErrCtor::ErrVal("equality constraint failed")
    }
}

#[k::function(total, internal)]
pub fn CheckEqualBytes(xs: Term<IntList>, ys: Term<IntList>) -> Term<ValOrErr> {
    if IntListLen(xs) != IntListLen(ys) {
        ValOrErrCtor::ErrVal("unsupported constrain_eq types")
    } else if IntListEq(xs, ys) {
        ValOrErrCtor::OkVal(ZkirValCtor::VBytes(xs))
    } else {
        ValOrErrCtor::ErrVal("equality constraint failed")
    }
}

#[k::function(total, internal)]
pub fn CheckOptGuard(
    mem: Term<Map<string::String, ZkirVal>>,
    guard: Term<OptOperand>,
) -> Term<ValOrErr>;

k::equations! {
    for CheckOptGuard;
    use OptOperandSyntax::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    check_og_null: (_, Null()) => OkVal(VNative(1));

    #[k::requires(k::is!(Operand, op))]
    check_og_some: (mem, op) => CheckBoolNative(ResolveOp(mem, op));
}

#[k::function(total, internal)]
pub fn CheckBoolNative(v: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for CheckBoolNative;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    check_bn_0:   OkVal(VNative(0)) => OkVal(VNative(0));
    check_bn_1:   OkVal(VNative(1)) => OkVal(VNative(1));
    check_bn_err: ErrVal(msg) => ErrVal(msg);

    #[k::equation(owise)]
    check_bn_bad: _ => ErrVal("expected boolean");
}

// ---------------------------------------------------------------------------
// Hash instruction pure evaluators (M1.4)
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn ResolveNativeList(
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
) -> Term<IntsOrErr>;

k::equations! {
    for ResolveNativeList;
    use IntsOrErrCtor::*;

    res_nl_nil:  (_, OpQueueCtor::Nil()) => OkInts(IntListCtor::Nil());
    res_nl_cons: (mem, OpQueueCtor::Cons(h, t)) => CombineNativeVal(ResolveOp(mem, h), ResolveNativeList(mem, t));
}

#[k::function(total, internal)]
pub fn CombineNativeVal(v: Term<ValOrErr>, rest: Term<IntsOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for CombineNativeVal;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    comb_nv_err:  (ErrVal(msg), _) => ErrInts(msg);
    comb_nv_ok:   (OkVal(VNative(x)), OkInts(xs)) => OkInts(IntListCtor::Cons(x, xs));
    comb_nv_rerr: (OkVal(VNative(_)), ErrInts(msg)) => ErrInts(msg);

    #[k::equation(owise)]
    comb_nv_type: (_, _) => ErrInts("hash instruction expects Native inputs");
}

#[k::function(total, internal)]
pub fn EvalTransientHash(
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
) -> Term<ValOrErr> {
    FinishTransientHash(ResolveNativeList(mem, ops))
}

#[k::function(total, internal)]
pub fn FinishTransientHash(res: Term<IntsOrErr>) -> Term<ValOrErr>;

k::equations! {
    for FinishTransientHash;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    fin_th_ok:  OkInts(xs) => OkVal(VNative(PoseidonHash(xs)));
    fin_th_err: ErrInts(msg) => ErrVal(msg);
}

#[k::function(total, internal)]
pub fn EvalHashToCurveOp(
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
) -> Term<ValOrErr> {
    FinishHashToCurveOp(ResolveNativeList(mem, ops))
}

#[k::function(total, internal)]
pub fn FinishHashToCurveOp(res: Term<IntsOrErr>) -> Term<ValOrErr>;

k::equations! {
    for FinishHashToCurveOp;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;

    fin_h2c_ok:  OkInts(xs) => OkVal(EvalHashToCurve(xs));
    fin_h2c_err: ErrInts(msg) => ErrVal(msg);
}

/// Evaluate aligned byte hash: `kind = 0` (`persistent_hash` / SHA-256),
/// `kind = 1` (`keccak256`), `kind = 2` (`sha512`).
#[k::function(total, internal)]
pub fn EvalAlignedHash(
    kind: Term<Int>,
    mem: Term<Map<string::String, ZkirVal>>,
    align: Term<AlignmentList>,
    ops: Term<OpQueue>,
) -> Term<ValOrErr> {
    FinishAlignedHashInputs(kind, align, ResolveNativeList(mem, ops))
}

#[k::function(total, internal)]
pub fn FinishAlignedHashInputs(
    kind: Term<Int>,
    align: Term<AlignmentList>,
    res: Term<IntsOrErr>,
) -> Term<ValOrErr>;

k::equations! {
    for FinishAlignedHashInputs;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;

    fin_ahi_err: (_, _, ErrInts(msg)) => ErrVal(msg);
    fin_ahi_ok:  (kind, align, OkInts(frs)) => FinishAlignedHashBytes(kind, FabDecodeAlignment(align, frs));
}

#[k::function(total, internal)]
pub fn FinishAlignedHashBytes(kind: Term<Int>, res: Term<IntsOrErr>) -> Term<ValOrErr>;

k::equations! {
    for FinishAlignedHashBytes;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    fin_ahb_err:   (_, ErrInts(msg)) => ErrVal(msg);
    fin_ahb_sha256: (0, OkInts(bs)) => OkVal(VBytes(EvalSha256(bs)));
    fin_ahb_keccak: (1, OkInts(bs)) => OkVal(VBytes(EvalKeccak256(bs)));
    fin_ahb_sha512: (2, OkInts(bs)) => OkVal(VBytes(EvalSha512(bs)));

    #[k::equation(owise)]
    fin_ahb_other: (_, _) => ErrVal("unknown hash kind");
}

// ---------------------------------------------------------------------------
// Rewrite rules: elaboration & execution
// ---------------------------------------------------------------------------

k::rules! {
    for ZkirMachine;

    use ByteInstrSyntax::*;
    use CoreInstrSyntax::*;
    use CurveInstrSyntax::*;
    use HashInstrSyntax::*;
    use CircuitFieldSyntax::*;
    use EvalStepCtor::*;
    use ExecControlCtor::*;
    use ExecStatusCtor::*;
    use InputDeclCtor::*;
    use InputDeclListCtor::*;
    use InstrQueueCtor::*;
    use IntListCtor::*;
    use IntsOrErrCtor::*;
    use OptCommCtor::*;
    use PreimageFieldSyntax::*;
    use RtTypeListCtor::*;
    use SkipItemCtor::*;
    use SkipListCtor::*;
    use StrListCtor::*;
    use ValListCtor::*;
    use ValOrErrCtor::*;
    use ZkirCircuitSyntax::*;
    use ZkirPreimageSyntax::*;
    use ZkirTestSyntax::*;
    use ZkirValCtor::*;

    // -- Failure transition --
    fail_stop: {
        k: [Fail(msg), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    // -- Top-level document entry points --
    enter_bare_circuit: {
        k: [Circuit(fields), ..],
        status: Running(),
    } => {
        k: [LoadCircuitFields(fields, true), CheckCircuitFields(true), ..],
        status: Running(),
    };

    enter_test_envelope: {
        k: [Test(_, Circuit(fields), _, preimage), ..],
        status: Running(),
    } => {
        k: [
            LoadCircuitFields(fields, false),
            CheckCircuitFields(false),
            LoadPreimage(preimage),
            ..
        ],
        status: Running(),
    };

    // -- Circuit fields elaboration (order-independent) --
    circuit_fields_cons: {
        k: [LoadCircuitFields(CircuitFieldsSeq::Cons(h, t), syntax_only), ..],
        status: Running(),
    } => {
        k: [LoadCircuitFields(h, syntax_only), LoadCircuitFields(t, syntax_only), ..],
        status: Running(),
    };

    #[k::requires(!HasBit(seen, 1) && DecodeNat(major) == 3 && DecodeNat(minor) <= 2)]
    circuit_field_version_ok: {
        k: [LoadCircuitFields(Version(_, _, major, _, minor), _), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [..],
        seenfields: seen + 1,
        status: Running(),
    };

    #[k::rule(owise)]
    circuit_field_version_bad: {
        k: [LoadCircuitFields(Version(_, _, _, _, _), _), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [Fail("unhandled or duplicate ZKIR version"), ..],
        seenfields: seen,
        status: Running(),
    };

    #[k::requires(!HasBit(seen, 2))]
    circuit_field_inputs_ok: {
        k: [LoadCircuitFields(CircuitFieldSyntax::Inputs(_, ins), _), ..],
        seenfields: seen,
        indecls: _,
        status: Running(),
    } => {
        k: [..],
        seenfields: seen + 2,
        indecls: LowerInputList(ins),
        status: Running(),
    };

    #[k::rule(owise)]
    circuit_field_inputs_dup: {
        k: [LoadCircuitFields(CircuitFieldSyntax::Inputs(_, _), _), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [Fail("duplicate inputs field"), ..],
        seenfields: seen,
        status: Running(),
    };

    #[k::requires(!HasBit(seen, 4))]
    circuit_field_outputs_ok: {
        k: [LoadCircuitFields(Outputs(_, outs), _), ..],
        seenfields: seen,
        outtypes: _,
        status: Running(),
    } => {
        k: [..],
        seenfields: seen + 4,
        outtypes: LowerTypeList(outs),
        status: Running(),
    };

    #[k::rule(owise)]
    circuit_field_outputs_dup: {
        k: [LoadCircuitFields(Outputs(_, _), _), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [Fail("duplicate outputs field"), ..],
        seenfields: seen,
        status: Running(),
    };

    #[k::requires(!HasBit(seen, 8))]
    circuit_field_docomm_ok: {
        k: [LoadCircuitFields(DoCommComm(_, flag), _), ..],
        seenfields: seen,
        docomm: _,
        status: Running(),
    } => {
        k: [..],
        seenfields: seen + 8,
        docomm: flag,
        status: Running(),
    };

    #[k::rule(owise)]
    circuit_field_docomm_dup: {
        k: [LoadCircuitFields(DoCommComm(_, _), _), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [Fail("duplicate do_communications_commitment field"), ..],
        seenfields: seen,
        status: Running(),
    };

    #[k::requires(!HasBit(seen, 16))]
    circuit_field_instrs_ok: {
        k: [LoadCircuitFields(Instructions(_, ins), _), ..],
        seenfields: seen,
        instrs: _,
        status: Running(),
    } => {
        k: [..],
        seenfields: seen + 16,
        instrs: LowerInstrList(ins),
        status: Running(),
    };

    #[k::rule(owise)]
    circuit_field_instrs_dup: {
        k: [LoadCircuitFields(Instructions(_, _), _), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [Fail("duplicate instructions field"), ..],
        seenfields: seen,
        status: Running(),
    };

    // Required fields bitmask = 1 + 2 + 4 + 8 + 16 = 31.
    #[k::requires(seen == 31)]
    check_circuit_fields_dispatch: {
        k: [CheckCircuitFields(syntax_only), ..],
        seenfields: seen,
        indecls: decls,
        outtypes: outs,
        docomm: comm,
        status: Running(),
    } => {
        k: [
            CheckCircuitValid(
                syntax_only,
                comm,
                AllInputTypesValid(decls) && AllOutputTypesValid(outs),
            ),
            ..
        ],
        seenfields: seen,
        indecls: decls,
        outtypes: outs,
        docomm: comm,
        status: Running(),
    };

    #[k::requires(seen != 31)]
    check_circuit_missing_field: {
        k: [CheckCircuitFields(_), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [Fail("missing required circuit field"), ..],
        seenfields: seen,
        status: Running(),
    };

    // -- Preimage elaboration --
    preimage_empty: {
        k: [LoadPreimage(Empty()), ..],
        indecls: decls,
        binding: b,
        pis: _,
        status: Running(),
    } => {
        k: [BindInputs(decls), ..],
        indecls: decls,
        binding: b,
        pis: IntListCtor::Cons(b, IntListCtor::Nil()),
        status: Running(),
    };

    preimage_fields: {
        k: [LoadPreimage(Fields(fs)), ..],
        indecls: decls,
        status: Running(),
    } => {
        k: [LoadPreimageFields(fs), BindInputs(decls), ..],
        indecls: decls,
        status: Running(),
    };

    preimage_fields_cons: {
        k: [LoadPreimageFields(PreimageFieldsSeq::Cons(h, t)), ..],
        status: Running(),
    } => {
        k: [LoadPreimageFields(h), LoadPreimageFields(t), ..],
        status: Running(),
    };

    #[k::requires(DecodeHexImm(v) >= 0)]
    preimage_binding_ok: {
        k: [LoadPreimageFields(BindingInput(_, v)), ..],
        binding: _,
        status: Running(),
    } => {
        k: [..],
        binding: DecodeHexImm(v),
        status: Running(),
    };

    #[k::rule(owise)]
    preimage_binding_bad: {
        k: [LoadPreimageFields(BindingInput(_, _)), ..],
        status: Running(),
    } => {
        k: [Fail("out of range binding_input"), ..],
        status: Running(),
    };

    preimage_inputs_load: {
        k: [LoadPreimageFields(PreimageFieldSyntax::Inputs(_, vs)), ..],
        status: Running(),
    } => {
        k: [SetPreimageList(0, DecodeHexImmList(vs)), ..],
        status: Running(),
    };

    preimage_privtx_load: {
        k: [LoadPreimageFields(PrivateTranscript(_, vs)), ..],
        status: Running(),
    } => {
        k: [SetPreimageList(1, DecodeHexImmList(vs)), ..],
        status: Running(),
    };

    preimage_pubtxin_load: {
        k: [LoadPreimageFields(PublicTranscriptInputs(_, vs)), ..],
        status: Running(),
    } => {
        k: [SetPreimageList(2, DecodeHexImmList(vs)), ..],
        status: Running(),
    };

    preimage_pubtxout_load: {
        k: [LoadPreimageFields(PublicTranscriptOutputs(_, vs)), ..],
        status: Running(),
    } => {
        k: [SetPreimageList(3, DecodeHexImmList(vs)), ..],
        status: Running(),
    };

    preimage_comm_null: {
        k: [LoadPreimageFields(CommunicationsCommitmentNull(_)), ..],
        commcomm: _,
        status: Running(),
    } => {
        k: [..],
        commcomm: NoComm(),
        status: Running(),
    };

    preimage_comm_pair: {
        k: [LoadPreimageFields(CommunicationsCommitmentPair(_, c, r)), ..],
        status: Running(),
    } => {
        k: [SetCommComm(DecodeHexImm(c), DecodeHexImm(r)), ..],
        status: Running(),
    };

    // -- Input decoding & binding --
    bind_inputs_done_nocomm: {
        k: [BindInputs(InputDeclListCtor::Nil()), ..],
        docomm: false,
        rawinputs: IntListCtor::Nil(),
        binding: b,
        pis: _,
        instrs: qs,
        status: Running(),
    } => {
        k: [RunInstrs(qs), FinishExec(), ..],
        docomm: false,
        rawinputs: IntListCtor::Nil(),
        binding: b,
        pis: IntListCtor::Cons(b, IntListCtor::Nil()),
        instrs: qs,
        status: Running(),
    };

    bind_inputs_done_comm_ok: {
        k: [BindInputs(InputDeclListCtor::Nil()), ..],
        docomm: true,
        commcomm: SomeComm(c, r),
        rawinputs: IntListCtor::Nil(),
        binding: b,
        pis: _,
        instrs: qs,
        status: Running(),
    } => {
        k: [RunInstrs(qs), FinishExec(), ..],
        docomm: true,
        commcomm: SomeComm(c, r),
        rawinputs: IntListCtor::Nil(),
        binding: b,
        pis: IntListCtor::Cons(b, IntListCtor::Cons(c, IntListCtor::Nil())),
        instrs: qs,
        status: Running(),
    };

    bind_inputs_done_comm_missing: {
        k: [BindInputs(InputDeclListCtor::Nil()), ..],
        docomm: true,
        commcomm: NoComm(),
        rawinputs: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [Fail("expected communications commitment"), ..],
        docomm: true,
        commcomm: NoComm(),
        rawinputs: IntListCtor::Nil(),
        status: Running(),
    };

    bind_inputs_extra_raw: {
        k: [BindInputs(InputDeclListCtor::Nil()), ..],
        rawinputs: IntListCtor::Cons(_, _),
        status: Running(),
    } => {
        k: [Fail("too many raw inputs"), ..],
        rawinputs: IntListCtor::Nil(),
        status: Running(),
    };

    bind_inputs_step: {
        k: [BindInputs(InputDeclListCtor::Cons(Decl(name, ty), rest)), ..],
        rawinputs: raws,
        status: Running(),
    } => {
        k: [ApplyInputTake(name, TakeAndDecode(ty, raws), rest), ..],
        rawinputs: raws,
        status: Running(),
    };

    // -- Instruction dispatch loop --
    run_instrs_done: {
        k: [RunInstrs(InstrQueueCtor::Nil()), ..],
        status: Running(),
    } => {
        k: [..],
        status: Running(),
    };

    run_instrs_step: {
        k: [RunInstrs(InstrQueueCtor::Cons(ins, rest)), ..],
        status: Running(),
    } => {
        k: [ExecInstr(ins), RunInstrs(rest), ..],
        status: Running(),
    };

    // -- Pure value-producing instructions --
    exec_add: {
        k: [ExecInstr(Add(_, _, _, a, _, b, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalAdd(ResolveOp(m, a), ResolveOp(m, b))), ..],
        mem: m,
        status: Running(),
    };

    exec_mul: {
        k: [ExecInstr(Mul(_, _, _, a, _, b, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalMul(ResolveOp(m, a), ResolveOp(m, b))), ..],
        mem: m,
        status: Running(),
    };

    exec_neg: {
        k: [ExecInstr(Neg(_, _, _, a, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalNeg(ResolveOp(m, a))), ..],
        mem: m,
        status: Running(),
    };

    exec_inv: {
        k: [ExecInstr(Inv(_, _, _, a, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalInv(ResolveOp(m, a))), ..],
        mem: m,
        status: Running(),
    };

    exec_not: {
        k: [ExecInstr(Not(_, _, _, a, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalNot(ResolveOp(m, a))), ..],
        mem: m,
        status: Running(),
    };

    exec_and: {
        k: [ExecInstr(And(_, _, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalBoolGate(0, m, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_or: {
        k: [ExecInstr(Or(_, _, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalBoolGate(1, m, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_xor: {
        k: [ExecInstr(Xor(_, _, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalBoolGate(2, m, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_test_eq: {
        k: [ExecInstr(TestEq(_, _, _, a, _, b, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalTestEq(ResolveOp(m, a), ResolveOp(m, b))), ..],
        mem: m,
        status: Running(),
    };

    exec_cond_select: {
        k: [ExecInstr(CondSelect(_, _, _, bit, _, a, _, b, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalCondSelect(ResolveOp(m, bit), ResolveOp(m, a), ResolveOp(m, b)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_copy: {
        k: [ExecInstr(Copy(_, _, _, v, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), ResolveOp(m, v)), ..],
        mem: m,
        status: Running(),
    };

    exec_less_than: {
        k: [ExecInstr(LessThan(_, _, _, a, _, b, _, bits, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalLessThan(ResolveOp(m, a), ResolveOp(m, b), DecodeNat(bits)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_reconstitute: {
        k: [ExecInstr(ReconstituteField(_, _, _, d, _, md, _, bits, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalReconstitute(ResolveOp(m, d), ResolveOp(m, md), DecodeNat(bits)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_load_constant: {
        k: [ExecInstr(LoadConstant(_, _, _, ty, _, enc, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(DecodeVar(out), EvalLoadConstant(LowerType(ty), DecodeHexImmList(enc))),
            ..
        ],
        mem: m,
        status: Running(),
    };

    // -- Encode (multi-limb for Bytes<n>, single-limb for Native / Bool / Byte) --
    exec_encode: {
        k: [ExecInstr(Encode(_, _, _, inp, _, outs)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ApplyMapOrFail(BindNativesMap(m, EvalEncode(ResolveOp(m, inp)), LowerVarList(outs))), ..],
        mem: m,
        status: Running(),
    };

    // -- DivModPowerOfTwo --
    exec_div_mod_pow2: {
        k: [ExecInstr(DivModPowerOfTwo(_, _, _, v, _, bits, _, outs)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            ApplyMapOrFail(BindNativesMap(
                m,
                EvalDivMod(ResolveOp(m, v), DecodeNat(bits)),
                LowerVarList(outs),
            )),
            ..
        ],
        mem: m,
        status: Running(),
    };

    // -- Byte & Bytes<n> instructions (M1.2) --
    exec_to_bytes: {
        k: [ExecInstr(ToBytes(_, _, _, inp, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalToBytes(ResolveOp(m, inp), false)), ..],
        mem: m,
        status: Running(),
    };

    exec_into_bytes32: {
        k: [ExecInstr(IntoBytes32(_, _, _, inp, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalToBytes(ResolveOp(m, inp), true)), ..],
        mem: m,
        status: Running(),
    };

    exec_from_bytes: {
        k: [ExecInstr(FromBytes(_, _, _, bs, _, ty, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalFromBytes(ResolveOp(m, bs), LowerType(ty), false),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_from_bytes32: {
        k: [ExecInstr(FromBytes32(_, _, _, bs, _, ty, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalFromBytes(ResolveOp(m, bs), LowerType(ty), true),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_reverse: {
        k: [ExecInstr(Reverse(_, _, _, bs, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalReverse(ResolveOp(m, bs))), ..],
        mem: m,
        status: Running(),
    };

    exec_reverse_bytes: {
        k: [ExecInstr(ReverseBytes(_, _, _, bs, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalReverse(ResolveOp(m, bs))), ..],
        mem: m,
        status: Running(),
    };

    exec_slice: {
        k: [ExecInstr(Slice(_, _, _, bs, _, start, _, len, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalSlice(ResolveOp(m, bs), DecodeNat(start), DecodeNat(len)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_nth: {
        k: [ExecInstr(Nth(_, _, _, bs, _, idx, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalNth(ResolveOp(m, bs), DecodeNat(idx))), ..],
        mem: m,
        status: Running(),
    };

    exec_concat: {
        k: [ExecInstr(Concat(_, _, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalConcat(m, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_bytes_into_natives: {
        k: [ExecInstr(BytesIntoNatives(_, _, _, bs, _, outs)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            ApplyMapOrFail(BindNativesMap(
                m,
                EvalBytesIntoNatives(ResolveOp(m, bs)),
                LowerVarList(outs),
            )),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_bytes_from_natives: {
        k: [ExecInstr(BytesFromNatives(_, _, _, ins, _, len, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalBytesFromNatives(m, LowerOperandList(ins), DecodeNat(len)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_bytes32_into_low_high: {
        k: [ExecInstr(Bytes32IntoLowHigh(_, _, _, bs, _, lo, hi)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            ApplyMapOrFail(BindNativesMap(
                m,
                EvalBytes32IntoLowHigh(ResolveOp(m, bs)),
                StrListCtor::Cons(DecodeVar(lo), StrListCtor::Cons(DecodeVar(hi), StrListCtor::Nil())),
            )),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_bytes32_from_low_high: {
        k: [ExecInstr(Bytes32FromLowHigh(_, _, _, lo, hi, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalBytes32FromLowHigh(ResolveOp(m, lo), ResolveOp(m, hi)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    // -- Elliptic-curve instructions (M1.3) --
    exec_ec_mul: {
        k: [ExecInstr(EcMul(_, _, _, a, _, scalar, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalEcMul(ResolveOp(m, a), ResolveOp(m, scalar)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_ec_mul_generator: {
        k: [ExecInstr(EcMulGenerator(_, _, _, scalar, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalEcMulGenerator(ResolveOp(m, scalar))), ..],
        mem: m,
        status: Running(),
    };

    exec_into_coordinates: {
        k: [ExecInstr(IntoCoordinates(_, _, _, pt, _, x_out, y_out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            ApplyMapOrFail(BindIntoCoordsMap(
                m,
                ResolveOp(m, pt),
                DecodeVar(x_out),
                DecodeVar(y_out),
            )),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_from_coordinates: {
        k: [ExecInstr(FromCoordinates(_, _, _, x, y, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [
            StoreOrFail(
                DecodeVar(out),
                EvalFromCoordinates(ResolveOp(m, x), ResolveOp(m, y)),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    };

    exec_jubjub_scalar_from_native: {
        k: [ExecInstr(JubjubScalarFromNative(_, _, _, nat, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalJubjubScalarFromNative(ResolveOp(m, nat))), ..],
        mem: m,
        status: Running(),
    };

    // -- Assertions & constraints --
    exec_assert: {
        k: [ExecInstr(Assert(_, _, _, cond)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [CheckAssertStep(ResolveOp(m, cond)), ..],
        mem: m,
        status: Running(),
    };

    exec_constrain_eq: {
        k: [ExecInstr(ConstrainEq(_, _, _, a, _, b)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [CheckValOrFail(CheckEqualVals(ResolveOp(m, a), ResolveOp(m, b))), ..],
        mem: m,
        status: Running(),
    };

    exec_constrain_bool: {
        k: [ExecInstr(ConstrainToBoolean(_, _, _, v)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [CheckValOrFail(CheckBoolNative(ResolveOp(m, v))), ..],
        mem: m,
        status: Running(),
    };

    exec_constrain_bits: {
        k: [ExecInstr(ConstrainBits(_, _, _, v, _, bits)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [CheckValOrFail(EvalCheckBits(ResolveOp(m, v), DecodeNat(bits))), ..],
        mem: m,
        status: Running(),
    };

    // -- PublicInput / PrivateInput --
    exec_public_input_unguarded: {
        k: [ExecInstr(PublicInput(_, _, _, ty, _, out)), ..],
        status: Running(),
    } => {
        k: [ExecTranscriptRead(true, OkVal(VNative(1)), LowerType(ty), DecodeVar(out)), ..],
        status: Running(),
    };

    exec_public_input_guarded: {
        k: [ExecInstr(PublicInputGuarded(_, _, _, g, _, ty, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ExecTranscriptRead(true, CheckOptGuard(m, g), LowerType(ty), DecodeVar(out)), ..],
        mem: m,
        status: Running(),
    };

    exec_private_input_unguarded: {
        k: [ExecInstr(PrivateInput(_, _, _, ty, _, out)), ..],
        status: Running(),
    } => {
        k: [ExecTranscriptRead(false, OkVal(VNative(1)), LowerType(ty), DecodeVar(out)), ..],
        status: Running(),
    };

    exec_private_input_guarded: {
        k: [ExecInstr(PrivateInputGuarded(_, _, _, g, _, ty, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ExecTranscriptRead(false, CheckOptGuard(m, g), LowerType(ty), DecodeVar(out)), ..],
        mem: m,
        status: Running(),
    };

    // -- Impact --
    exec_impact: {
        k: [ExecInstr(Impact(_, _, _, g, _, ins)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ExecImpactStep(CheckBoolNative(ResolveOp(m, g)), LowerOperandList(ins)), ..],
        mem: m,
        status: Running(),
    };

    exec_impact_active_done: {
        k: [ExecImpactActive(OpQueueCtor::Nil()), ..],
        status: Running(),
    } => {
        k: [..],
        status: Running(),
    };

    exec_impact_active_step: {
        k: [ExecImpactActive(OpQueueCtor::Cons(op, rest)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ExecImpactEmit(ResolveOp(m, op)), ExecImpactActive(rest), ..],
        mem: m,
        status: Running(),
    };

    // -- Hash instructions (M1.4) --
    exec_transient_hash: {
        k: [ExecInstr(TransientHash(_, _, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalTransientHash(m, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_hash_to_curve: {
        k: [ExecInstr(HashToCurve(_, _, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalHashToCurveOp(m, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_persistent_hash: {
        k: [ExecInstr(PersistentHash(_, _, _, align, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalAlignedHash(0, m, align, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_keccak256: {
        k: [ExecInstr(Keccak256(_, _, _, align, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalAlignedHash(1, m, align, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    exec_sha512: {
        k: [ExecInstr(Sha512(_, _, _, align, _, ins, _, out)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(DecodeVar(out), EvalAlignedHash(2, m, align, LowerOperandList(ins))), ..],
        mem: m,
        status: Running(),
    };

    // -- Output terminator --
    exec_output: {
        k: [ExecInstr(Output(_, _, _, vals)), ..],
        outtypes: tys,
        status: Running(),
    } => {
        k: [ExecOutputVals(LowerOperandList(vals), tys), ..],
        outtypes: tys,
        status: Running(),
    };

    exec_output_vals_done: {
        k: [ExecOutputVals(OpQueueCtor::Nil(), RtTypeListCtor::Nil()), ..],
        status: Running(),
    } => {
        k: [..],
        status: Running(),
    };

    exec_output_vals_arity_extra: {
        k: [ExecOutputVals(OpQueueCtor::Cons(_, _), RtTypeListCtor::Nil()), ..],
        status: Running(),
    } => {
        k: [Fail("output arity mismatch"), ..],
        status: Running(),
    };

    exec_output_vals_arity_short: {
        k: [ExecOutputVals(OpQueueCtor::Nil(), RtTypeListCtor::Cons(_, _)), ..],
        status: Running(),
    } => {
        k: [Fail("output arity mismatch"), ..],
        status: Running(),
    };

    exec_output_vals_step: {
        k: [ExecOutputVals(OpQueueCtor::Cons(op, ops), RtTypeListCtor::Cons(ty, tys)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ExecOutputEmit(ResolveOp(m, op), ty), ExecOutputVals(ops, tys), ..],
        mem: m,
        status: Running(),
    };

    // -- Finalization: transcripts must be completely consumed --
    finish_exec_ok_nocomm: {
        k: [FinishExec(), ..],
        docomm: false,
        pubtxin: IntListCtor::Nil(),
        pubtxout: IntListCtor::Nil(),
        privtx: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [..],
        docomm: false,
        pubtxin: IntListCtor::Nil(),
        pubtxout: IntListCtor::Nil(),
        privtx: IntListCtor::Nil(),
        status: Done(),
    };

    finish_exec_ok_docomm: {
        k: [FinishExec(), ..],
        docomm: true,
        commcomm: SomeComm(c, r),
        allrawinputs: rawins,
        outputs: outs,
        pubtxin: IntListCtor::Nil(),
        pubtxout: IntListCtor::Nil(),
        privtx: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [
            CheckCommStep(
                c == PoseidonHash(IntListCtor::Cons(r, AppendIntList(rawins, EncodeValList(outs)))),
            ),
            ..
        ],
        docomm: true,
        commcomm: SomeComm(c, r),
        allrawinputs: rawins,
        outputs: outs,
        pubtxin: IntListCtor::Nil(),
        pubtxout: IntListCtor::Nil(),
        privtx: IntListCtor::Nil(),
        status: Running(),
    };

    #[k::rule(owise)]
    finish_exec_leftover: {
        k: [FinishExec(), ..],
        status: Running(),
    } => {
        k: [Fail("transcripts not fully consumed"), ..],
        status: Running(),
    };
}

// ---------------------------------------------------------------------------
// Internal micro-step control constructors & rules
// ---------------------------------------------------------------------------

k::sorts! {
    EvalStep: k::KItem;
    // Result of taking & decoding `EncodedLen(ty)` elements from an `IntList`.
    TakeRes: k::KResult;
    // Result of binding a list of `Native` values into `<mem>`.
    MapOrErr: k::KResult;
}

#[k::constructors(sort = TakeRes, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum TakeResCtor {
    #[k::syntax("#takeOk({val}, {rest})")] TakeOk { val: ZkirVal, rest: IntList },
    #[k::syntax("#takeErr({msg})")] TakeErr { msg: string::String },
}

#[k::constructors(sort = MapOrErr, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum MapOrErrCtor {
    #[k::syntax("#okMap({mem})")] OkMap { mem: Map<string::String, ZkirVal> },
    #[k::syntax("#errMap({msg})")] ErrMap { msg: string::String },
}

#[k::function(total, internal)]
pub fn TakeAndDecode(ty: Term<RtType>, queue: Term<IntList>) -> Term<TakeRes> {
    if !IsTypeValid(ty) {
        TakeResCtor::TakeErr("invalid type")
    } else if IntListLen(queue) < EncodedLen(ty) {
        TakeResCtor::TakeErr("input or transcript underflow")
    } else {
        WrapTakeDecode(
            DecodeTypedFrs(ty, TakeIntList(EncodedLen(ty), queue)),
            DropIntList(EncodedLen(ty), queue),
        )
    }
}

#[k::function(total, internal)]
pub fn WrapTakeDecode(res: Term<ValOrErr>, rest: Term<IntList>) -> Term<TakeRes>;

k::equations! {
    for WrapTakeDecode;
    use ValOrErrCtor::*;
    use TakeResCtor::*;

    wrap_td_ok:  (OkVal(val), rest) => TakeOk(val, rest);
    wrap_td_err: (ErrVal(msg), _) => TakeErr(msg);
}

#[k::function(total, internal)]
pub fn BindNativesMap(
    mem: Term<Map<string::String, ZkirVal>>,
    vals: Term<IntsOrErr>,
    outs: Term<StrList>,
) -> Term<MapOrErr>;

k::equations! {
    for BindNativesMap;
    use IntsOrErrCtor::*;
    use MapOrErrCtor::*;

    bind_nm_err: (_, ErrInts(msg), _) => ErrMap(msg);
    bind_nm_ok:  (mem, OkInts(xs), outs) => BindNativesLoop(mem, xs, outs);
}

#[k::function(total, internal)]
pub fn BindNativesLoop(
    mem: Term<Map<string::String, ZkirVal>>,
    xs: Term<IntList>,
    outs: Term<StrList>,
) -> Term<MapOrErr>;

k::equations! {
    for BindNativesLoop;
    use MapOrErrCtor::*;
    use ZkirValCtor::*;

    bind_nl_done: (mem, IntListCtor::Nil(), StrListCtor::Nil()) => OkMap(mem);
    bind_nl_step: (mem, IntListCtor::Cons(x, xs), StrListCtor::Cons(name, names)) =>
        BindNativesLoop(map::update(mem, name, VNative(x)), xs, names);

    #[k::equation(owise)]
    bind_nl_arity: (_, _, _) => ErrMap("unexpected output length");
}

#[k::function(total, internal)]
pub fn BindIntoCoordsMap(
    mem: Term<Map<string::String, ZkirVal>>,
    vp: Term<ValOrErr>,
    x_name: Term<string::String>,
    y_name: Term<string::String>,
) -> Term<MapOrErr>;

k::equations! {
    for BindIntoCoordsMap;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use RtTypeCtor::*;
    use MapOrErrCtor::*;

    bind_ic_err: (_, ErrVal(msg), _, _) => ErrMap(msg);
    bind_ic_jj: (mem, OkVal(VPointAffine(TJubjubPoint(), x, y)), xn, yn) =>
        OkMap(map::update(map::update(mem, xn, VNative(x)), yn, VNative(y)));
    bind_ic_k256: (mem, OkVal(VPointAffine(TSecp256k1Point(), x, y)), xn, yn) =>
        OkMap(map::update(
            map::update(mem, xn, VField(TSecp256k1Base(), x)),
            yn,
            VField(TSecp256k1Base(), y),
        ));
    bind_ic_p256: (mem, OkVal(VPointAffine(TSecp256r1Point(), x, y)), xn, yn) =>
        OkMap(map::update(
            map::update(mem, xn, VField(TSecp256r1Base(), x)),
            yn,
            VField(TSecp256r1Base(), y),
        ));
    bind_ic_25519: (mem, OkVal(VPointAffine(TCurve25519Point(), x, y)), xn, yn) =>
        OkMap(map::update(
            map::update(mem, xn, VField(TCurve25519Base(), x)),
            yn,
            VField(TCurve25519Base(), y),
        ));
    bind_ic_inf: (_, OkVal(VPointInf(_)), _, _) =>
        ErrMap("cannot extract coordinates of Weierstrass identity");

    #[k::equation(owise)]
    bind_ic_bad: (_, _, _, _) => ErrMap("into_coordinates expects curve point");
}

#[k::constructors(sort = EvalStep, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum EvalStepCtor {
    #[k::syntax("#checkCircuitValid({syntax_only}, {docomm}, {types_ok})")]
    CheckCircuitValid { syntax_only: Bool, docomm: Bool, types_ok: Bool },
    #[k::syntax("#applyInputTake({name}, {res}, {rest})")]
    ApplyInputTake {
        name: string::String,
        res: TakeRes,
        rest: crate::semantics::InputDeclList,
    },
    #[k::syntax("#applyTxTake({is_pub}, {name}, {res})")]
    ApplyTxTake { is_pub: Bool, name: string::String, res: TakeRes },
    #[k::syntax("#applyTxDefault({valid}, {ty}, {out})")]
    ApplyTxDefault { valid: Bool, ty: RtType, out: string::String },
    #[k::syntax("#setPreimageList({slot}, {res})")]
    SetPreimageList { slot: Int, res: IntsOrErr },
    #[k::syntax("#setCommComm({comm}, {rand})")]
    SetCommComm { comm: Int, rand: Int },
    #[k::syntax("#checkCommStep({ok})")]
    CheckCommStep { ok: Bool },
    #[k::syntax("#storeOrFail({name}, {res})")]
    StoreOrFail { name: string::String, res: ValOrErr },
    #[k::syntax("#applyMapOrFail({res})")]
    ApplyMapOrFail { res: MapOrErr },
    #[k::syntax("#checkValOrFail({res})")]
    CheckValOrFail { res: ValOrErr },
    #[k::syntax("#checkAssertStep({res})")]
    CheckAssertStep { res: ValOrErr },
    #[k::syntax("#execTranscriptRead({is_pub}, {guard}, {ty}, {out})")]
    ExecTranscriptRead {
        is_pub: Bool,
        guard: ValOrErr,
        ty: RtType,
        out: string::String,
    },
    #[k::syntax("#execImpactStep({guard}, {ops})")]
    ExecImpactStep { guard: ValOrErr, ops: OpQueue },
    #[k::syntax("#execImpactEmit({res})")]
    ExecImpactEmit { res: ValOrErr },
    #[k::syntax("#execOutputEmit({res}, {expected_ty})")]
    ExecOutputEmit { res: ValOrErr, expected_ty: RtType },
}

k::rules! {
    for ZkirMachine;

    use EvalStepCtor::*;
    use ExecControlCtor::*;
    use ExecStatusCtor::*;
    use IntListCtor::*;
    use IntsOrErrCtor::*;
    use MapOrErrCtor::*;
    use OptCommCtor::*;
    use SkipItemCtor::*;
    use SkipListCtor::*;
    use TakeResCtor::*;
    use ValListCtor::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    // -- CheckCircuitValid --
    check_circuit_valid_bad_type: {
        k: [CheckCircuitValid(_, _, false), ..],
        status: Running(),
    } => {
        k: [Fail("invalid type in circuit signature"), ..],
        status: Running(),
    };

    check_circuit_valid_syntax_only: {
        k: [CheckCircuitValid(true, _, true), ..],
        status: Running(),
    } => {
        k: [..],
        status: Done(),
    };

    check_circuit_valid_exec_ok: {
        k: [CheckCircuitValid(false, _, true), ..],
        status: Running(),
    } => {
        k: [..],
        status: Running(),
    };

    // -- ApplyInputTake --
    apply_input_take_ok: {
        k: [ApplyInputTake(name, TakeOk(val, rest_raws), rest_decls), ..],
        rawinputs: _,
        mem: m,
        status: Running(),
    } => {
        k: [BindInputs(rest_decls), ..],
        rawinputs: rest_raws,
        mem: map::update(m, name, val),
        status: Running(),
    };

    apply_input_take_err: {
        k: [ApplyInputTake(_, TakeErr(msg), _), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    // -- ApplyMapOrFail --
    apply_map_ok: {
        k: [ApplyMapOrFail(OkMap(new_m)), ..],
        mem: _,
        status: Running(),
    } => {
        k: [..],
        mem: new_m,
        status: Running(),
    };

    apply_map_err: {
        k: [ApplyMapOrFail(ErrMap(msg)), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    // -- SetPreimageList --
    set_preimage_err: {
        k: [SetPreimageList(_, ErrInts(msg)), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    set_preimage_inputs: {
        k: [SetPreimageList(0, OkInts(xs)), ..],
        rawinputs: _,
        allrawinputs: _,
        status: Running(),
    } => {
        k: [..],
        rawinputs: xs,
        allrawinputs: xs,
        status: Running(),
    };

    set_preimage_privtx: {
        k: [SetPreimageList(1, OkInts(xs)), ..],
        privtx: _,
        status: Running(),
    } => {
        k: [..],
        privtx: xs,
        status: Running(),
    };

    set_preimage_pubtxin: {
        k: [SetPreimageList(2, OkInts(xs)), ..],
        pubtxin: _,
        status: Running(),
    } => {
        k: [..],
        pubtxin: xs,
        status: Running(),
    };

    set_preimage_pubtxout: {
        k: [SetPreimageList(3, OkInts(xs)), ..],
        pubtxout: _,
        status: Running(),
    } => {
        k: [..],
        pubtxout: xs,
        status: Running(),
    };

    // -- SetCommComm & CheckCommStep --
    #[k::requires(c >= 0 && r >= 0)]
    set_comm_ok: {
        k: [SetCommComm(c, r), ..],
        commcomm: _,
        status: Running(),
    } => {
        k: [..],
        commcomm: SomeComm(c, r),
        status: Running(),
    };

    #[k::rule(owise)]
    set_comm_bad: {
        k: [SetCommComm(_, _), ..],
        status: Running(),
    } => {
        k: [Fail("out of range communications_commitment"), ..],
        status: Running(),
    };

    check_comm_ok: {
        k: [CheckCommStep(true), ..],
        status: Running(),
    } => {
        k: [..],
        status: Done(),
    };

    check_comm_bad: {
        k: [CheckCommStep(false), ..],
        status: Running(),
    } => {
        k: [Fail("communications commitment mismatch"), ..],
        status: Running(),
    };

    // -- StoreOrFail --
    store_ok: {
        k: [StoreOrFail(name, OkVal(val)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [..],
        mem: map::update(m, name, val),
        status: Running(),
    };

    store_err: {
        k: [StoreOrFail(_, ErrVal(msg)), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    // -- CheckValOrFail --
    check_val_ok: {
        k: [CheckValOrFail(OkVal(_)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Running(),
    };

    check_val_err: {
        k: [CheckValOrFail(ErrVal(msg)), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    // -- CheckAssertStep --
    check_assert_true: {
        k: [CheckAssertStep(OkVal(VNative(1))), ..],
        status: Running(),
    } => {
        k: [..],
        status: Running(),
    };

    check_assert_false: {
        k: [CheckAssertStep(OkVal(VNative(0))), ..],
        status: Running(),
    } => {
        k: [Fail("failed direct assertion"), ..],
        status: Running(),
    };

    check_assert_err: {
        k: [CheckAssertStep(ErrVal(msg)), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    #[k::requires(n != 0 && n != 1)]
    check_assert_non_bool: {
        k: [CheckAssertStep(OkVal(VNative(n))), ..],
        status: Running(),
    } => {
        k: [Fail("expected boolean"), ..],
        status: Running(),
    };

    #[k::rule(owise)]
    check_assert_wrong_type: {
        k: [CheckAssertStep(OkVal(_)), ..],
        status: Running(),
    } => {
        k: [Fail("expected boolean"), ..],
        status: Running(),
    };

    // -- ExecTranscriptRead (PublicInput / PrivateInput) --
    tx_read_guard_err: {
        k: [ExecTranscriptRead(_, ErrVal(msg), _, _), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    tx_read_guarded_off: {
        k: [ExecTranscriptRead(_, OkVal(VNative(0)), ty, out), ..],
        status: Running(),
    } => {
        k: [ApplyTxDefault(IsTypeValid(ty), ty, out), ..],
        status: Running(),
    };

    tx_read_default_ok: {
        k: [ApplyTxDefault(true, ty, out), ..],
        mem: m,
        status: Running(),
    } => {
        k: [..],
        mem: map::update(m, out, DefaultValForType(ty)),
        status: Running(),
    };

    tx_read_default_bad: {
        k: [ApplyTxDefault(false, _, _), ..],
        status: Running(),
    } => {
        k: [Fail("invalid type"), ..],
        status: Running(),
    };

    tx_read_pub_dispatch: {
        k: [ExecTranscriptRead(true, OkVal(VNative(1)), ty, out), ..],
        pubtxout: q,
        status: Running(),
    } => {
        k: [ApplyTxTake(true, out, TakeAndDecode(ty, q)), ..],
        pubtxout: q,
        status: Running(),
    };

    tx_read_priv_dispatch: {
        k: [ExecTranscriptRead(false, OkVal(VNative(1)), ty, out), ..],
        privtx: q,
        status: Running(),
    } => {
        k: [ApplyTxTake(false, out, TakeAndDecode(ty, q)), ..],
        privtx: q,
        status: Running(),
    };

    tx_take_pub_ok: {
        k: [ApplyTxTake(true, out, TakeOk(val, rest)), ..],
        pubtxout: _,
        mem: m,
        status: Running(),
    } => {
        k: [..],
        pubtxout: rest,
        mem: map::update(m, out, val),
        status: Running(),
    };

    tx_take_priv_ok: {
        k: [ApplyTxTake(false, out, TakeOk(val, rest)), ..],
        privtx: _,
        mem: m,
        status: Running(),
    } => {
        k: [..],
        privtx: rest,
        mem: map::update(m, out, val),
        status: Running(),
    };

    tx_take_err: {
        k: [ApplyTxTake(_, _, TakeErr(msg)), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    // -- ExecImpactStep & ExecImpactEmit --
    impact_guard_err: {
        k: [ExecImpactStep(ErrVal(msg), _), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    impact_guarded_off: {
        k: [ExecImpactStep(OkVal(VNative(0)), ops), ..],
        pis: ps,
        piskips: sks,
        status: Running(),
    } => {
        k: [..],
        pis: AppendIntList(ps, RepeatZeros(OpQueueLen(ops))),
        piskips: AppendSkipList(sks, SkipListCtor::Cons(SkipSome(OpQueueLen(ops)), SkipListCtor::Nil())),
        status: Running(),
    };

    impact_guarded_on: {
        k: [ExecImpactStep(OkVal(VNative(1)), ops), ..],
        piskips: sks,
        status: Running(),
    } => {
        k: [ExecImpactActive(ops), ..],
        piskips: AppendSkipList(sks, SkipListCtor::Cons(SkipNone(), SkipListCtor::Nil())),
        status: Running(),
    };

    impact_emit_err: {
        k: [ExecImpactEmit(ErrVal(msg)), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    #[k::rule(owise)]
    impact_emit_wrong_type: {
        k: [ExecImpactEmit(OkVal(_)), ..],
        status: Running(),
    } => {
        k: [Fail("impact expects Native inputs"), ..],
        status: Running(),
    };

    #[k::requires(x == expected)]
    impact_emit_ok: {
        k: [ExecImpactEmit(OkVal(VNative(x))), ..],
        pubtxin: IntListCtor::Cons(expected, rest),
        pis: ps,
        status: Running(),
    } => {
        k: [..],
        pubtxin: rest,
        pis: AppendIntList(ps, IntListCtor::Cons(x, IntListCtor::Nil())),
        status: Running(),
    };

    #[k::requires(x != expected)]
    impact_emit_mismatch: {
        k: [ExecImpactEmit(OkVal(VNative(x))), ..],
        pubtxin: IntListCtor::Cons(expected, rest),
        status: Running(),
    } => {
        k: [Fail("public transcript input mismatch"), ..],
        pubtxin: IntListCtor::Cons(expected, rest),
        status: Running(),
    };

    impact_emit_underflow: {
        k: [ExecImpactEmit(OkVal(VNative(_))), ..],
        pubtxin: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [Fail("public transcript input mismatch"), ..],
        pubtxin: IntListCtor::Nil(),
        status: Running(),
    };

    // -- ExecOutputEmit --
    output_emit_err: {
        k: [ExecOutputEmit(ErrVal(msg), _), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    #[k::requires(RtTypeOfVal(val).eq::<K>(expected_ty))]
    output_emit_ok: {
        k: [ExecOutputEmit(OkVal(val), expected_ty), ..],
        outputs: outs,
        status: Running(),
    } => {
        k: [..],
        outputs: AppendValList(outs, ValListCtor::Cons(val, ValListCtor::Nil())),
        status: Running(),
    };

    #[k::rule(owise)]
    output_emit_type_mismatch: {
        k: [ExecOutputEmit(OkVal(_), _), ..],
        status: Running(),
    } => {
        k: [Fail("output type mismatch"), ..],
        status: Running(),
    };
}
