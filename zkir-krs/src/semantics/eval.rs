//! Elaboration and operational execution rules for `zkir-krs` (M1.1 core slice).

use k::Term;
use k::builtin::{Bool, Int, Map, int, map, string};

use crate::lexical::{HexImmStr, VarStr};
use crate::syntax::Operand;
use crate::semantics::field::{
    DecodeHexImm, DecodeNat, DecodeVar, FR_BITS, FR_STORED_BITS, FrAdd, FrInv, FrModulus, FrMul,
    FrNeg, Pow2,
};
use crate::semantics::{
    AppendIntList, AppendSkipList, AppendValList, DecodeHexImmList, DefaultValForType,
    ExecControlCtor, ExecStatusCtor, HasBit, InputDeclCtor, InputDeclListCtor, InstrQueueCtor,
    IntListCtor, IntsOrErr, IntsOrErrCtor, LowerInputList, LowerInstrList, LowerOperandList,
    LowerType, LowerTypeList, LowerVarList, OpQueue, OpQueueCtor, OpQueueLen, RepeatZeros, RtType,
    RtTypeCtor, RtTypeListCtor, RtTypeOfVal, SkipItemCtor, SkipListCtor, StrListCtor, ValListCtor,
    ValOrErr, ValOrErrCtor, ZkirMachine, ZkirVal, ZkirValCtor,
};
use crate::syntax::core_ops::CoreInstrSyntax;
use crate::syntax::{
    CircuitFieldSyntax, CircuitFieldsSeq, OptOperand, OptOperandSyntax, PreimageFieldSyntax,
    PreimageFieldsSeq, ZkirCircuitSyntax, ZkirPreimageSyntax, ZkirTestSyntax,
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
pub fn DecodeTypedFr(ty: Term<RtType>, raw: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for DecodeTypedFr;
    use RtTypeCtor::*;
    use ZkirValCtor::*;
    use ValOrErrCtor::*;

    decode_fr_native: (TNative(), x) => OkVal(VNative(x));
    decode_fr_bool_0: (TBool(), 0) => OkVal(VBool(false));
    decode_fr_bool_1: (TBool(), 1) => OkVal(VBool(true));

    #[k::equation(owise)]
    decode_fr_bool_bad: (TBool(), _) => ErrVal("non-canonical Bool encoding");
}

#[k::function(total, internal)]
pub fn EvalAdd(va: Term<ValOrErr>, vb: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalAdd;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_add_ok:    (OkVal(VNative(a)), OkVal(VNative(b))) => OkVal(VNative(FrAdd(a, b)));
    eval_add_err_a: (ErrVal(msg), _) => ErrVal(msg);
    eval_add_err_b: (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    #[k::equation(owise)]
    eval_add_type: (_, _) => ErrVal("unsupported add types");
}

#[k::function(total, internal)]
pub fn EvalMul(va: Term<ValOrErr>, vb: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalMul;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_mul_ok:    (OkVal(VNative(a)), OkVal(VNative(b))) => OkVal(VNative(FrMul(a, b)));
    eval_mul_err_a: (ErrVal(msg), _) => ErrVal(msg);
    eval_mul_err_b: (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    #[k::equation(owise)]
    eval_mul_type: (_, _) => ErrVal("unsupported mul types");
}

#[k::function(total, internal)]
pub fn EvalNeg(va: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalNeg;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_neg_ok:  OkVal(VNative(a)) => OkVal(VNative(FrNeg(a)));
    eval_neg_err: ErrVal(msg) => ErrVal(msg);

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

    eval_inv_err: ErrVal(msg) => ErrVal(msg);

    #[k::equation(owise)]
    eval_inv_type: _ => ErrVal("unsupported inv type");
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
    eval_teq_err_a:  (ErrVal(msg), _) => ErrVal(msg);
    eval_teq_err_b:  (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    #[k::equation(owise)]
    eval_teq_type: (_, _) => ErrVal("unsupported test_eq types");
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

    #[k::requires(RtTypeOfVal(a).eq::<K>(RtTypeOfVal(b)))]
    eval_cs_true: (OkVal(VNative(1)), OkVal(a), OkVal(b)) => OkVal(a);

    #[k::requires(RtTypeOfVal(a).eq::<K>(RtTypeOfVal(b)))]
    eval_cs_false: (OkVal(VNative(0)), OkVal(a), OkVal(b)) => OkVal(b);

    #[k::requires(RtTypeOfVal(a).ne::<K>(RtTypeOfVal(b)))]
    eval_cs_type_mismatch: (OkVal(VNative(_)), OkVal(a), OkVal(b)) =>
        ErrVal("unsupported cond_select types");

    #[k::equation(owise)]
    eval_cs_bad_bit: (_, _, _) => ErrVal("expected boolean");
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
    use IntListCtor::*;
    use ValOrErrCtor::*;

    eval_lc_err:     (_, ErrInts(msg)) => ErrVal(msg);
    eval_lc_one:     (ty, OkInts(Cons(x, Nil()))) => DecodeTypedFr(ty, x);

    #[k::equation(owise)]
    eval_lc_bad_len: (_, _) => ErrVal("invalid constant encoding length");
}

#[k::function(total, internal)]
pub fn EvalEncodeSingle(v: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalEncodeSingle;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_enc_err:    ErrVal(msg) => ErrVal(msg);
    eval_enc_native: OkVal(VNative(x)) => OkVal(VNative(x));
    eval_enc_bool:   OkVal(VBool(b)) => OkVal(VNative(BoolToInt(b)));
}

#[k::function(total, internal)]
pub fn CheckEqualVals(va: Term<ValOrErr>, vb: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for CheckEqualVals;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    check_eq_err_a: (ErrVal(msg), _) => ErrVal(msg);
    check_eq_err_b: (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    #[k::requires(a == b)]
    check_eq_nat_ok: (OkVal(VNative(a)), OkVal(VNative(b))) => OkVal(VNative(a));

    #[k::requires(a != b)]
    check_eq_nat_fail: (OkVal(VNative(a)), OkVal(VNative(b))) => ErrVal("equality constraint failed");

    #[k::requires(a == b)]
    check_eq_bool_ok: (OkVal(VBool(a)), OkVal(VBool(b))) => OkVal(VBool(a));

    #[k::requires(a != b)]
    check_eq_bool_fail: (OkVal(VBool(a)), OkVal(VBool(b))) => ErrVal("equality constraint failed");

    #[k::equation(owise)]
    check_eq_type: (_, _) => ErrVal("unsupported constrain_eq types");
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
// Rewrite rules: elaboration & execution
// ---------------------------------------------------------------------------

k::rules! {
    for ZkirMachine;

    use CoreInstrSyntax::*;
    use CircuitFieldSyntax::*;
    use EvalStepCtor::*;
    use ExecControlCtor::*;
    use ExecStatusCtor::*;
    use InputDeclCtor::*;
    use InputDeclListCtor::*;
    use InstrQueueCtor::*;
    use IntListCtor::*;
    use IntsOrErrCtor::*;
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
    check_circuit_syntax_only_ok: {
        k: [CheckCircuitFields(true), ..],
        seenfields: seen,
        status: Running(),
    } => {
        k: [..],
        seenfields: seen,
        status: Done(),
    };

    #[k::requires(seen == 31)]
    check_circuit_exec_ok: {
        k: [CheckCircuitFields(false), ..],
        seenfields: seen,
        docomm: false,
        status: Running(),
    } => {
        k: [..],
        seenfields: seen,
        docomm: false,
        status: Running(),
    };

    #[k::requires(seen == 31)]
    check_circuit_exec_docomm_unsupported: {
        k: [CheckCircuitFields(false), ..],
        seenfields: seen,
        docomm: true,
        status: Running(),
    } => {
        k: [Fail("communications commitment requires Poseidon (M1.4)"), ..],
        seenfields: seen,
        docomm: true,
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

    // -- Input decoding & binding --
    bind_inputs_done_ok: {
        k: [BindInputs(InputDeclListCtor::Nil()), ..],
        rawinputs: IntListCtor::Nil(),
        binding: b,
        pis: _,
        instrs: qs,
        status: Running(),
    } => {
        k: [RunInstrs(qs), FinishExec(), ..],
        rawinputs: IntListCtor::Nil(),
        binding: b,
        pis: IntListCtor::Cons(b, IntListCtor::Nil()),
        instrs: qs,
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

    bind_inputs_missing_raw: {
        k: [BindInputs(InputDeclListCtor::Cons(_, _)), ..],
        rawinputs: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [Fail("not enough raw inputs"), ..],
        rawinputs: IntListCtor::Nil(),
        status: Running(),
    };

    bind_inputs_step: {
        k: [BindInputs(InputDeclListCtor::Cons(Decl(name, ty), rest)), ..],
        rawinputs: IntListCtor::Cons(raw, rtail),
        mem: m,
        status: Running(),
    } => {
        k: [StoreOrFail(name, DecodeTypedFr(ty, raw)), BindInputs(rest), ..],
        rawinputs: rtail,
        mem: m,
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

    // -- Encode (M1.1: 1 output for Native / Bool) --
    exec_encode: {
        k: [ExecInstr(Encode(_, _, _, inp, _, outs)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ExecEncodeStep(EvalEncodeSingle(ResolveOp(m, inp)), LowerVarList(outs)), ..],
        mem: m,
        status: Running(),
    };

    // -- DivModPowerOfTwo --
    exec_div_mod_pow2: {
        k: [ExecInstr(DivModPowerOfTwo(_, _, _, v, _, bits, _, outs)), ..],
        mem: m,
        status: Running(),
    } => {
        k: [ExecDivModStep(ResolveOp(m, v), DecodeNat(bits), LowerVarList(outs)), ..],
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
        k: [CheckBitsStep(ResolveOp(m, v), DecodeNat(bits)), ..],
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
    finish_exec_ok: {
        k: [FinishExec(), ..],
        pubtxin: IntListCtor::Nil(),
        pubtxout: IntListCtor::Nil(),
        privtx: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [..],
        pubtxin: IntListCtor::Nil(),
        pubtxout: IntListCtor::Nil(),
        privtx: IntListCtor::Nil(),
        status: Done(),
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
}

#[k::constructors(sort = EvalStep, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum EvalStepCtor {
    #[k::syntax("#setPreimageList({slot}, {res})")]
    SetPreimageList { slot: Int, res: IntsOrErr },
    #[k::syntax("#storeOrFail({name}, {res})")]
    StoreOrFail { name: string::String, res: ValOrErr },
    #[k::syntax("#checkValOrFail({res})")]
    CheckValOrFail { res: ValOrErr },
    #[k::syntax("#checkAssertStep({res})")]
    CheckAssertStep { res: ValOrErr },
    #[k::syntax("#checkBitsStep({res}, {bits})")]
    CheckBitsStep { res: ValOrErr, bits: Int },
    #[k::syntax("#execEncodeStep({res}, {outs})")]
    ExecEncodeStep { res: ValOrErr, outs: crate::semantics::StrList },
    #[k::syntax("#execDivModStep({res}, {bits}, {outs})")]
    ExecDivModStep { res: ValOrErr, bits: Int, outs: crate::semantics::StrList },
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
    use SkipItemCtor::*;
    use SkipListCtor::*;
    use StrListCtor::*;
    use ValListCtor::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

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
        status: Running(),
    } => {
        k: [..],
        rawinputs: xs,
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

    check_assert_wrong_type: {
        k: [CheckAssertStep(OkVal(VBool(_))), ..],
        status: Running(),
    } => {
        k: [Fail("expected boolean"), ..],
        status: Running(),
    };

    // -- CheckBitsStep --
    check_bits_err: {
        k: [CheckBitsStep(ErrVal(msg), _), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    #[k::requires(bits >= FR_BITS)]
    check_bits_excessive: {
        k: [CheckBitsStep(OkVal(VNative(_)), bits), ..],
        status: Running(),
    } => {
        k: [Fail("excessive bit bound"), ..],
        status: Running(),
    };

    #[k::requires(bits < FR_BITS && v < Pow2(bits))]
    check_bits_ok: {
        k: [CheckBitsStep(OkVal(VNative(v)), bits), ..],
        status: Running(),
    } => {
        k: [..],
        status: Running(),
    };

    #[k::rule(owise)]
    check_bits_oob: {
        k: [CheckBitsStep(OkVal(VNative(_)), _), ..],
        status: Running(),
    } => {
        k: [Fail("bit bound failed"), ..],
        status: Running(),
    };

    check_bits_wrong_type: {
        k: [CheckBitsStep(OkVal(VBool(_)), _), ..],
        status: Running(),
    } => {
        k: [Fail("constrain_bits expects Native operand"), ..],
        status: Running(),
    };

    // -- ExecEncodeStep (M1.1: Native and Bool encode to 1 Fr) --
    encode_step_err: {
        k: [ExecEncodeStep(ErrVal(msg), _), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    encode_step_ok: {
        k: [ExecEncodeStep(OkVal(val), StrListCtor::Cons(out, StrListCtor::Nil())), ..],
        mem: m,
        status: Running(),
    } => {
        k: [..],
        mem: map::update(m, out, val),
        status: Running(),
    };

    encode_step_bad_arity_0: {
        k: [ExecEncodeStep(OkVal(_), StrListCtor::Nil()), ..],
        status: Running(),
    } => {
        k: [Fail("unexpected output length of encode instruction"), ..],
        status: Running(),
    };

    encode_step_bad_arity_many: {
        k: [ExecEncodeStep(OkVal(_), StrListCtor::Cons(_, StrListCtor::Cons(_, _))), ..],
        status: Running(),
    } => {
        k: [Fail("unexpected output length of encode instruction"), ..],
        status: Running(),
    };

    // -- ExecDivModStep --
    divmod_err: {
        k: [ExecDivModStep(ErrVal(msg), _, _), ..],
        status: Running(),
    } => {
        k: [Fail(msg), ..],
        status: Running(),
    };

    #[k::requires(bits <= FR_STORED_BITS)]
    divmod_ok: {
        k: [
            ExecDivModStep(
                OkVal(VNative(v)),
                bits,
                StrListCtor::Cons(q_name, StrListCtor::Cons(r_name, StrListCtor::Nil())),
            ),
            ..
        ],
        mem: m,
        status: Running(),
    } => {
        k: [..],
        mem: map::update(
            map::update(m, q_name, VNative(int::div_euclid(v, Pow2(bits)))),
            r_name,
            VNative(int::rem_euclid(v, Pow2(bits))),
        ),
        status: Running(),
    };

    #[k::requires(bits > FR_STORED_BITS)]
    divmod_excessive_bits: {
        k: [
            ExecDivModStep(
                OkVal(VNative(_)),
                bits,
                StrListCtor::Cons(_, StrListCtor::Cons(_, StrListCtor::Nil())),
            ),
            ..
        ],
        status: Running(),
    } => {
        k: [Fail("excessive bit count"), ..],
        status: Running(),
    };

    divmod_wrong_type: {
        k: [
            ExecDivModStep(
                OkVal(VBool(_)),
                _,
                StrListCtor::Cons(_, StrListCtor::Cons(_, StrListCtor::Nil())),
            ),
            ..
        ],
        status: Running(),
    } => {
        k: [Fail("div_mod_power_of_two expects Native operand"), ..],
        status: Running(),
    };

    divmod_bad_arity_0: {
        k: [ExecDivModStep(OkVal(_), _, StrListCtor::Nil()), ..],
        status: Running(),
    } => {
        k: [Fail("div_mod_power_of_two requires exactly 2 outputs"), ..],
        status: Running(),
    };

    divmod_bad_arity_1: {
        k: [ExecDivModStep(OkVal(_), _, StrListCtor::Cons(_, StrListCtor::Nil())), ..],
        status: Running(),
    } => {
        k: [Fail("div_mod_power_of_two requires exactly 2 outputs"), ..],
        status: Running(),
    };

    divmod_bad_arity_many: {
        k: [
            ExecDivModStep(
                OkVal(_),
                _,
                StrListCtor::Cons(_, StrListCtor::Cons(_, StrListCtor::Cons(_, _))),
            ),
            ..,
        ],
        status: Running(),
    } => {
        k: [Fail("div_mod_power_of_two requires exactly 2 outputs"), ..],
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
        mem: m,
        status: Running(),
    } => {
        k: [..],
        mem: map::update(m, out, DefaultValForType(ty)),
        status: Running(),
    };

    tx_read_pub_ok: {
        k: [ExecTranscriptRead(true, OkVal(VNative(1)), ty, out), ..],
        pubtxout: IntListCtor::Cons(raw, rest),
        status: Running(),
    } => {
        k: [StoreOrFail(out, DecodeTypedFr(ty, raw)), ..],
        pubtxout: rest,
        status: Running(),
    };

    tx_read_pub_empty: {
        k: [ExecTranscriptRead(true, OkVal(VNative(1)), _, _), ..],
        pubtxout: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [Fail("public transcript output underflow"), ..],
        pubtxout: IntListCtor::Nil(),
        status: Running(),
    };

    tx_read_priv_ok: {
        k: [ExecTranscriptRead(false, OkVal(VNative(1)), ty, out), ..],
        privtx: IntListCtor::Cons(raw, rest),
        status: Running(),
    } => {
        k: [StoreOrFail(out, DecodeTypedFr(ty, raw)), ..],
        privtx: rest,
        status: Running(),
    };

    tx_read_priv_empty: {
        k: [ExecTranscriptRead(false, OkVal(VNative(1)), _, _), ..],
        privtx: IntListCtor::Nil(),
        status: Running(),
    } => {
        k: [Fail("private transcript underflow"), ..],
        privtx: IntListCtor::Nil(),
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

    impact_emit_wrong_type: {
        k: [ExecImpactEmit(OkVal(VBool(_))), ..],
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
