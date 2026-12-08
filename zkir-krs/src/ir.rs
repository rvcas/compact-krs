//! Reusable internal ZKIR v3.1 IR, JSON serializer, and BLS12-381 `Fr` operational
//! evaluator (`zkir-krs:ir` facet).
//!
//! Contains zero concrete lexical tokens or `k::layout!` declarations, so downstream
//! language specifications (such as `compact-zkir-krs`) can compose `zkir-krs:ir`
//! without grammar collisions, lower directly into `ZIrCircuit`, evaluate inside K,
//! and render canonical ZKIR v3.1 JSON accepted by both `zkir-krs` and `midnight-zkir`.

use k::Term;
use k::builtin::{Bool, Int, Map, int, map, string};

// ---------------------------------------------------------------------------
// BLS12-381 Fr arithmetic
// ---------------------------------------------------------------------------

/// BLS12-381 scalar field prime modulus `r` (255 bits).
#[k::function(total, assumed = "valid decimal integer literal", internal)]
pub fn ZIrFrModulus() -> Term<Int> {
    string::to_int("52435875175126190479447740508185965837690552500527637822603658699938581184513")
}

#[k::function(total, assumed = "ZIrFrModulus() > 0", internal)]
pub fn ZIrFrMod(x: Term<Int>) -> Term<Int> {
    int::rem_euclid(x, ZIrFrModulus())
}

#[k::function(total, assumed = "ZIrFrModulus() > 0", internal)]
pub fn ZIrFrAdd(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    int::rem_euclid(a + b, ZIrFrModulus())
}

#[k::function(total, assumed = "ZIrFrModulus() > 0", internal)]
pub fn ZIrFrMul(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    int::rem_euclid(a * b, ZIrFrModulus())
}

#[k::function(total, internal)]
pub fn ZIrFrNeg(a: Term<Int>) -> Term<Int> {
    if a == 0 {
        0
    } else {
        ZIrFrModulus() - a
    }
}

#[k::function(total, assumed = "n >= 0", internal)]
pub fn ZIrPow2(n: Term<Int>) -> Term<Int> {
    int::pow(2, n)
}

// ---------------------------------------------------------------------------
// Internal ZKIR v3.1 IR sorts & constructors
// ---------------------------------------------------------------------------

k::sorts! {
    ZIrType: k::KResult;
    ZIrTypeList: k::KResult;
    ZIrOp: k::KResult;
    ZIrOpList: k::KResult;
    ZIrInput: k::KResult;
    ZIrInputList: k::KResult;
    ZIrInstr: k::KResult;
    ZIrInstrList: k::KResult;
    ZIrCircuit: k::KResult;
    ZIrIntList: k::KResult;
    ZIrIntOrErr: k::KResult;
    ZIrIntsOrErr: k::KResult;
    ZIrEvalRes: k::KResult;
}

#[k::constructors(sort = ZIrType, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrTypeCtor {
    #[k::syntax("#zTyNative")] ZTyNative(),
    #[k::syntax("#zTyBool")] ZTyBool(),
}

#[k::constructors(sort = ZIrTypeList, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrTypeListCtor {
    #[k::syntax(".ZIrTypeList")] ZTyNil(),
    #[k::syntax("#zTyCons({head}, {tail})")] ZTyCons { head: ZIrType, tail: ZIrTypeList },
}

#[k::constructors(sort = ZIrOp, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrOpCtor {
    #[k::syntax("#zVar({name})")] ZOpVar { name: string::String },
    #[k::syntax("#zImm({val})")] ZOpImm { val: Int },
}

#[k::constructors(sort = ZIrOpList, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrOpListCtor {
    #[k::syntax(".ZIrOpList")] ZOpNil(),
    #[k::syntax("#zOpCons({head}, {tail})")] ZOpCons { head: ZIrOp, tail: ZIrOpList },
}

#[k::constructors(sort = ZIrInput, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrInputCtor {
    #[k::syntax("#zInput({name}, {ty})")] ZInputDecl { name: string::String, ty: ZIrType },
}

#[k::constructors(sort = ZIrInputList, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrInputListCtor {
    #[k::syntax(".ZIrInputList")] ZInNil(),
    #[k::syntax("#zInCons({head}, {tail})")] ZInCons { head: ZIrInput, tail: ZIrInputList },
}

#[k::constructors(sort = ZIrInstr, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrInstrCtor {
    #[k::syntax("#zAdd({a}, {b}, {out})")]
    ZAdd { a: ZIrOp, b: ZIrOp, out: string::String },
    #[k::syntax("#zMul({a}, {b}, {out})")]
    ZMul { a: ZIrOp, b: ZIrOp, out: string::String },
    #[k::syntax("#zNeg({a}, {out})")]
    ZNeg { a: ZIrOp, out: string::String },
    #[k::syntax("#zNot({a}, {out})")]
    ZNot { a: ZIrOp, out: string::String },
    #[k::syntax("#zCopy({val}, {out})")]
    ZCopy { val: ZIrOp, out: string::String },
    #[k::syntax("#zTestEq({a}, {b}, {out})")]
    ZTestEq { a: ZIrOp, b: ZIrOp, out: string::String },
    #[k::syntax("#zCondSelect({bit}, {a}, {b}, {out})")]
    ZCondSelect { bit: ZIrOp, a: ZIrOp, b: ZIrOp, out: string::String },
    #[k::syntax("#zLessThan({a}, {b}, {bits}, {out})")]
    ZLessThan { a: ZIrOp, b: ZIrOp, bits: Int, out: string::String },
    #[k::syntax("#zDivModPow2({val}, {bits}, {out_q}, {out_r})")]
    ZDivModPow2 { val: ZIrOp, bits: Int, out_q: string::String, out_r: string::String },
    #[k::syntax("#zReconstitute({divisor}, {modulus}, {bits}, {out})")]
    ZReconstitute { divisor: ZIrOp, modulus: ZIrOp, bits: Int, out: string::String },
    #[k::syntax("#zAssert({cond})")]
    ZAssert { cond: ZIrOp },
    #[k::syntax("#zConstrainEq({a}, {b})")]
    ZConstrainEq { a: ZIrOp, b: ZIrOp },
    #[k::syntax("#zConstrainBool({val})")]
    ZConstrainBool { val: ZIrOp },
    #[k::syntax("#zConstrainBits({val}, {bits})")]
    ZConstrainBits { val: ZIrOp, bits: Int },
    #[k::syntax("#zPrivateInput({ty}, {out})")]
    ZPrivateInput { ty: ZIrType, out: string::String },
    #[k::syntax("#zPrivateInputGuarded({guard}, {ty}, {out})")]
    ZPrivateInputGuarded { guard: ZIrOp, ty: ZIrType, out: string::String },
    #[k::syntax("#zImpact({guard}, {inputs})")]
    ZImpact { guard: ZIrOp, inputs: ZIrOpList },
    #[k::syntax("#zOutput({vals})")]
    ZOutput { vals: ZIrOpList },
}

#[k::constructors(sort = ZIrInstrList, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrInstrListCtor {
    #[k::syntax(".ZIrInstrList")] ZInsNil(),
    #[k::syntax("#zInsCons({head}, {tail})")] ZInsCons { head: ZIrInstr, tail: ZIrInstrList },
}

#[k::constructors(sort = ZIrCircuit, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrCircuitCtor {
    #[k::syntax("#zCircuit({inputs}, {outputs}, {do_comm}, {instrs})")]
    ZCircuit {
        inputs: ZIrInputList,
        outputs: ZIrTypeList,
        do_comm: Bool,
        instrs: ZIrInstrList,
    },
}

#[k::constructors(sort = ZIrIntList, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrIntListCtor {
    #[k::syntax(".ZIrIntList")] ZIntNil(),
    #[k::syntax("#zIntCons({head}, {tail})")] ZIntCons { head: Int, tail: ZIrIntList },
}

#[k::constructors(sort = ZIrIntOrErr, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrIntOrErrCtor {
    #[k::syntax("#zOkInt({val})")] ZOkInt { val: Int },
    #[k::syntax("#zErrInt({msg})")] ZErrInt { msg: string::String },
}

#[k::constructors(sort = ZIrIntsOrErr, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrIntsOrErrCtor {
    #[k::syntax("#zOkInts({vals})")] ZOkInts { vals: ZIrIntList },
    #[k::syntax("#zErrInts({msg})")] ZErrInts { msg: string::String },
}

#[k::constructors(sort = ZIrEvalRes, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZIrEvalResCtor {
    #[k::syntax("#zEvalOk({outputs}, {pub_tx})")]
    ZEvalOk { outputs: ZIrIntList, pub_tx: ZIrIntList },
    #[k::syntax("#zEvalErr({msg})")]
    ZEvalErr { msg: string::String },
}

// ---------------------------------------------------------------------------
// List helpers
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn ZIrInstrAppend(a: Term<ZIrInstrList>, b: Term<ZIrInstrList>) -> Term<ZIrInstrList>;

k::equations! {
    for ZIrInstrAppend;
    use ZIrInstrListCtor::*;
    zia_nil: (ZInsNil(), b) => b;
    zia_cons: (ZInsCons(h, t), b) => ZInsCons(h, ZIrInstrAppend(t, b));
}

#[k::function(total, internal)]
pub fn ZIrInstrSnoc(xs: Term<ZIrInstrList>, ins: Term<ZIrInstr>) -> Term<ZIrInstrList> {
    ZIrInstrAppend(xs, ZIrInstrListCtor::ZInsCons(ins, ZIrInstrListCtor::ZInsNil()))
}

#[k::function(total, internal)]
pub fn ZIrOpAppend(a: Term<ZIrOpList>, b: Term<ZIrOpList>) -> Term<ZIrOpList>;

k::equations! {
    for ZIrOpAppend;
    use ZIrOpListCtor::*;
    zoa_nil: (ZOpNil(), b) => b;
    zoa_cons: (ZOpCons(h, t), b) => ZOpCons(h, ZIrOpAppend(t, b));
}

#[k::function(total, internal)]
pub fn ZIrIntAppend(a: Term<ZIrIntList>, b: Term<ZIrIntList>) -> Term<ZIrIntList>;

k::equations! {
    for ZIrIntAppend;
    use ZIrIntListCtor::*;
    zinta_nil: (ZIntNil(), b) => b;
    zinta_cons: (ZIntCons(h, t), b) => ZIntCons(h, ZIrIntAppend(t, b));
}

#[k::function(total, internal)]
pub fn ZIrIntLen(xs: Term<ZIrIntList>) -> Term<Int>;

k::equations! {
    for ZIrIntLen;
    use ZIrIntListCtor::*;
    zintl_nil: ZIntNil() => 0;
    zintl_cons: ZIntCons(_, t) => 1 + ZIrIntLen(t);
}

#[k::function(total, internal)]
pub fn ZIrTypeLen(ts: Term<ZIrTypeList>) -> Term<Int>;

k::equations! {
    for ZIrTypeLen;
    use ZIrTypeListCtor::*;
    ztyl_nil: ZTyNil() => 0;
    ztyl_cons: ZTyCons(_, t) => 1 + ZIrTypeLen(t);
}

#[k::function(total, internal)]
pub fn ZIrRepeatNativeTypes(n: Term<Int>) -> Term<ZIrTypeList> {
    if n <= 0 {
        ZIrTypeListCtor::ZTyNil()
    } else {
        ZIrTypeListCtor::ZTyCons(ZIrTypeCtor::ZTyNative(), ZIrRepeatNativeTypes(n - 1))
    }
}

// ---------------------------------------------------------------------------
// Canonical ZKIR v3.1 JSON serialization
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn ZHexDigit(d: Term<Int>) -> Term<string::String>;

k::equations! {
    for ZHexDigit;
    zhd_0: 0 => "0";
    zhd_1: 1 => "1";
    zhd_2: 2 => "2";
    zhd_3: 3 => "3";
    zhd_4: 4 => "4";
    zhd_5: 5 => "5";
    zhd_6: 6 => "6";
    zhd_7: 7 => "7";
    zhd_8: 8 => "8";
    zhd_9: 9 => "9";
    zhd_10: 10 => "a";
    zhd_11: 11 => "b";
    zhd_12: 12 => "c";
    zhd_13: 13 => "d";
    zhd_14: 14 => "e";
    #[k::equation(owise)]
    zhd_15: _ => "f";
}

#[k::function(total, internal)]
pub fn ZHexByte(b: Term<Int>) -> Term<string::String> {
    ZHexDigit(int::div_euclid(b, 16)) + ZHexDigit(int::rem_euclid(b, 16))
}

#[k::function(total, internal)]
pub fn ZEncodeLeHexLoop(n: Term<Int>) -> Term<string::String> {
    if n <= 0 {
        ""
    } else {
        ZHexByte(int::rem_euclid(n, 256)) + ZEncodeLeHexLoop(int::div_euclid(n, 256))
    }
}

/// Format an `Fr` integer (`0 <= n < r`) as a canonical little-endian ZKIR hex immediate (`"0x..."`).
#[k::function(total, internal)]
pub fn ZFormatHexImm(n: Term<Int>) -> Term<string::String> {
    ZFormatHexImmCanon(ZIrFrMod(n))
}

#[k::function(total, internal)]
pub fn ZFormatHexImmCanon(n: Term<Int>) -> Term<string::String> {
    if n == 0 {
        "0x00"
    } else {
        "0x" + ZEncodeLeHexLoop(n)
    }
}

#[k::function(total, internal)]
pub fn ZQuote() -> Term<string::String> {
    string::chr(34)
}

#[k::function(total, internal)]
pub fn ZQuoteStr(s: Term<string::String>) -> Term<string::String> {
    ZQuote() + s + ZQuote()
}

#[k::function(total, internal)]
pub fn ZKey(k: Term<string::String>) -> Term<string::String> {
    ZQuote() + k + ZQuote() + ":"
}

#[k::function(total, internal)]
pub fn RenderZIrType(ty: Term<ZIrType>) -> Term<string::String>;

k::equations! {
    for RenderZIrType;
    use ZIrTypeCtor::*;
    rzt_native: ZTyNative() => ZQuoteStr("Scalar<BLS12-381>");
    rzt_bool: ZTyBool() => ZQuoteStr("Bool");
}

#[k::function(total, internal)]
pub fn RenderZIrOp(op: Term<ZIrOp>) -> Term<string::String>;

k::equations! {
    for RenderZIrOp;
    use ZIrOpCtor::*;
    rzo_var: ZOpVar(name) => ZQuoteStr(name);
    rzo_imm: ZOpImm(v) => ZQuoteStr(ZFormatHexImm(v));
}

#[k::function(total, internal)]
pub fn RenderZIrOpElems(ops: Term<ZIrOpList>) -> Term<string::String>;

k::equations! {
    for RenderZIrOpElems;
    use ZIrOpListCtor::*;
    rzoe_nil: ZOpNil() => "";
    rzoe_one: ZOpCons(h, ZOpNil()) => RenderZIrOp(h);
    rzoe_many: ZOpCons(h, ZOpCons(h2, t)) =>
        RenderZIrOp(h) + "," + RenderZIrOpElems(ZOpCons(h2, t));
}

#[k::function(total, internal)]
pub fn RenderZIrOpList(ops: Term<ZIrOpList>) -> Term<string::String> {
    "[" + RenderZIrOpElems(ops) + "]"
}

#[k::function(total, internal)]
pub fn RenderZIrTypeElems(tys: Term<ZIrTypeList>) -> Term<string::String>;

k::equations! {
    for RenderZIrTypeElems;
    use ZIrTypeListCtor::*;
    rzte_nil: ZTyNil() => "";
    rzte_one: ZTyCons(h, ZTyNil()) => RenderZIrType(h);
    rzte_many: ZTyCons(h, ZTyCons(h2, t)) =>
        RenderZIrType(h) + "," + RenderZIrTypeElems(ZTyCons(h2, t));
}

#[k::function(total, internal)]
pub fn RenderZIrInput(inp: Term<ZIrInput>) -> Term<string::String>;

k::equations! {
    for RenderZIrInput;
    use ZIrInputCtor::*;
    rzi_decl: ZInputDecl(name, ty) =>
        "{" + ZKey("name") + ZQuoteStr(name) + "," + ZKey("type") + RenderZIrType(ty) + "}";
}

#[k::function(total, internal)]
pub fn RenderZIrInputElems(ins: Term<ZIrInputList>) -> Term<string::String>;

k::equations! {
    for RenderZIrInputElems;
    use ZIrInputListCtor::*;
    rzie_nil: ZInNil() => "";
    rzie_one: ZInCons(h, ZInNil()) => RenderZIrInput(h);
    rzie_many: ZInCons(h, ZInCons(h2, t)) =>
        RenderZIrInput(h) + "," + RenderZIrInputElems(ZInCons(h2, t));
}

#[k::function(total, internal)]
pub fn RenderZIrInstr(ins: Term<ZIrInstr>) -> Term<string::String>;

k::equations! {
    for RenderZIrInstr;
    use ZIrInstrCtor::*;

    rzins_add: ZAdd(a, b, out) =>
        "{" + ZKey("op") + ZQuoteStr("add") + "," + ZKey("a") + RenderZIrOp(a)
        + "," + ZKey("b") + RenderZIrOp(b) + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_mul: ZMul(a, b, out) =>
        "{" + ZKey("op") + ZQuoteStr("mul") + "," + ZKey("a") + RenderZIrOp(a)
        + "," + ZKey("b") + RenderZIrOp(b) + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_neg: ZNeg(a, out) =>
        "{" + ZKey("op") + ZQuoteStr("neg") + "," + ZKey("a") + RenderZIrOp(a)
        + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_not: ZNot(a, out) =>
        "{" + ZKey("op") + ZQuoteStr("not") + "," + ZKey("a") + RenderZIrOp(a)
        + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_copy: ZCopy(val, out) =>
        "{" + ZKey("op") + ZQuoteStr("copy") + "," + ZKey("val") + RenderZIrOp(val)
        + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_teq: ZTestEq(a, b, out) =>
        "{" + ZKey("op") + ZQuoteStr("test_eq") + "," + ZKey("a") + RenderZIrOp(a)
        + "," + ZKey("b") + RenderZIrOp(b) + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_cs: ZCondSelect(bit, a, b, out) =>
        "{" + ZKey("op") + ZQuoteStr("cond_select") + "," + ZKey("bit") + RenderZIrOp(bit)
        + "," + ZKey("a") + RenderZIrOp(a) + "," + ZKey("b") + RenderZIrOp(b)
        + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_lt: ZLessThan(a, b, bits, out) =>
        "{" + ZKey("op") + ZQuoteStr("less_than") + "," + ZKey("a") + RenderZIrOp(a)
        + "," + ZKey("b") + RenderZIrOp(b) + "," + ZKey("bits") + string::from_int(bits)
        + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_dm: ZDivModPow2(val, bits, oq, or_) =>
        "{" + ZKey("op") + ZQuoteStr("div_mod_power_of_two") + "," + ZKey("val") + RenderZIrOp(val)
        + "," + ZKey("bits") + string::from_int(bits)
        + "," + ZKey("outputs") + "[" + ZQuoteStr(oq) + "," + ZQuoteStr(or_) + "]}";

    rzins_rec: ZReconstitute(d, m, bits, out) =>
        "{" + ZKey("op") + ZQuoteStr("reconstitute_field") + "," + ZKey("divisor") + RenderZIrOp(d)
        + "," + ZKey("modulus") + RenderZIrOp(m) + "," + ZKey("bits") + string::from_int(bits)
        + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_assert: ZAssert(cond) =>
        "{" + ZKey("op") + ZQuoteStr("assert") + "," + ZKey("cond") + RenderZIrOp(cond) + "}";

    rzins_ceq: ZConstrainEq(a, b) =>
        "{" + ZKey("op") + ZQuoteStr("constrain_eq") + "," + ZKey("a") + RenderZIrOp(a)
        + "," + ZKey("b") + RenderZIrOp(b) + "}";

    rzins_cbool: ZConstrainBool(val) =>
        "{" + ZKey("op") + ZQuoteStr("constrain_to_boolean") + "," + ZKey("val") + RenderZIrOp(val) + "}";

    rzins_cbits: ZConstrainBits(val, bits) =>
        "{" + ZKey("op") + ZQuoteStr("constrain_bits") + "," + ZKey("val") + RenderZIrOp(val)
        + "," + ZKey("bits") + string::from_int(bits) + "}";

    rzins_priv: ZPrivateInput(ty, out) =>
        "{" + ZKey("op") + ZQuoteStr("private_input") + "," + ZKey("type") + RenderZIrType(ty)
        + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_priv_g: ZPrivateInputGuarded(g, ty, out) =>
        "{" + ZKey("op") + ZQuoteStr("private_input") + "," + ZKey("guard") + RenderZIrOp(g)
        + "," + ZKey("type") + RenderZIrType(ty) + "," + ZKey("output") + ZQuoteStr(out) + "}";

    rzins_impact: ZImpact(g, ins) =>
        "{" + ZKey("op") + ZQuoteStr("impact") + "," + ZKey("guard") + RenderZIrOp(g)
        + "," + ZKey("inputs") + RenderZIrOpList(ins) + "}";

    rzins_output: ZOutput(vals) =>
        "{" + ZKey("op") + ZQuoteStr("output") + "," + ZKey("vals") + RenderZIrOpList(vals) + "}";
}

#[k::function(total, internal)]
pub fn RenderZIrInstrElems(ins: Term<ZIrInstrList>) -> Term<string::String>;

k::equations! {
    for RenderZIrInstrElems;
    use ZIrInstrListCtor::*;
    rzinse_nil: ZInsNil() => "";
    rzinse_one: ZInsCons(h, ZInsNil()) => RenderZIrInstr(h);
    rzinse_many: ZInsCons(h, ZInsCons(h2, t)) =>
        RenderZIrInstr(h) + "," + RenderZIrInstrElems(ZInsCons(h2, t));
}

#[k::function(total, internal)]
pub fn RenderZIrBool(b: Term<Bool>) -> Term<string::String> {
    if b { "true" } else { "false" }
}

/// Serialize a `ZIrCircuit` to canonical ZKIR v3.1 JSON accepted by `zkir-krs` and `midnight-zkir`.
#[k::function(total, internal)]
pub fn RenderZkirJson(circ: Term<ZIrCircuit>) -> Term<string::String>;

k::equations! {
    for RenderZkirJson;
    use ZIrCircuitCtor::*;
    rzj_circ: ZCircuit(inputs, outputs, do_comm, instrs) =>
        "{" + ZKey("version") + "{" + ZKey("major") + "3," + ZKey("minor") + "1}"
        + "," + ZKey("inputs") + "[" + RenderZIrInputElems(inputs) + "]"
        + "," + ZKey("outputs") + "[" + RenderZIrTypeElems(outputs) + "]"
        + "," + ZKey("do_communications_commitment") + RenderZIrBool(do_comm)
        + "," + ZKey("instructions") + "[" + RenderZIrInstrElems(instrs) + "]}";
}

// ---------------------------------------------------------------------------
// In-K ZKIR v3.1 operational evaluator (exact BLS12-381 Fr semantics)
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn ZIrResolveOp(mem: Term<Map<string::String, Int>>, op: Term<ZIrOp>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrResolveOp;
    use ZIrOpCtor::*;
    use ZIrIntOrErrCtor::*;

    zro_var: (mem, ZOpVar(name)) => ZIrLookupVar(mem, name);
    zro_imm: (_, ZOpImm(v)) => ZOkInt(ZIrFrMod(v));
}

#[k::function(total, assumed = "map::get is guarded by map::in_keys", internal)]
pub fn ZIrLookupVar(
    mem: Term<Map<string::String, Int>>,
    name: Term<string::String>,
) -> Term<ZIrIntOrErr> {
    if map::in_keys(name, mem) {
        ZIrIntOrErrCtor::ZOkInt(map::get(mem, name))
    } else {
        ZIrIntOrErrCtor::ZErrInt("zkir variable not found")
    }
}

#[k::function(total, internal)]
pub fn ZIrResolveOpList(
    mem: Term<Map<string::String, Int>>,
    ops: Term<ZIrOpList>,
) -> Term<ZIrIntsOrErr>;

k::equations! {
    for ZIrResolveOpList;
    use ZIrOpListCtor::*;
    use ZIrIntsOrErrCtor::*;

    zrol_nil: (_, ZOpNil()) => ZOkInts(ZIrIntListCtor::ZIntNil());
    zrol_cons: (mem, ZOpCons(h, t)) =>
        ZIrConsResolved(ZIrResolveOp(mem, h), ZIrResolveOpList(mem, t));
}

#[k::function(total, internal)]
pub fn ZIrConsResolved(
    head: Term<ZIrIntOrErr>,
    tail: Term<ZIrIntsOrErr>,
) -> Term<ZIrIntsOrErr>;

k::equations! {
    for ZIrConsResolved;
    use ZIrIntOrErrCtor::*;
    use ZIrIntsOrErrCtor::*;
    use ZIrIntListCtor::*;

    zcr_err_h: (ZErrInt(msg), _) => ZErrInts(msg);
    zcr_err_t: (ZOkInt(_), ZErrInts(msg)) => ZErrInts(msg);
    zcr_ok: (ZOkInt(v), ZOkInts(vs)) => ZOkInts(ZIntCons(v, vs));
}

/// Evaluate a `ZIrCircuit` on raw `Fr` input wires and private transcript wires.
#[k::function(total, internal)]
pub fn EvalZIrCircuit(
    circ: Term<ZIrCircuit>,
    inputs: Term<ZIrIntList>,
    priv_tx: Term<ZIrIntList>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for EvalZIrCircuit;
    use ZIrCircuitCtor::*;

    ezc_run: (ZCircuit(in_decls, out_tys, _, instrs), inputs, priv_tx) =>
        ZIrBindInputs(in_decls, inputs, map::empty(), ZIrTypeLen(out_tys), instrs, priv_tx);
}

#[k::function(total, internal)]
pub fn ZIrBindInputs(
    decls: Term<ZIrInputList>,
    vals: Term<ZIrIntList>,
    mem: Term<Map<string::String, Int>>,
    expected_outs: Term<Int>,
    instrs: Term<ZIrInstrList>,
    priv_tx: Term<ZIrIntList>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrBindInputs;
    use ZIrInputListCtor::*;
    use ZIrInputCtor::*;
    use ZIrIntListCtor::*;
    use ZIrEvalResCtor::*;

    zbi_done: (ZInNil(), ZIntNil(), mem, expected_outs, instrs, priv_tx) =>
        ZIrExecLoop(instrs, mem, priv_tx, ZIntNil(), ZIntNil(), expected_outs);
    zbi_extra: (ZInNil(), ZIntCons(_, _), _, _, _, _) =>
        ZEvalErr("zkir input count mismatch");
    zbi_short: (ZInCons(_, _), ZIntNil(), _, _, _, _) =>
        ZEvalErr("zkir input count mismatch");
    zbi_step: (ZInCons(ZInputDecl(name, _), dt), ZIntCons(v, vt), mem, expected_outs, instrs, priv_tx) =>
        ZIrBindOneInput(name, v, dt, vt, mem, expected_outs, instrs, priv_tx);
}

#[k::function(total, internal)]
pub fn ZIrBindOneInput(
    name: Term<string::String>,
    v: Term<Int>,
    dt: Term<ZIrInputList>,
    vt: Term<ZIrIntList>,
    mem: Term<Map<string::String, Int>>,
    expected_outs: Term<Int>,
    instrs: Term<ZIrInstrList>,
    priv_tx: Term<ZIrIntList>,
) -> Term<ZIrEvalRes> {
    if v < 0 || v >= ZIrFrModulus() {
        ZIrEvalResCtor::ZEvalErr("zkir input out of field range")
    } else {
        ZIrBindInputs(dt, vt, map::update(mem, name, v), expected_outs, instrs, priv_tx)
    }
}

#[k::function(total, internal)]
pub fn ZIrExecLoop(
    instrs: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outputs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    expected_outs: Term<Int>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrExecLoop;
    use ZIrInstrListCtor::*;
    use ZIrInstrCtor::*;
    use ZIrIntListCtor::*;
    use ZIrEvalResCtor::*;

    zel_done: (ZInsNil(), _, ZIntNil(), outputs, pub_tx, expected_outs) =>
        ZIrFinishEval(outputs, pub_tx, expected_outs);
    zel_leftover_priv: (ZInsNil(), _, ZIntCons(_, _), _, _, _) =>
        ZEvalErr("unconsumed private transcript entries");

    zel_add: (ZInsCons(ZAdd(a, b, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalAdd(ZIrResolveOp(mem, a), ZIrResolveOp(mem, b)), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_mul: (ZInsCons(ZMul(a, b, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalMul(ZIrResolveOp(mem, a), ZIrResolveOp(mem, b)), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_neg: (ZInsCons(ZNeg(a, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalNeg(ZIrResolveOp(mem, a)), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_not: (ZInsCons(ZNot(a, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalNot(ZIrResolveOp(mem, a)), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_copy: (ZInsCons(ZCopy(v, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrResolveOp(mem, v), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_teq: (ZInsCons(ZTestEq(a, b, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalTestEq(ZIrResolveOp(mem, a), ZIrResolveOp(mem, b)), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_cs: (ZInsCons(ZCondSelect(bit, a, b, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalCondSelect(ZIrResolveOp(mem, bit), ZIrResolveOp(mem, a), ZIrResolveOp(mem, b)), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_lt: (ZInsCons(ZLessThan(a, b, bits, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalLessThan(ZIrResolveOp(mem, a), ZIrResolveOp(mem, b), bits), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_dm: (ZInsCons(ZDivModPow2(v, bits, oq, or_), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrDivModStep(ZIrResolveOp(mem, v), bits, oq, or_, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_rec: (ZInsCons(ZReconstitute(d, m, bits, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrStoreStep(ZIrEvalReconstitute(ZIrResolveOp(mem, d), ZIrResolveOp(mem, m), bits), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_assert: (ZInsCons(ZAssert(c), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrCheckStep(ZIrEvalAssert(ZIrResolveOp(mem, c)), rest, mem, priv_tx, outs, pub_tx, exp);

    zel_ceq: (ZInsCons(ZConstrainEq(a, b), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrCheckStep(ZIrEvalConstrainEq(ZIrResolveOp(mem, a), ZIrResolveOp(mem, b)), rest, mem, priv_tx, outs, pub_tx, exp);

    zel_cbool: (ZInsCons(ZConstrainBool(v), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrCheckStep(ZIrEvalConstrainBool(ZIrResolveOp(mem, v)), rest, mem, priv_tx, outs, pub_tx, exp);

    zel_cbits: (ZInsCons(ZConstrainBits(v, bits), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrCheckStep(ZIrEvalConstrainBits(ZIrResolveOp(mem, v), bits), rest, mem, priv_tx, outs, pub_tx, exp);

    zel_priv: (ZInsCons(ZPrivateInput(_, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrPrivReadStep(ZIrIntOrErrCtor::ZOkInt(1), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_priv_g: (ZInsCons(ZPrivateInputGuarded(g, _, out), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrPrivReadStep(ZIrResolveOp(mem, g), out, rest, mem, priv_tx, outs, pub_tx, exp);

    zel_impact: (ZInsCons(ZImpact(g, ins), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrImpactStep(ZIrResolveOp(mem, g), ZIrResolveOpList(mem, ins), rest, mem, priv_tx, outs, pub_tx, exp);

    zel_output: (ZInsCons(ZOutput(vals), rest), mem, priv_tx, outs, pub_tx, exp) =>
        ZIrOutputStep(ZIrResolveOpList(mem, vals), rest, mem, priv_tx, outs, pub_tx, exp);
}

#[k::function(total, internal)]
pub fn ZIrFinishEval(
    outputs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    expected_outs: Term<Int>,
) -> Term<ZIrEvalRes> {
    if ZIrIntLen(outputs) != expected_outs {
        ZIrEvalResCtor::ZEvalErr("zkir output count mismatch")
    } else {
        ZIrEvalResCtor::ZEvalOk(outputs, pub_tx)
    }
}

#[k::function(total, internal)]
pub fn ZIrStoreStep(
    val: Term<ZIrIntOrErr>,
    out: Term<string::String>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrStoreStep;
    use ZIrIntOrErrCtor::*;
    use ZIrEvalResCtor::*;

    zss_err: (ZErrInt(msg), _, _, _, _, _, _, _) => ZEvalErr(msg);
    zss_ok: (ZOkInt(v), out, rest, mem, priv_tx, outs, pub_tx, exp) =>
        ZIrExecLoop(rest, map::update(mem, out, v), priv_tx, outs, pub_tx, exp);
}

#[k::function(total, internal)]
pub fn ZIrCheckStep(
    res: Term<ZIrIntOrErr>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrCheckStep;
    use ZIrIntOrErrCtor::*;
    use ZIrEvalResCtor::*;

    zcs_err: (ZErrInt(msg), _, _, _, _, _, _) => ZEvalErr(msg);
    zcs_ok: (ZOkInt(_), rest, mem, priv_tx, outs, pub_tx, exp) =>
        ZIrExecLoop(rest, mem, priv_tx, outs, pub_tx, exp);
}

#[k::function(total, internal)]
pub fn ZIrEvalAdd(a: Term<ZIrIntOrErr>, b: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalAdd;
    use ZIrIntOrErrCtor::*;
    zea_ea: (ZErrInt(m), _) => ZErrInt(m);
    zea_eb: (ZOkInt(_), ZErrInt(m)) => ZErrInt(m);
    zea_ok: (ZOkInt(x), ZOkInt(y)) => ZOkInt(ZIrFrAdd(x, y));
}

#[k::function(total, internal)]
pub fn ZIrEvalMul(a: Term<ZIrIntOrErr>, b: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalMul;
    use ZIrIntOrErrCtor::*;
    zem_ea: (ZErrInt(m), _) => ZErrInt(m);
    zem_eb: (ZOkInt(_), ZErrInt(m)) => ZErrInt(m);
    zem_ok: (ZOkInt(x), ZOkInt(y)) => ZOkInt(ZIrFrMul(x, y));
}

#[k::function(total, internal)]
pub fn ZIrEvalNeg(a: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalNeg;
    use ZIrIntOrErrCtor::*;
    zen_e: ZErrInt(m) => ZErrInt(m);
    zen_ok: ZOkInt(x) => ZOkInt(ZIrFrNeg(x));
}

#[k::function(total, internal)]
pub fn ZIrEvalNot(a: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalNot;
    use ZIrIntOrErrCtor::*;
    zenot_e: ZErrInt(m) => ZErrInt(m);
    zenot_0: ZOkInt(0) => ZOkInt(1);
    zenot_1: ZOkInt(1) => ZOkInt(0);
    #[k::equation(owise)]
    zenot_bad: _ => ZErrInt("expected boolean");
}

#[k::function(total, internal)]
pub fn ZIrBoolToInt(b: Term<Bool>) -> Term<Int> {
    if b { 1 } else { 0 }
}

#[k::function(total, internal)]
pub fn ZIrEvalTestEq(a: Term<ZIrIntOrErr>, b: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalTestEq;
    use ZIrIntOrErrCtor::*;
    zete_ea: (ZErrInt(m), _) => ZErrInt(m);
    zete_eb: (ZOkInt(_), ZErrInt(m)) => ZErrInt(m);
    zete_ok: (ZOkInt(x), ZOkInt(y)) => ZOkInt(ZIrBoolToInt(x == y));
}

#[k::function(total, internal)]
pub fn ZIrEvalCondSelect(
    bit: Term<ZIrIntOrErr>,
    a: Term<ZIrIntOrErr>,
    b: Term<ZIrIntOrErr>,
) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalCondSelect;
    use ZIrIntOrErrCtor::*;
    zecs_eb: (ZErrInt(m), _, _) => ZErrInt(m);
    zecs_ea: (ZOkInt(_), ZErrInt(m), _) => ZErrInt(m);
    zecs_ec: (ZOkInt(_), ZOkInt(_), ZErrInt(m)) => ZErrInt(m);
    zecs_1: (ZOkInt(1), ZOkInt(x), ZOkInt(_)) => ZOkInt(x);
    zecs_0: (ZOkInt(0), ZOkInt(_), ZOkInt(y)) => ZOkInt(y);
    #[k::equation(owise)]
    zecs_bad: (_, _, _) => ZErrInt("expected boolean");
}

#[k::function(total, internal)]
pub fn ZIrEvalLessThan(
    a: Term<ZIrIntOrErr>,
    b: Term<ZIrIntOrErr>,
    bits: Term<Int>,
) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalLessThan;
    use ZIrIntOrErrCtor::*;
    zelt_ea: (ZErrInt(m), _, _) => ZErrInt(m);
    zelt_eb: (ZOkInt(_), ZErrInt(m), _) => ZErrInt(m);
    zelt_ok: (ZOkInt(x), ZOkInt(y), bits) => ZIrEvalLessThanNat(x, y, bits);
}

#[k::function(total, internal)]
pub fn ZIrEvalLessThanNat(x: Term<Int>, y: Term<Int>, bits: Term<Int>) -> Term<ZIrIntOrErr> {
    if bits < 0 || bits >= 255 {
        ZIrIntOrErrCtor::ZErrInt("excessive bit bound")
    } else if x >= ZIrPow2(bits) || y >= ZIrPow2(bits) {
        ZIrIntOrErrCtor::ZErrInt("bit bound failed")
    } else if x < y {
        ZIrIntOrErrCtor::ZOkInt(1)
    } else {
        ZIrIntOrErrCtor::ZOkInt(0)
    }
}

#[k::function(total, internal)]
pub fn ZIrEvalReconstitute(
    d: Term<ZIrIntOrErr>,
    m: Term<ZIrIntOrErr>,
    bits: Term<Int>,
) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalReconstitute;
    use ZIrIntOrErrCtor::*;
    zerc_ed: (ZErrInt(msg), _, _) => ZErrInt(msg);
    zerc_em: (ZOkInt(_), ZErrInt(msg), _) => ZErrInt(msg);
    zerc_ok: (ZOkInt(div), ZOkInt(rem), bits) => ZIrEvalReconstituteNat(div, rem, bits);
}

#[k::function(total, internal)]
pub fn ZIrEvalReconstituteNat(div: Term<Int>, rem: Term<Int>, bits: Term<Int>) -> Term<ZIrIntOrErr> {
    if bits <= 0 || bits > 248 {
        ZIrIntOrErrCtor::ZErrInt("excessive bit count")
    } else if rem >= ZIrPow2(bits) || div >= ZIrPow2(255 - bits) {
        ZIrIntOrErrCtor::ZErrInt("bit bound failed")
    } else if div * ZIrPow2(bits) + rem >= ZIrFrModulus() {
        ZIrIntOrErrCtor::ZErrInt("reconstituted element overflows field")
    } else {
        ZIrIntOrErrCtor::ZOkInt(div * ZIrPow2(bits) + rem)
    }
}

#[k::function(total, internal)]
pub fn ZIrEvalAssert(c: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalAssert;
    use ZIrIntOrErrCtor::*;
    zeas_e: ZErrInt(m) => ZErrInt(m);
    zeas_1: ZOkInt(1) => ZOkInt(1);
    #[k::equation(owise)]
    zeas_fail: _ => ZErrInt("assert failed");
}

#[k::function(total, internal)]
pub fn ZIrEvalConstrainEq(a: Term<ZIrIntOrErr>, b: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalConstrainEq;
    use ZIrIntOrErrCtor::*;
    zece_ea: (ZErrInt(m), _) => ZErrInt(m);
    zece_eb: (ZOkInt(_), ZErrInt(m)) => ZErrInt(m);
    zece_ok: (ZOkInt(x), ZOkInt(y)) => ZIrCheckEqNat(x, y);
}

#[k::function(total, internal)]
pub fn ZIrCheckEqNat(x: Term<Int>, y: Term<Int>) -> Term<ZIrIntOrErr> {
    if x == y {
        ZIrIntOrErrCtor::ZOkInt(1)
    } else {
        ZIrIntOrErrCtor::ZErrInt("constrain_eq failed")
    }
}

#[k::function(total, internal)]
pub fn ZIrEvalConstrainBool(v: Term<ZIrIntOrErr>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalConstrainBool;
    use ZIrIntOrErrCtor::*;
    zecb_e: ZErrInt(m) => ZErrInt(m);
    zecb_0: ZOkInt(0) => ZOkInt(0);
    zecb_1: ZOkInt(1) => ZOkInt(1);
    #[k::equation(owise)]
    zecb_bad: _ => ZErrInt("expected boolean");
}

#[k::function(total, internal)]
pub fn ZIrEvalConstrainBits(v: Term<ZIrIntOrErr>, bits: Term<Int>) -> Term<ZIrIntOrErr>;

k::equations! {
    for ZIrEvalConstrainBits;
    use ZIrIntOrErrCtor::*;
    zecbi_e: (ZErrInt(m), _) => ZErrInt(m);
    zecbi_ok: (ZOkInt(x), bits) => ZIrEvalConstrainBitsNat(x, bits);
}

#[k::function(total, internal)]
pub fn ZIrEvalConstrainBitsNat(x: Term<Int>, bits: Term<Int>) -> Term<ZIrIntOrErr> {
    if bits < 0 || bits >= 255 {
        ZIrIntOrErrCtor::ZErrInt("excessive bit bound")
    } else if x >= ZIrPow2(bits) {
        ZIrIntOrErrCtor::ZErrInt("bit bound failed")
    } else {
        ZIrIntOrErrCtor::ZOkInt(x)
    }
}

#[k::function(total, internal)]
pub fn ZIrDivModStep(
    val: Term<ZIrIntOrErr>,
    bits: Term<Int>,
    oq: Term<string::String>,
    or_: Term<string::String>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrDivModStep;
    use ZIrIntOrErrCtor::*;
    use ZIrEvalResCtor::*;

    zdms_err: (ZErrInt(m), _, _, _, _, _, _, _, _, _) => ZEvalErr(m);
    zdms_ok: (ZOkInt(v), bits, oq, or_, rest, mem, priv_tx, outs, pub_tx, exp) =>
        ZIrDivModNatStep(v, bits, oq, or_, rest, mem, priv_tx, outs, pub_tx, exp);
}

#[k::function(total, assumed = "ZIrPow2(bits) > 0 for 0 <= bits <= 248", internal)]
pub fn ZIrDivModNatStep(
    v: Term<Int>,
    bits: Term<Int>,
    oq: Term<string::String>,
    or_: Term<string::String>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes> {
    if bits < 0 || bits > 248 {
        ZIrEvalResCtor::ZEvalErr("excessive bit count")
    } else {
        ZIrExecLoop(
            rest,
            map::update(
                map::update(mem, oq, int::div_euclid(v, ZIrPow2(bits))),
                or_,
                int::rem_euclid(v, ZIrPow2(bits)),
            ),
            priv_tx,
            outs,
            pub_tx,
            exp,
        )
    }
}

#[k::function(total, internal)]
pub fn ZIrPrivReadStep(
    guard: Term<ZIrIntOrErr>,
    out: Term<string::String>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrPrivReadStep;
    use ZIrIntOrErrCtor::*;
    use ZIrIntListCtor::*;
    use ZIrEvalResCtor::*;

    zprs_err: (ZErrInt(m), _, _, _, _, _, _, _) => ZEvalErr(m);
    zprs_off: (ZOkInt(0), out, rest, mem, priv_tx, outs, pub_tx, exp) =>
        ZIrExecLoop(rest, map::update(mem, out, 0), priv_tx, outs, pub_tx, exp);
    zprs_on_empty: (ZOkInt(1), _, _, _, ZIntNil(), _, _, _) =>
        ZEvalErr("private transcript underflow");
    zprs_on_ok: (ZOkInt(1), out, rest, mem, ZIntCons(v, vt), outs, pub_tx, exp) =>
        ZIrPrivBindStep(v, out, rest, mem, vt, outs, pub_tx, exp);
    #[k::equation(owise)]
    zprs_bad_guard: (_, _, _, _, _, _, _, _) => ZEvalErr("expected boolean guard");
}

#[k::function(total, internal)]
pub fn ZIrPrivBindStep(
    v: Term<Int>,
    out: Term<string::String>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    vt: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes> {
    if v < 0 || v >= ZIrFrModulus() {
        ZIrEvalResCtor::ZEvalErr("private input out of field range")
    } else {
        ZIrExecLoop(rest, map::update(mem, out, v), vt, outs, pub_tx, exp)
    }
}

#[k::function(total, internal)]
pub fn ZIrImpactStep(
    guard: Term<ZIrIntOrErr>,
    vals: Term<ZIrIntsOrErr>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrImpactStep;
    use ZIrIntOrErrCtor::*;
    use ZIrIntsOrErrCtor::*;
    use ZIrEvalResCtor::*;

    zims_eg: (ZErrInt(m), _, _, _, _, _, _, _) => ZEvalErr(m);
    zims_off: (ZOkInt(0), _, rest, mem, priv_tx, outs, pub_tx, exp) =>
        ZIrExecLoop(rest, mem, priv_tx, outs, pub_tx, exp);
    zims_ev: (ZOkInt(1), ZErrInts(m), _, _, _, _, _, _) => ZEvalErr(m);
    zims_on: (ZOkInt(1), ZOkInts(vs), rest, mem, priv_tx, outs, pub_tx, exp) =>
        ZIrExecLoop(rest, mem, priv_tx, outs, ZIrIntAppend(pub_tx, vs), exp);
    #[k::equation(owise)]
    zims_bad: (_, _, _, _, _, _, _, _) => ZEvalErr("expected boolean guard");
}

#[k::function(total, internal)]
pub fn ZIrOutputStep(
    vals: Term<ZIrIntsOrErr>,
    rest: Term<ZIrInstrList>,
    mem: Term<Map<string::String, Int>>,
    priv_tx: Term<ZIrIntList>,
    outs: Term<ZIrIntList>,
    pub_tx: Term<ZIrIntList>,
    exp: Term<Int>,
) -> Term<ZIrEvalRes>;

k::equations! {
    for ZIrOutputStep;
    use ZIrIntsOrErrCtor::*;
    use ZIrEvalResCtor::*;

    zos_err: (ZErrInts(m), _, _, _, _, _, _) => ZEvalErr(m);
    zos_ok: (ZOkInts(vs), rest, mem, priv_tx, outs, pub_tx, exp) =>
        ZIrExecLoop(rest, mem, priv_tx, ZIrIntAppend(outs, vs), pub_tx, exp);
}
