//! Compact ↔ ZKIR v3.1 wire layout, structured wire values (`WVal`),
//! `Fr` encoding/decoding, and SSA lowering state helpers.

use k::builtin::string::String;
use k::builtin::{Bool, Int, int};
use k::{KResult, Term};

use compact_krs::semantics::decls_env::{
    DeclTable, DeclTableCtor, LookupWitness, OptWitness, OptWitnessCtor, ParamSigList,
    ParamSigListCtor,
};
use compact_krs::semantics::exec::{ValEnv, ValEnvCtor, WitnessQueue, WitnessQueueCtor};
use compact_krs::semantics::type_res::ResolveValueType;
use compact_krs::semantics::values::{
    CFieldTyList, CFieldTyListCtor, CFieldValList, CFieldValListCtor, CIntList, CIntListCtor,
    CType, CTypeCtor, CTypeList, CTypeListCtor, CVal, CValCtor, CValList, CValListCtor, FrMod,
    NameListLen, PeelNewType, Pow2, TypeOrErr, TypeOrErrCtor, ValOrErr, ValOrErrCtor,
};
use zkir_krs::ir::{
    ZIrInputCtor, ZIrInputList, ZIrInputListCtor, ZIrInstr, ZIrInstrCtor, ZIrInstrList,
    ZIrInstrListCtor, ZIrIntAppend, ZIrIntList, ZIrIntListCtor, ZIrIntsOrErr, ZIrIntsOrErrCtor,
    ZIrOp, ZIrOpAppend, ZIrOpCtor, ZIrOpList, ZIrOpListCtor, ZIrTypeCtor,
};

// ============================================================================
// Structured wire values (`WVal`) & SSA lowering state (`LState`)
// ============================================================================

k::sorts! {
    WVal: KResult;
    WValList: KResult;
    WFieldList: KResult;
    LState: KResult;
    WirePair: KResult;
    WValRes: KResult;
    WValListRes: KResult;
    WFieldListRes: KResult;
    OpRes: KResult;
    OpPairRes: KResult;
    OpListRes: KResult;
    InputBindRes: KResult;
    DecodeRes: KResult;
    DecodeListRes: KResult;
    DecodeFieldRes: KResult;
    LEnv: KResult;
    OptWBinding: KResult;
}

#[k::constructors(sort = WVal, result = k::KResult, internal)]
pub enum WValCtor {
    #[k::syntax("#wAtom ( {op} )")]
    WAtom { op: ZIrOp },
    #[k::syntax("#wBytes ( {len} , {limbs} )")]
    WBytes { len: Int, limbs: ZIrOpList },
    #[k::syntax("#wTuple ( {elems} )")]
    WTuple { elems: WValList },
    #[k::syntax("#wStruct ( {fields} )")]
    WStruct { fields: WFieldList },
}

#[k::constructors(sort = WValList, result = k::KResult, internal)]
pub enum WValListCtor {
    #[k::syntax("#wNil")]
    WNil(),
    #[k::syntax("#wCons ( {head} , {tail} )")]
    WCons { head: WVal, tail: WValList },
}

#[k::constructors(sort = WFieldList, result = k::KResult, internal)]
pub enum WFieldListCtor {
    #[k::syntax("#wfNil")]
    WfNil(),
    #[k::syntax("#wfCons ( {name} , {val} , {tail} )")]
    WfCons { name: String, val: WVal, tail: WFieldList },
}

/// SSA emission state: fresh variable counter and instructions in reverse order.
#[k::constructors(sort = LState, result = k::KResult, internal)]
pub enum LStateCtor {
    #[k::syntax("#lState ( {next_id} , {rev_instrs} )")]
    LState { next_id: Int, rev_instrs: ZIrInstrList },
}

#[k::constructors(sort = WirePair, result = k::KResult, internal)]
pub enum WirePairCtor {
    #[k::syntax("#wPair ( {val} , {ty} )")]
    WPair { val: WVal, ty: CType },
}

#[k::constructors(sort = WValRes, result = k::KResult, internal)]
pub enum WValResCtor {
    #[k::syntax("#wvOk ( {val} , {ty} , {st} )")]
    WvOk { val: WVal, ty: CType, st: LState },
    #[k::syntax("#wvErr ( {msg} )")]
    WvErr { msg: String },
}

#[k::constructors(sort = WValListRes, result = k::KResult, internal)]
pub enum WValListResCtor {
    #[k::syntax("#wvlOk ( {vals} , {tys} , {st} )")]
    WvlOk { vals: WValList, tys: CTypeList, st: LState },
    #[k::syntax("#wvlErr ( {msg} )")]
    WvlErr { msg: String },
}

#[k::constructors(sort = WFieldListRes, result = k::KResult, internal)]
pub enum WFieldListResCtor {
    #[k::syntax("#wflOk ( {fields} , {pos} , {st} )")]
    WflOk { fields: WFieldList, pos: Int, st: LState },
    #[k::syntax("#wflErr ( {msg} )")]
    WflErr { msg: String },
}

#[k::constructors(sort = OpRes, result = k::KResult, internal)]
pub enum OpResCtor {
    #[k::syntax("#opOk ( {op} , {st} )")]
    OpOk { op: ZIrOp, st: LState },
    #[k::syntax("#opErr ( {msg} )")]
    OpErr { msg: String },
}

#[k::constructors(sort = OpPairRes, result = k::KResult, internal)]
pub enum OpPairResCtor {
    #[k::syntax("#oppOk ( {a} , {b} , {st} )")]
    OppOk { a: ZIrOp, b: ZIrOp, st: LState },
    #[k::syntax("#oppErr ( {msg} )")]
    OppErr { msg: String },
}

#[k::constructors(sort = OpListRes, result = k::KResult, internal)]
pub enum OpListResCtor {
    #[k::syntax("#oplOk ( {ops} , {st} )")]
    OplOk { ops: ZIrOpList, st: LState },
    #[k::syntax("#oplErr ( {msg} )")]
    OplErr { msg: String },
}

#[k::constructors(sort = InputBindRes, result = k::KResult, internal)]
pub enum InputBindResCtor {
    #[k::syntax("#inBind ( {val} , {inputs} , {st} )")]
    InBind { val: WVal, inputs: ZIrInputList, st: LState },
}

#[k::constructors(sort = DecodeRes, result = k::KResult, internal)]
pub enum DecodeResCtor {
    #[k::syntax("#decOk ( {val} , {rest} )")]
    DecOk { val: CVal, rest: ZIrIntList },
    #[k::syntax("#decErr ( {msg} )")]
    DecErr { msg: String },
}

#[k::constructors(sort = DecodeListRes, result = k::KResult, internal)]
pub enum DecodeListResCtor {
    #[k::syntax("#declOk ( {vals} , {rest} )")]
    DeclOk { vals: CValList, rest: ZIrIntList },
    #[k::syntax("#declErr ( {msg} )")]
    DeclErr { msg: String },
}

#[k::constructors(sort = DecodeFieldRes, result = k::KResult, internal)]
pub enum DecodeFieldResCtor {
    #[k::syntax("#decfOk ( {fields} , {rest} )")]
    DecfOk { fields: CFieldValList, rest: ZIrIntList },
    #[k::syntax("#decfErr ( {msg} )")]
    DecfErr { msg: String },
}

#[k::constructors(sort = LEnv, result = k::KResult, internal)]
pub enum LEnvCtor {
    #[k::syntax("#lenvNil")]
    LEnvNil(),
    #[k::syntax("#lenvCons ( {name} , {val} , {ty} , {tail} )")]
    LEnvCons { name: String, val: WVal, ty: CType, tail: LEnv },
}

#[k::constructors(sort = OptWBinding, result = k::KResult, internal)]
pub enum OptWBindingCtor {
    #[k::syntax("#noWBind")]
    NoWBind(),
    #[k::syntax("#someWBind ( {val} , {ty} )")]
    SomeWBind { val: WVal, ty: CType },
}

// ============================================================================
// Environment & list helpers
// ============================================================================

#[k::function(total, internal)]
pub fn LookupLEnv(name: Term<String>, env: Term<LEnv>) -> Term<OptWBinding>;

k::equations! {
    for LookupLEnv;
    use LEnvCtor::*;
    use OptWBindingCtor::*;
    lle_nil: (_, LEnvNil()) => NoWBind();
    lle_cons: (n, LEnvCons(k, w, ty, t)) => LookupLEnvStep(n, k, w, ty, t);
}

#[k::function(total, internal)]
pub fn LookupLEnvStep(
    n: Term<String>,
    k: Term<String>,
    w: Term<WVal>,
    ty: Term<CType>,
    t: Term<LEnv>,
) -> Term<OptWBinding> {
    if n.eq::<String>(k) {
        OptWBindingCtor::SomeWBind(w, ty)
    } else {
        LookupLEnv(n, t)
    }
}

#[k::function(total, internal)]
pub fn UpdateLEnv(name: Term<String>, val: Term<WVal>, env: Term<LEnv>) -> Term<LEnv>;

k::equations! {
    for UpdateLEnv;
    use LEnvCtor::*;
    ule_nil: (_, _, LEnvNil()) => LEnvNil();
    ule_cons: (n, nw, LEnvCons(k, ow, ty, t)) => UpdateLEnvStep(n, nw, k, ow, ty, t);
}

#[k::function(total, internal)]
pub fn UpdateLEnvStep(
    n: Term<String>,
    nw: Term<WVal>,
    k: Term<String>,
    ow: Term<WVal>,
    ty: Term<CType>,
    t: Term<LEnv>,
) -> Term<LEnv> {
    if n.eq::<String>(k) {
        LEnvCtor::LEnvCons(k, nw, ty, t)
    } else {
        LEnvCtor::LEnvCons(k, ow, ty, UpdateLEnv(n, nw, t))
    }
}

#[k::function(total, internal)]
pub fn WValListLen(ws: Term<WValList>) -> Term<Int>;

k::equations! {
    for WValListLen;
    use WValListCtor::*;
    wll_nil: WNil() => 0;
    wll_cons: WCons(_, t) => 1 + WValListLen(t);
}

#[k::function(total, internal)]
pub fn WValListAppend(a: Term<WValList>, b: Term<WValList>) -> Term<WValList>;

k::equations! {
    for WValListAppend;
    use WValListCtor::*;
    wla_nil: (WNil(), b) => b;
    wla_cons: (WCons(h, t), b) => WCons(h, WValListAppend(t, b));
}

#[k::function(total, internal)]
pub fn WValListDrop(xs: Term<WValList>, n: Term<Int>) -> Term<WValList>;

k::equations! {
    for WValListDrop;
    use WValListCtor::*;
    #[k::requires(n <= 0)]
    wld_zero: (xs, n) => xs;
    wld_nil: (WNil(), _) => WNil();
    #[k::requires(n > 0)]
    wld_cons: (WCons(_, t), n) => WValListDrop(t, n - 1);
}

#[k::function(total, internal)]
pub fn WValListTake(xs: Term<WValList>, n: Term<Int>) -> Term<WValList>;

k::equations! {
    for WValListTake;
    use WValListCtor::*;
    #[k::requires(n <= 0)]
    wlt_zero: (_, n) => WNil();
    wlt_nil: (WNil(), _) => WNil();
    #[k::requires(n > 0)]
    wlt_cons: (WCons(h, t), n) => WCons(h, WValListTake(t, n - 1));
}

#[k::function(total, internal)]
pub fn WValListSlice(xs: Term<WValList>, start: Term<Int>, len: Term<Int>) -> Term<WValList> {
    WValListTake(WValListDrop(xs, start), len)
}

#[k::function(total, internal)]
pub fn RepeatWVal(n: Term<Int>, w: Term<WVal>) -> Term<WValList> {
    if n <= 0 {
        WValListCtor::WNil()
    } else {
        WValListCtor::WCons(w, RepeatWVal(n - 1, w))
    }
}

#[k::function(total, internal)]
pub fn WFieldLookup(name: Term<String>, fs: Term<WFieldList>) -> Term<WVal>;

k::equations! {
    for WFieldLookup;
    use WFieldListCtor::*;
    wfl_nil: (_, WfNil()) => WValCtor::WAtom(ZIrOpCtor::ZOpImm(0));
    wfl_cons: (n, WfCons(k, w, t)) => WFieldLookupStep(n, k, w, t);
}

#[k::function(total, internal)]
pub fn WFieldLookupStep(
    n: Term<String>,
    k: Term<String>,
    w: Term<WVal>,
    t: Term<WFieldList>,
) -> Term<WVal> {
    if n.eq::<String>(k) {
        w
    } else {
        WFieldLookup(n, t)
    }
}

#[k::function(total, internal)]
pub fn WFieldSet(name: Term<String>, val: Term<WVal>, fs: Term<WFieldList>) -> Term<WFieldList>;

k::equations! {
    for WFieldSet;
    use WFieldListCtor::*;
    wfs_nil: (n, w, WfNil()) => WfCons(n, w, WfNil());
    wfs_cons: (n, nw, WfCons(k, ow, t)) => WFieldSetStep(n, nw, k, ow, t);
}

#[k::function(total, internal)]
pub fn WFieldSetStep(
    n: Term<String>,
    nw: Term<WVal>,
    k: Term<String>,
    ow: Term<WVal>,
    t: Term<WFieldList>,
) -> Term<WFieldList> {
    if n.eq::<String>(k) {
        WFieldListCtor::WfCons(k, nw, t)
    } else {
        WFieldListCtor::WfCons(k, ow, WFieldSet(n, nw, t))
    }
}

#[k::function(total, internal)]
pub fn ReverseZIrInstrs(xs: Term<ZIrInstrList>, acc: Term<ZIrInstrList>) -> Term<ZIrInstrList>;

k::equations! {
    for ReverseZIrInstrs;
    use ZIrInstrListCtor::*;
    rzi_nil: (ZInsNil(), acc) => acc;
    rzi_cons: (ZInsCons(h, t), acc) => ReverseZIrInstrs(t, ZInsCons(h, acc));
}

#[k::function(total, internal)]
pub fn ReverseZIrOps(xs: Term<ZIrOpList>, acc: Term<ZIrOpList>) -> Term<ZIrOpList>;

k::equations! {
    for ReverseZIrOps;
    use ZIrOpListCtor::*;
    rzo_nil: (ZOpNil(), acc) => acc;
    rzo_cons: (ZOpCons(h, t), acc) => ReverseZIrOps(t, ZOpCons(h, acc));
}

#[k::function(total, internal)]
pub fn AppendZIrInputs(a: Term<ZIrInputList>, b: Term<ZIrInputList>) -> Term<ZIrInputList>;

k::equations! {
    for AppendZIrInputs;
    use ZIrInputListCtor::*;
    azin_nil: (ZInNil(), b) => b;
    azin_cons: (ZInCons(h, t), b) => ZInCons(h, AppendZIrInputs(t, b));
}

// ============================================================================
// Bit-width, flattening, and default WVal
// ============================================================================

/// Minimum bit-width `k >= 0` such that `v < 2^k` (e.g. `0 -> 0`, `1 -> 1`, `255 -> 8`, `256 -> 9`).
#[k::function(total, internal)]
pub fn BitWidthOf(v: Term<Int>) -> Term<Int> {
    if v <= 0 {
        0
    } else {
        1 + BitWidthOf(int::div_euclid(v, 2))
    }
}

#[k::function(total, internal)]
pub fn MaxInt2(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    if a >= b { a } else { b }
}

/// Number of ZKIR `Native` wires representing a Compact type.
#[k::function(total, internal)]
pub fn WireCount(ty: Term<CType>) -> Term<Int> {
    WireCountUnderlying(PeelNewType(ty))
}

#[k::function(total, internal)]
pub fn WireCountUnderlying(ty: Term<CType>) -> Term<Int>;

k::equations! {
    for WireCountUnderlying;
    use CTypeCtor::*;
    wc_field: TField() => 1;
    wc_bool: TBool() => 1;
    wc_uint: TUint(_) => 1;
    wc_enum: TEnum(_, _) => 1;
    wc_opaque: TOpaque(_) => 1;
    wc_bytes: TBytes(n) => BytesWireCount(n);
    wc_vec: TVector(n, e) => n * WireCount(e);
    wc_tup: TTuple(ts) => WireCountList(ts);
    wc_struct: TStruct(_, fs) => WireCountFields(fs);
    #[k::equation(owise)]
    wc_other: _ => 0;
}

#[k::function(total, internal)]
pub fn BytesWireCount(n: Term<Int>) -> Term<Int> {
    if n <= 0 {
        0
    } else {
        int::div_euclid(n + 30, 31)
    }
}

#[k::function(total, internal)]
pub fn WireCountList(ts: Term<CTypeList>) -> Term<Int>;

k::equations! {
    for WireCountList;
    use CTypeListCtor::*;
    wcl_nil: TyNil() => 0;
    wcl_cons: TyCons(h, t) => WireCount(h) + WireCountList(t);
}

#[k::function(total, internal)]
pub fn WireCountFields(fs: Term<CFieldTyList>) -> Term<Int>;

k::equations! {
    for WireCountFields;
    use CFieldTyListCtor::*;
    wcf_nil: FtNil() => 0;
    wcf_cons: FtCons(_, ty, t) => WireCount(ty) + WireCountFields(t);
}

/// Flatten a structured `WVal` into its canonical ZKIR operand list.
#[k::function(total, internal)]
pub fn FlattenWVal(w: Term<WVal>) -> Term<ZIrOpList>;

k::equations! {
    for FlattenWVal;
    use WValCtor::*;
    use ZIrOpListCtor::*;
    fw_atom: WAtom(op) => ZOpCons(op, ZOpNil());
    fw_bytes: WBytes(_, limbs) => limbs;
    fw_tup: WTuple(es) => FlattenWValList(es);
    fw_struct: WStruct(fs) => FlattenWFieldList(fs);
}

#[k::function(total, internal)]
pub fn FlattenWValList(ws: Term<WValList>) -> Term<ZIrOpList>;

k::equations! {
    for FlattenWValList;
    use WValListCtor::*;
    use ZIrOpListCtor::*;
    fwl_nil: WNil() => ZOpNil();
    fwl_cons: WCons(h, t) => ZIrOpAppend(FlattenWVal(h), FlattenWValList(t));
}

#[k::function(total, internal)]
pub fn FlattenWFieldList(fs: Term<WFieldList>) -> Term<ZIrOpList>;

k::equations! {
    for FlattenWFieldList;
    use WFieldListCtor::*;
    use ZIrOpListCtor::*;
    fwf_nil: WfNil() => ZOpNil();
    fwf_cons: WfCons(_, w, t) => ZIrOpAppend(FlattenWVal(w), FlattenWFieldList(t));
}

#[k::function(total, internal)]
pub fn RepeatZeroOps(n: Term<Int>) -> Term<ZIrOpList> {
    if n <= 0 {
        ZIrOpListCtor::ZOpNil()
    } else {
        ZIrOpListCtor::ZOpCons(ZIrOpCtor::ZOpImm(0), RepeatZeroOps(n - 1))
    }
}

/// Default zero-initialized `WVal` for a Compact type.
#[k::function(total, internal)]
pub fn DefaultWVal(ty: Term<CType>) -> Term<WVal> {
    DefaultWValUnderlying(PeelNewType(ty))
}

#[k::function(total, internal)]
pub fn DefaultWValUnderlying(ty: Term<CType>) -> Term<WVal>;

k::equations! {
    for DefaultWValUnderlying;
    use CTypeCtor::*;
    use WValCtor::*;
    use ZIrOpCtor::*;
    dw_field: TField() => WAtom(ZOpImm(0));
    dw_bool: TBool() => WAtom(ZOpImm(0));
    dw_uint: TUint(_) => WAtom(ZOpImm(0));
    dw_enum: TEnum(_, _) => WAtom(ZOpImm(0));
    dw_opaque: TOpaque(_) => WAtom(ZOpImm(0));
    dw_bytes: TBytes(n) => WBytes(n, RepeatZeroOps(BytesWireCount(n)));
    dw_vec: TVector(n, e) => WTuple(RepeatWVal(n, DefaultWVal(e)));
    dw_tup: TTuple(ts) => WTuple(DefaultWValList(ts));
    dw_struct: TStruct(_, fs) => WStruct(DefaultWFieldList(fs));
    #[k::equation(owise)]
    dw_other: _ => WTuple(WValListCtor::WNil());
}

#[k::function(total, internal)]
pub fn DefaultWValList(ts: Term<CTypeList>) -> Term<WValList>;

k::equations! {
    for DefaultWValList;
    use CTypeListCtor::*;
    use WValListCtor::*;
    dwl_nil: TyNil() => WNil();
    dwl_cons: TyCons(h, t) => WCons(DefaultWVal(h), DefaultWValList(t));
}

#[k::function(total, internal)]
pub fn DefaultWFieldList(fs: Term<CFieldTyList>) -> Term<WFieldList>;

k::equations! {
    for DefaultWFieldList;
    use CFieldTyListCtor::*;
    use WFieldListCtor::*;
    dwf_nil: FtNil() => WfNil();
    dwf_cons: FtCons(n, ty, t) => WfCons(n, DefaultWVal(ty), DefaultWFieldList(t));
}

// ============================================================================
// SSA Emission Primitives (O(1) cons onto `rev_instrs`)
// ============================================================================

#[k::function(total, internal)]
pub fn FreshVarName(id: Term<Int>) -> Term<String> {
    "%v_" + k::builtin::string::from_int(id)
}

#[k::function(total, internal)]
pub fn PushInstr(ins: Term<ZIrInstr>, st: Term<LState>) -> Term<LState>;

k::equations! {
    for PushInstr;
    use LStateCtor::*;
    use ZIrInstrListCtor::*;
    pi_ok: (ins, LState(id, rev)) => LState(id, ZInsCons(ins, rev));
}

#[k::function(total, internal)]
pub fn EmitAdd(a: Term<ZIrOp>, b: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for EmitAdd;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpResCtor::*;
    ea_go: (a, b, LState(id, rev)) =>
        OpOk(ZOpVar(FreshVarName(id)), LState(id + 1, ZInsCons(ZAdd(a, b, FreshVarName(id)), rev)));
}

#[k::function(total, internal)]
pub fn EmitMul(a: Term<ZIrOp>, b: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for EmitMul;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpResCtor::*;
    em_go: (a, b, LState(id, rev)) =>
        OpOk(ZOpVar(FreshVarName(id)), LState(id + 1, ZInsCons(ZMul(a, b, FreshVarName(id)), rev)));
}

#[k::function(total, internal)]
pub fn EmitNeg(a: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for EmitNeg;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpResCtor::*;
    eneg_go: (a, LState(id, rev)) =>
        OpOk(ZOpVar(FreshVarName(id)), LState(id + 1, ZInsCons(ZNeg(a, FreshVarName(id)), rev)));
}

#[k::function(total, internal)]
pub fn EmitNot(a: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for EmitNot;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpResCtor::*;
    enot_go: (a, LState(id, rev)) =>
        OpOk(ZOpVar(FreshVarName(id)), LState(id + 1, ZInsCons(ZNot(a, FreshVarName(id)), rev)));
}

#[k::function(total, internal)]
pub fn EmitTestEq(a: Term<ZIrOp>, b: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for EmitTestEq;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpResCtor::*;
    eteq_go: (a, b, LState(id, rev)) =>
        OpOk(ZOpVar(FreshVarName(id)), LState(id + 1, ZInsCons(ZTestEq(a, b, FreshVarName(id)), rev)));
}

#[k::function(total, internal)]
pub fn EmitCondSelect(
    bit: Term<ZIrOp>,
    a: Term<ZIrOp>,
    b: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<OpRes>;

k::equations! {
    for EmitCondSelect;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpResCtor::*;
    ecs_1: (ZOpImm(1), a, _, st) => OpOk(a, st);
    ecs_0: (ZOpImm(0), _, b, st) => OpOk(b, st);
    #[k::equation(owise)]
    ecs_go: (bit, a, b, LState(id, rev)) =>
        OpOk(
            ZOpVar(FreshVarName(id)),
            LState(id + 1, ZInsCons(ZCondSelect(bit, a, b, FreshVarName(id)), rev)),
        );
}

#[k::function(total, internal)]
pub fn EmitLessThan(
    a: Term<ZIrOp>,
    b: Term<ZIrOp>,
    bits: Term<Int>,
    st: Term<LState>,
) -> Term<OpRes>;

k::equations! {
    for EmitLessThan;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpResCtor::*;
    elt_go: (a, b, bits, LState(id, rev)) =>
        OpOk(
            ZOpVar(FreshVarName(id)),
            LState(id + 1, ZInsCons(ZLessThan(a, b, bits, FreshVarName(id)), rev)),
        );
}

#[k::function(total, internal)]
pub fn EmitDivModPow2(val: Term<ZIrOp>, bits: Term<Int>, st: Term<LState>) -> Term<OpPairRes>;

k::equations! {
    for EmitDivModPow2;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use OpPairResCtor::*;
    edm_go: (val, bits, LState(id, rev)) =>
        OppOk(
            ZOpVar(FreshVarName(id)),
            ZOpVar(FreshVarName(id + 1)),
            LState(
                id + 2,
                ZInsCons(ZDivModPow2(val, bits, FreshVarName(id), FreshVarName(id + 1)), rev),
            ),
        );
}

#[k::function(total, internal)]
pub fn EmitPrivateInputGuarded(guard: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for EmitPrivateInputGuarded;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    use ZIrInstrListCtor::*;
    use ZIrTypeCtor::*;
    use OpResCtor::*;
    epig_one: (ZOpImm(1), LState(id, rev)) =>
        OpOk(
            ZOpVar(FreshVarName(id)),
            LState(id + 1, ZInsCons(ZPrivateInput(ZTyNative(), FreshVarName(id)), rev)),
        );
    #[k::equation(owise)]
    epig_go: (g, LState(id, rev)) =>
        OpOk(
            ZOpVar(FreshVarName(id)),
            LState(id + 1, ZInsCons(ZPrivateInputGuarded(g, ZTyNative(), FreshVarName(id)), rev)),
        );
}

// ============================================================================
// Guard & constraint helpers
// ============================================================================

#[k::function(total, internal)]
pub fn GuardAnd(g1: Term<ZIrOp>, g2: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for GuardAnd;
    use ZIrOpCtor::*;
    use OpResCtor::*;
    ga_1l: (ZOpImm(1), g2, st) => OpOk(g2, st);
    ga_0l: (ZOpImm(0), _, st) => OpOk(ZOpImm(0), st);
    #[k::equation(owise)]
    ga_other: (g1, g2, st) => GuardAndRight(g1, g2, st);
}

#[k::function(total, internal)]
pub fn GuardAndRight(g1: Term<ZIrOp>, g2: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for GuardAndRight;
    use ZIrOpCtor::*;
    use OpResCtor::*;
    gar_1r: (g1, ZOpImm(1), st) => OpOk(g1, st);
    gar_0r: (_, ZOpImm(0), st) => OpOk(ZOpImm(0), st);
    #[k::equation(owise)]
    gar_mul: (g1, g2, st) => EmitMul(g1, g2, st);
}

#[k::function(total, internal)]
pub fn GuardNot(g: Term<ZIrOp>, st: Term<LState>) -> Term<OpRes>;

k::equations! {
    for GuardNot;
    use ZIrOpCtor::*;
    use OpResCtor::*;
    gn_1: (ZOpImm(1), st) => OpOk(ZOpImm(0), st);
    gn_0: (ZOpImm(0), st) => OpOk(ZOpImm(1), st);
    #[k::equation(owise)]
    gn_not: (g, st) => EmitNot(g, st);
}

#[k::function(total, internal)]
pub fn EmitGuardedAssert(guard: Term<ZIrOp>, cond: Term<ZIrOp>, st: Term<LState>) -> Term<LState>;

k::equations! {
    for EmitGuardedAssert;
    use ZIrOpCtor::*;
    use ZIrInstrCtor::*;
    ega_0: (ZOpImm(0), _, st) => st;
    ega_1: (ZOpImm(1), cond, st) => PushInstr(ZAssert(cond), st);
    #[k::equation(owise)]
    ega_g: (guard, cond, st) => EmitGuardedAssertSelected(EmitCondSelect(guard, cond, ZOpImm(1), st));
}

#[k::function(total, internal)]
pub fn EmitGuardedAssertSelected(res: Term<OpRes>) -> Term<LState>;

k::equations! {
    for EmitGuardedAssertSelected;
    use OpResCtor::*;
    use ZIrInstrCtor::*;
    egas_ok: OpOk(c, st) => PushInstr(ZAssert(c), st);
    egas_err: OpErr(_) => LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil());
}

/// Range-check `0 <= op <= max_val` under path guard `guard`.
#[k::function(total, internal)]
pub fn EmitGuardedRangeCheck(
    guard: Term<ZIrOp>,
    op: Term<ZIrOp>,
    max_val: Term<Int>,
    st: Term<LState>,
) -> Term<LState>;

k::equations! {
    for EmitGuardedRangeCheck;
    use ZIrOpCtor::*;
    egrc_0: (ZOpImm(0), _, _, st) => st;
    egrc_1: (ZOpImm(1), op, max_val, st) => EmitRangeCheckActive(op, max_val, st);
    #[k::equation(owise)]
    egrc_g: (g, op, max_val, st) =>
        EmitRangeCheckSelected(EmitCondSelect(g, op, ZOpImm(0), st), max_val);
}

#[k::function(total, internal)]
pub fn EmitRangeCheckSelected(res: Term<OpRes>, max_val: Term<Int>) -> Term<LState>;

k::equations! {
    for EmitRangeCheckSelected;
    use OpResCtor::*;
    ercs_ok: (OpOk(v, st), m) => EmitRangeCheckActive(v, m, st);
    ercs_err: (OpErr(_), _) => LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil());
}

#[k::function(total, internal)]
pub fn EmitRangeCheckActive(op: Term<ZIrOp>, max_val: Term<Int>, st: Term<LState>) -> Term<LState> {
    if max_val <= 0 {
        PushInstr(ZIrInstrCtor::ZConstrainEq(op, ZIrOpCtor::ZOpImm(0)), st)
    } else {
        EmitRangeCheckPos(op, max_val, BitWidthOf(max_val), st)
    }
}

#[k::function(total, internal)]
pub fn EmitRangeCheckPos(
    op: Term<ZIrOp>,
    max_val: Term<Int>,
    bw: Term<Int>,
    st: Term<LState>,
) -> Term<LState> {
    if max_val == Pow2(bw) - 1 {
        PushInstr(ZIrInstrCtor::ZConstrainBits(op, bw), st)
    } else {
        EmitRangeCheckTight(
            EmitLessThan(
                ZIrOpCtor::ZOpImm(max_val),
                op,
                bw,
                PushInstr(ZIrInstrCtor::ZConstrainBits(op, bw), st),
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn EmitRangeCheckTight(lt_res: Term<OpRes>) -> Term<LState>;

k::equations! {
    for EmitRangeCheckTight;
    use OpResCtor::*;
    erct_ok: OpOk(too_big, st) => EmitRangeCheckNotTooBig(EmitNot(too_big, st));
    erct_err: OpErr(_) => LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil());
}

#[k::function(total, internal)]
pub fn EmitRangeCheckNotTooBig(not_res: Term<OpRes>) -> Term<LState>;

k::equations! {
    for EmitRangeCheckNotTooBig;
    use OpResCtor::*;
    use ZIrInstrCtor::*;
    ercnt_ok: OpOk(ok_bit, st) => PushInstr(ZAssert(ok_bit), st);
    ercnt_err: OpErr(_) => LStateCtor::LState(0, ZIrInstrListCtor::ZInsNil());
}

// ============================================================================
// Wire-by-wire CondSelect & Equality on WVal
// ============================================================================

#[k::function(total, internal)]
pub fn CondSelectWVal(
    bit: Term<ZIrOp>,
    wt: Term<WVal>,
    we: Term<WVal>,
    ty: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for CondSelectWVal;
    use ZIrOpCtor::*;
    use WValCtor::*;
    use WValResCtor::*;

    csw_1: (ZOpImm(1), wt, _, ty, st) => WvOk(wt, ty, st);
    csw_0: (ZOpImm(0), _, we, ty, st) => WvOk(we, ty, st);
    #[k::equation(owise)]
    csw_dyn: (bit, wt, we, ty, st) => CondSelectWValDyn(bit, wt, we, ty, st);
}

#[k::function(total, internal)]
pub fn CondSelectWValDyn(
    bit: Term<ZIrOp>,
    wt: Term<WVal>,
    we: Term<WVal>,
    ty: Term<CType>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for CondSelectWValDyn;
    use WValCtor::*;
    use WValResCtor::*;

    cswd_atom: (bit, WAtom(a), WAtom(b), ty, st) =>
        WrapOpAsWAtom(EmitCondSelect(bit, a, b, st), ty);
    cswd_bytes: (bit, WBytes(n, la), WBytes(_, lb), ty, st) =>
        WrapOpListAsWBytes(CondSelectOpList(bit, la, lb, st), n, ty);
    cswd_tup: (bit, WTuple(ea), WTuple(eb), ty, st) =>
        WrapWValListAsWTuple(CondSelectWValList(bit, ea, eb, st), ty);
    cswd_struct: (bit, WStruct(fa), WStruct(fb), ty, st) =>
        WrapWFieldListAsWStruct(CondSelectWFieldList(bit, fa, fb, st), ty);
    #[k::equation(owise)]
    cswd_err: (_, _, _, _, _) => WvErr("cond_select shape mismatch");
}

#[k::function(total, internal)]
pub fn WrapOpAsWAtom(res: Term<OpRes>, ty: Term<CType>) -> Term<WValRes>;

k::equations! {
    for WrapOpAsWAtom;
    use OpResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    woaw_err: (OpErr(m), _) => WvErr(m);
    woaw_ok: (OpOk(op, st), ty) => WvOk(WAtom(op), ty, st);
}

#[k::function(total, internal)]
pub fn WrapOpListAsWBytes(res: Term<OpListRes>, n: Term<Int>, ty: Term<CType>) -> Term<WValRes>;

k::equations! {
    for WrapOpListAsWBytes;
    use OpListResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    wolb_err: (OplErr(m), _, _) => WvErr(m);
    wolb_ok: (OplOk(ops, st), n, ty) => WvOk(WBytes(n, ops), ty, st);
}

#[k::function(total, internal)]
pub fn WrapWValListAsWTuple(res: Term<WValListRes>, ty: Term<CType>) -> Term<WValRes>;

k::equations! {
    for WrapWValListAsWTuple;
    use WValListResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    wwlt_err: (WvlErr(m), _) => WvErr(m);
    wwlt_ok: (WvlOk(ws, _, st), ty) => WvOk(WTuple(ws), ty, st);
}

#[k::function(total, internal)]
pub fn WrapWFieldListAsWStruct(res: Term<WFieldListRes>, ty: Term<CType>) -> Term<WValRes>;

k::equations! {
    for WrapWFieldListAsWStruct;
    use WFieldListResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    wwfs_err: (WflErr(m), _) => WvErr(m);
    wwfs_ok: (WflOk(fs, _, st), ty) => WvOk(WStruct(fs), ty, st);
}

#[k::function(total, internal)]
pub fn CondSelectOpList(
    bit: Term<ZIrOp>,
    la: Term<ZIrOpList>,
    lb: Term<ZIrOpList>,
    st: Term<LState>,
) -> Term<OpListRes>;

k::equations! {
    for CondSelectOpList;
    use ZIrOpListCtor::*;
    use OpListResCtor::*;
    csol_nil: (_, ZOpNil(), ZOpNil(), st) => OplOk(ZOpNil(), st);
    csol_cons: (bit, ZOpCons(ha, ta), ZOpCons(hb, tb), st) =>
        CondSelectOpListStep(bit, EmitCondSelect(bit, ha, hb, st), ta, tb);
    #[k::equation(owise)]
    csol_err: (_, _, _, _) => OplErr("cond_select op list length mismatch");
}

#[k::function(total, internal)]
pub fn CondSelectOpListStep(
    bit: Term<ZIrOp>,
    head: Term<OpRes>,
    ta: Term<ZIrOpList>,
    tb: Term<ZIrOpList>,
) -> Term<OpListRes>;

k::equations! {
    for CondSelectOpListStep;
    use OpResCtor::*;
    use OpListResCtor::*;
    csols_err: (_, OpErr(m), _, _) => OplErr(m);
    csols_ok: (bit, OpOk(h, st), ta, tb) => ConsOpListRes(h, CondSelectOpList(bit, ta, tb, st));
}

#[k::function(total, internal)]
pub fn ConsOpListRes(h: Term<ZIrOp>, tail: Term<OpListRes>) -> Term<OpListRes>;

k::equations! {
    for ConsOpListRes;
    use OpListResCtor::*;
    use ZIrOpListCtor::*;
    colr_err: (_, OplErr(m)) => OplErr(m);
    colr_ok: (h, OplOk(t, st)) => OplOk(ZOpCons(h, t), st);
}

#[k::function(total, internal)]
pub fn CondSelectWValList(
    bit: Term<ZIrOp>,
    ea: Term<WValList>,
    eb: Term<WValList>,
    st: Term<LState>,
) -> Term<WValListRes>;

k::equations! {
    for CondSelectWValList;
    use WValListCtor::*;
    use WValListResCtor::*;
    use CTypeListCtor::*;
    cswl_nil: (_, WNil(), WNil(), st) => WvlOk(WNil(), TyNil(), st);
    cswl_cons: (bit, WCons(ha, ta), WCons(hb, tb), st) =>
        CondSelectWValListStep(bit, CondSelectWVal(bit, ha, hb, CTypeCtor::TField(), st), ta, tb);
    #[k::equation(owise)]
    cswl_err: (_, _, _, _) => WvlErr("cond_select tuple length mismatch");
}

#[k::function(total, internal)]
pub fn CondSelectWValListStep(
    bit: Term<ZIrOp>,
    head: Term<WValRes>,
    ta: Term<WValList>,
    tb: Term<WValList>,
) -> Term<WValListRes>;

k::equations! {
    for CondSelectWValListStep;
    use WValResCtor::*;
    use WValListResCtor::*;
    cswls_err: (_, WvErr(m), _, _) => WvlErr(m);
    cswls_ok: (bit, WvOk(h, ty, st), ta, tb) =>
        ConsWValListRes(h, ty, CondSelectWValList(bit, ta, tb, st));
}

#[k::function(total, internal)]
pub fn ConsWValListRes(h: Term<WVal>, ty: Term<CType>, tail: Term<WValListRes>) -> Term<WValListRes>;

k::equations! {
    for ConsWValListRes;
    use WValListResCtor::*;
    use WValListCtor::*;
    use CTypeListCtor::*;
    cwvlr_err: (_, _, WvlErr(m)) => WvlErr(m);
    cwvlr_ok: (h, ty, WvlOk(t, ts, st)) => WvlOk(WCons(h, t), TyCons(ty, ts), st);
}

#[k::function(total, internal)]
pub fn CondSelectWFieldList(
    bit: Term<ZIrOp>,
    fa: Term<WFieldList>,
    fb: Term<WFieldList>,
    st: Term<LState>,
) -> Term<WFieldListRes>;

k::equations! {
    for CondSelectWFieldList;
    use WFieldListCtor::*;
    use WFieldListResCtor::*;
    cswf_nil: (_, WfNil(), WfNil(), st) => WflOk(WfNil(), 0, st);
    cswf_cons: (bit, WfCons(na, wa, ta), WfCons(_, wb, tb), st) =>
        CondSelectWFieldListStep(bit, na, CondSelectWVal(bit, wa, wb, CTypeCtor::TField(), st), ta, tb);
    #[k::equation(owise)]
    cswf_err: (_, _, _, _) => WflErr("cond_select struct field mismatch");
}

#[k::function(total, internal)]
pub fn CondSelectWFieldListStep(
    bit: Term<ZIrOp>,
    name: Term<String>,
    head: Term<WValRes>,
    ta: Term<WFieldList>,
    tb: Term<WFieldList>,
) -> Term<WFieldListRes>;

k::equations! {
    for CondSelectWFieldListStep;
    use WValResCtor::*;
    use WFieldListResCtor::*;
    cswfs_err: (_, _, WvErr(m), _, _) => WflErr(m);
    cswfs_ok: (bit, name, WvOk(w, _, st), ta, tb) =>
        ConsWFieldListRes(name, w, CondSelectWFieldList(bit, ta, tb, st));
}

#[k::function(total, internal)]
pub fn ConsWFieldListRes(
    name: Term<String>,
    w: Term<WVal>,
    tail: Term<WFieldListRes>,
) -> Term<WFieldListRes>;

k::equations! {
    for ConsWFieldListRes;
    use WFieldListResCtor::*;
    use WFieldListCtor::*;
    cwflr_err: (_, _, WflErr(m)) => WflErr(m);
    cwflr_ok: (n, w, WflOk(t, p, st)) => WflOk(WfCons(n, w, t), p, st);
}

/// Pairwise equality across two flattened `WVal`s (producing a `Native` 0/1 `ZIrOp`).
#[k::function(total, internal)]
pub fn EqWVal(wa: Term<WVal>, wb: Term<WVal>, st: Term<LState>) -> Term<OpRes> {
    EqOpList(FlattenWVal(wa), FlattenWVal(wb), ZIrOpCtor::ZOpImm(1), st)
}

#[k::function(total, internal)]
pub fn EqOpList(
    la: Term<ZIrOpList>,
    lb: Term<ZIrOpList>,
    acc: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<OpRes>;

k::equations! {
    for EqOpList;
    use ZIrOpListCtor::*;
    use OpResCtor::*;
    eol_nil: (ZOpNil(), ZOpNil(), acc, st) => OpOk(acc, st);
    eol_cons: (ZOpCons(ha, ta), ZOpCons(hb, tb), acc, st) =>
        EqOpListStep(EmitTestEq(ha, hb, st), acc, ta, tb);
    #[k::equation(owise)]
    eol_err: (_, _, _, _) => OpErr("equality wire count mismatch");
}

#[k::function(total, internal)]
pub fn EqOpListStep(
    eq_res: Term<OpRes>,
    acc: Term<ZIrOp>,
    ta: Term<ZIrOpList>,
    tb: Term<ZIrOpList>,
) -> Term<OpRes>;

k::equations! {
    for EqOpListStep;
    use OpResCtor::*;
    eols_err: (OpErr(m), _, _, _) => OpErr(m);
    eols_ok: (OpOk(eq_bit, st), acc, ta, tb) => EqOpListAnd(GuardAnd(acc, eq_bit, st), ta, tb);
}

#[k::function(total, internal)]
pub fn EqOpListAnd(
    and_res: Term<OpRes>,
    ta: Term<ZIrOpList>,
    tb: Term<ZIrOpList>,
) -> Term<OpRes>;

k::equations! {
    for EqOpListAnd;
    use OpResCtor::*;
    eola_err: (OpErr(m), _, _) => OpErr(m);
    eola_ok: (OpOk(new_acc, st), ta, tb) => EqOpList(ta, tb, new_acc, st);
}

// ============================================================================
// Entry input allocation & PrivateInput (witness) allocation with type constraints
// ============================================================================

/// Allocate fresh circuit input variables for a parameter of Compact type `ty`,
/// emitting entry type-invariant constraints (`ConstrainToBoolean`, range checks, byte limb bounds).
#[k::function(total, internal)]
pub fn AllocInputWVal(ty: Term<CType>, st: Term<LState>) -> Term<InputBindRes> {
    AllocInputWValUnderlying(PeelNewType(ty), st)
}

#[k::function(total, internal)]
pub fn AllocInputWValUnderlying(ty: Term<CType>, st: Term<LState>) -> Term<InputBindRes>;

k::equations! {
    for AllocInputWValUnderlying;
    use CTypeCtor::*;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrTypeCtor::*;
    use ZIrInputCtor::*;
    use ZIrInputListCtor::*;
    use ZIrInstrCtor::*;
    use WValCtor::*;
    use InputBindResCtor::*;

    ai_field: (TField(), LState(id, rev)) =>
        InBind(
            WAtom(ZOpVar(FreshVarName(id))),
            ZInCons(ZInputDecl(FreshVarName(id), ZTyNative()), ZInNil()),
            LState(id + 1, rev),
        );

    ai_opaque: (TOpaque(_), LState(id, rev)) =>
        InBind(
            WAtom(ZOpVar(FreshVarName(id))),
            ZInCons(ZInputDecl(FreshVarName(id), ZTyNative()), ZInNil()),
            LState(id + 1, rev),
        );

    ai_bool: (TBool(), LState(id, rev)) =>
        InBind(
            WAtom(ZOpVar(FreshVarName(id))),
            ZInCons(ZInputDecl(FreshVarName(id), ZTyNative()), ZInNil()),
            PushInstr(ZConstrainBool(ZOpVar(FreshVarName(id))), LState(id + 1, rev)),
        );

    ai_uint: (TUint(m), LState(id, rev)) =>
        InBind(
            WAtom(ZOpVar(FreshVarName(id))),
            ZInCons(ZInputDecl(FreshVarName(id), ZTyNative()), ZInNil()),
            EmitRangeCheckActive(ZOpVar(FreshVarName(id)), m, LState(id + 1, rev)),
        );

    ai_enum: (TEnum(_, vs), LState(id, rev)) =>
        InBind(
            WAtom(ZOpVar(FreshVarName(id))),
            ZInCons(ZInputDecl(FreshVarName(id), ZTyNative()), ZInNil()),
            EmitRangeCheckActive(ZOpVar(FreshVarName(id)), NameListLen(vs) - 1, LState(id + 1, rev)),
        );

    ai_bytes: (TBytes(n), st) => AllocInputBytes(n, st);

    ai_vec: (TVector(n, e), st) => AllocInputVec(n, e, st);

    ai_tup: (TTuple(ts), st) => AllocInputTuple(ts, st);

    ai_struct: (TStruct(_, fs), st) => AllocInputStruct(fs, st);

    #[k::equation(owise)]
    ai_other: (_, st) => InBind(WTuple(WValListCtor::WNil()), ZInNil(), st);
}

#[k::function(total, internal)]
pub fn AllocInputBytes(n: Term<Int>, st: Term<LState>) -> Term<InputBindRes> {
    if n <= 0 {
        InputBindResCtor::InBind(
            WValCtor::WBytes(0, ZIrOpListCtor::ZOpNil()),
            ZIrInputListCtor::ZInNil(),
            st,
        )
    } else {
        AllocInputBytesChunks(n, BytesChunkSizesRev(n), st)
    }
}

/// Chunk byte lengths in ZKIR wire order (reverse chunk order: high remainder chunk first,
/// followed by 31-byte chunks).
#[k::function(total, internal)]
pub fn BytesChunkSizesRev(n: Term<Int>) -> Term<CIntList> {
    if n <= 0 {
        CIntListCtor::IntNil()
    } else if int::rem_euclid(n, 31) == 0 {
        RepeatChunk31(int::div_euclid(n, 31))
    } else {
        CIntListCtor::IntCons(int::rem_euclid(n, 31), RepeatChunk31(int::div_euclid(n, 31)))
    }
}

#[k::function(total, internal)]
pub fn RepeatChunk31(k: Term<Int>) -> Term<CIntList> {
    if k <= 0 {
        CIntListCtor::IntNil()
    } else {
        CIntListCtor::IntCons(31, RepeatChunk31(k - 1))
    }
}

#[k::function(total, internal)]
pub fn AllocInputBytesChunks(
    total_len: Term<Int>,
    chunks: Term<CIntList>,
    st: Term<LState>,
) -> Term<InputBindRes>;

k::equations! {
    for AllocInputBytesChunks;
    use CIntListCtor::*;
    use LStateCtor::*;
    use ZIrOpCtor::*;
    use ZIrOpListCtor::*;
    use ZIrTypeCtor::*;
    use ZIrInputCtor::*;
    use ZIrInputListCtor::*;
    use ZIrInstrCtor::*;
    use WValCtor::*;
    use InputBindResCtor::*;

    aibc_nil: (len, IntNil(), st) => InBind(WBytes(len, ZOpNil()), ZInNil(), st);
    aibc_cons: (len, IntCons(k, rest), LState(id, rev)) =>
        JoinInputBytesChunk(
            len,
            ZOpVar(FreshVarName(id)),
            ZInputDecl(FreshVarName(id), ZTyNative()),
            AllocInputBytesChunks(
                len,
                rest,
                PushInstr(ZConstrainBits(ZOpVar(FreshVarName(id)), k * 8), LState(id + 1, rev)),
            ),
        );
}

#[k::function(total, internal)]
pub fn JoinInputBytesChunk(
    len: Term<Int>,
    op: Term<ZIrOp>,
    inp: Term<zkir_krs::ir::ZIrInput>,
    rest: Term<InputBindRes>,
) -> Term<InputBindRes>;

k::equations! {
    for JoinInputBytesChunk;
    use InputBindResCtor::*;
    use WValCtor::*;
    use ZIrOpListCtor::*;
    use ZIrInputListCtor::*;
    jibc_go: (len, op, inp, InBind(WBytes(_, limbs), ins, st)) =>
        InBind(WBytes(len, ZOpCons(op, limbs)), ZInCons(inp, ins), st);
    #[k::equation(owise)]
    jibc_other: (len, op, inp, InBind(_, ins, st)) =>
        InBind(WBytes(len, ZOpCons(op, ZOpNil())), ZInCons(inp, ins), st);
}

#[k::function(total, internal)]
pub fn AllocInputVec(n: Term<Int>, elem_ty: Term<CType>, st: Term<LState>) -> Term<InputBindRes> {
    if n <= 0 {
        InputBindResCtor::InBind(
            WValCtor::WTuple(WValListCtor::WNil()),
            ZIrInputListCtor::ZInNil(),
            st,
        )
    } else {
        JoinInputElem(AllocInputWVal(elem_ty, st), AllocInputVecCont(n - 1, elem_ty))
    }
}

#[k::function(total, internal)]
pub fn AllocInputVecCont(n: Term<Int>, elem_ty: Term<CType>) -> Term<CTypeList> {
    if n <= 0 {
        CTypeListCtor::TyNil()
    } else {
        CTypeListCtor::TyCons(elem_ty, AllocInputVecCont(n - 1, elem_ty))
    }
}

#[k::function(total, internal)]
pub fn JoinInputElem(head: Term<InputBindRes>, rest_tys: Term<CTypeList>) -> Term<InputBindRes>;

k::equations! {
    for JoinInputElem;
    use InputBindResCtor::*;
    jie_go: (InBind(hw, hins, st), rest_tys) =>
        PrependInputElem(hw, hins, AllocInputTuple(rest_tys, st));
}

#[k::function(total, internal)]
pub fn PrependInputElem(
    hw: Term<WVal>,
    hins: Term<ZIrInputList>,
    tail: Term<InputBindRes>,
) -> Term<InputBindRes>;

k::equations! {
    for PrependInputElem;
    use InputBindResCtor::*;
    use WValCtor::*;
    use WValListCtor::*;
    pie_tup: (hw, hins, InBind(WTuple(tw), tins, st)) =>
        InBind(WTuple(WCons(hw, tw)), AppendZIrInputs(hins, tins), st);
    #[k::equation(owise)]
    pie_other: (hw, hins, InBind(_, tins, st)) =>
        InBind(WTuple(WCons(hw, WNil())), AppendZIrInputs(hins, tins), st);
}

#[k::function(total, internal)]
pub fn AllocInputTuple(ts: Term<CTypeList>, st: Term<LState>) -> Term<InputBindRes>;

k::equations! {
    for AllocInputTuple;
    use CTypeListCtor::*;
    use InputBindResCtor::*;
    use WValCtor::*;
    use WValListCtor::*;
    use ZIrInputListCtor::*;
    ait_nil: (TyNil(), st) => InBind(WTuple(WNil()), ZInNil(), st);
    ait_cons: (TyCons(h, t), st) => JoinInputElem(AllocInputWVal(h, st), t);
}

#[k::function(total, internal)]
pub fn AllocInputStruct(fs: Term<CFieldTyList>, st: Term<LState>) -> Term<InputBindRes>;

k::equations! {
    for AllocInputStruct;
    use CFieldTyListCtor::*;
    use InputBindResCtor::*;
    use WValCtor::*;
    use WFieldListCtor::*;
    use ZIrInputListCtor::*;
    ais_nil: (FtNil(), st) => InBind(WStruct(WfNil()), ZInNil(), st);
    ais_cons: (FtCons(n, ty, t), st) => JoinInputField(n, AllocInputWVal(ty, st), t);
}

#[k::function(total, internal)]
pub fn JoinInputField(
    name: Term<String>,
    head: Term<InputBindRes>,
    rest: Term<CFieldTyList>,
) -> Term<InputBindRes>;

k::equations! {
    for JoinInputField;
    use InputBindResCtor::*;
    jif_go: (n, InBind(hw, hins, st), rest) =>
        PrependInputField(n, hw, hins, AllocInputStruct(rest, st));
}

#[k::function(total, internal)]
pub fn PrependInputField(
    name: Term<String>,
    hw: Term<WVal>,
    hins: Term<ZIrInputList>,
    tail: Term<InputBindRes>,
) -> Term<InputBindRes>;

k::equations! {
    for PrependInputField;
    use InputBindResCtor::*;
    use WValCtor::*;
    use WFieldListCtor::*;
    pif_st: (n, hw, hins, InBind(WStruct(tf), tins, st)) =>
        InBind(WStruct(WfCons(n, hw, tf)), AppendZIrInputs(hins, tins), st);
    #[k::equation(owise)]
    pif_other: (n, hw, hins, InBind(_, tins, st)) =>
        InBind(WStruct(WfCons(n, hw, WfNil())), AppendZIrInputs(hins, tins), st);
}

/// Allocate guarded `private_input` wires for a Compact witness return type `ty`,
/// emitting type-invariant constraints (note: inactive guard binds `0`, which satisfies all bounds).
#[k::function(total, internal)]
pub fn AllocPrivateWVal(
    ty: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes> {
    AllocPrivateWValUnderlying(ty, PeelNewType(ty), guard, st)
}

#[k::function(total, internal)]
pub fn AllocPrivateWValUnderlying(
    orig_ty: Term<CType>,
    ty: Term<CType>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValRes>;

k::equations! {
    for AllocPrivateWValUnderlying;
    use CTypeCtor::*;
    use WValResCtor::*;

    ap_field: (orig, TField(), g, st) => WrapOpAsWAtom(EmitPrivateInputGuarded(g, st), orig);
    ap_opaque: (orig, TOpaque(_), g, st) => WrapOpAsWAtom(EmitPrivateInputGuarded(g, st), orig);
    ap_bool: (orig, TBool(), g, st) =>
        AllocPrivateBool(EmitPrivateInputGuarded(g, st), orig);
    ap_uint: (orig, TUint(m), g, st) =>
        AllocPrivateRange(EmitPrivateInputGuarded(g, st), m, orig);
    ap_enum: (orig, TEnum(_, vs), g, st) =>
        AllocPrivateRange(EmitPrivateInputGuarded(g, st), NameListLen(vs) - 1, orig);
    ap_bytes: (orig, TBytes(n), g, st) =>
        WrapOpListAsWBytes(AllocPrivateBytesChunks(BytesChunkSizesRev(n), g, st), n, orig);
    ap_vec: (orig, TVector(n, e), g, st) =>
        WrapWValListAsWTuple(AllocPrivateTuple(AllocInputVecCont(n, e), g, st), orig);
    ap_tup: (orig, TTuple(ts), g, st) =>
        WrapWValListAsWTuple(AllocPrivateTuple(ts, g, st), orig);
    ap_struct: (orig, TStruct(_, fs), g, st) =>
        WrapWFieldListAsWStruct(AllocPrivateStruct(fs, g, st), orig);
    #[k::equation(owise)]
    ap_other: (orig, _, _, st) => WvOk(WValCtor::WTuple(WValListCtor::WNil()), orig, st);
}

#[k::function(total, internal)]
pub fn AllocPrivateBool(res: Term<OpRes>, orig: Term<CType>) -> Term<WValRes>;

k::equations! {
    for AllocPrivateBool;
    use OpResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    use ZIrInstrCtor::*;
    apb_err: (OpErr(m), _) => WvErr(m);
    apb_ok: (OpOk(op, st), orig) => WvOk(WAtom(op), orig, PushInstr(ZConstrainBool(op), st));
}

#[k::function(total, internal)]
pub fn AllocPrivateRange(res: Term<OpRes>, max_val: Term<Int>, orig: Term<CType>) -> Term<WValRes>;

k::equations! {
    for AllocPrivateRange;
    use OpResCtor::*;
    use WValResCtor::*;
    use WValCtor::*;
    apr_err: (OpErr(m), _, _) => WvErr(m);
    apr_ok: (OpOk(op, st), m, orig) => WvOk(WAtom(op), orig, EmitRangeCheckActive(op, m, st));
}

#[k::function(total, internal)]
pub fn AllocPrivateBytesChunks(
    chunks: Term<CIntList>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<OpListRes>;

k::equations! {
    for AllocPrivateBytesChunks;
    use CIntListCtor::*;
    use OpListResCtor::*;
    use ZIrOpListCtor::*;
    apbc_nil: (IntNil(), _, st) => OplOk(ZOpNil(), st);
    apbc_cons: (IntCons(k, rest), g, st) =>
        AllocPrivateBytesChunkStep(k, g, EmitPrivateInputGuarded(g, st), rest);
}

#[k::function(total, internal)]
pub fn AllocPrivateBytesChunkStep(
    k: Term<Int>,
    guard: Term<ZIrOp>,
    res: Term<OpRes>,
    rest: Term<CIntList>,
) -> Term<OpListRes>;

k::equations! {
    for AllocPrivateBytesChunkStep;
    use OpResCtor::*;
    use OpListResCtor::*;
    use ZIrInstrCtor::*;
    apbcs_err: (_, _, OpErr(m), _) => OplErr(m);
    apbcs_ok: (k, g, OpOk(op, st), rest) =>
        ConsOpListRes(
            op,
            AllocPrivateBytesChunks(rest, g, PushInstr(ZConstrainBits(op, k * 8), st)),
        );
}

#[k::function(total, internal)]
pub fn AllocPrivateTuple(
    ts: Term<CTypeList>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WValListRes>;

k::equations! {
    for AllocPrivateTuple;
    use CTypeListCtor::*;
    use WValListResCtor::*;
    use WValListCtor::*;
    apt_nil: (TyNil(), _, st) => WvlOk(WNil(), TyNil(), st);
    apt_cons: (TyCons(h, t), g, st) =>
        AllocPrivateTupleStep(AllocPrivateWVal(h, g, st), t, g);
}

#[k::function(total, internal)]
pub fn AllocPrivateTupleStep(
    head: Term<WValRes>,
    tail: Term<CTypeList>,
    guard: Term<ZIrOp>,
) -> Term<WValListRes>;

k::equations! {
    for AllocPrivateTupleStep;
    use WValResCtor::*;
    use WValListResCtor::*;
    apts_err: (WvErr(m), _, _) => WvlErr(m);
    apts_ok: (WvOk(w, ty, st), t, g) => ConsWValListRes(w, ty, AllocPrivateTuple(t, g, st));
}

#[k::function(total, internal)]
pub fn AllocPrivateStruct(
    fs: Term<CFieldTyList>,
    guard: Term<ZIrOp>,
    st: Term<LState>,
) -> Term<WFieldListRes>;

k::equations! {
    for AllocPrivateStruct;
    use CFieldTyListCtor::*;
    use WFieldListResCtor::*;
    use WFieldListCtor::*;
    aps_nil: (FtNil(), _, st) => WflOk(WfNil(), 0, st);
    aps_cons: (FtCons(n, ty, t), g, st) =>
        AllocPrivateStructStep(n, AllocPrivateWVal(ty, g, st), t, g);
}

#[k::function(total, internal)]
pub fn AllocPrivateStructStep(
    name: Term<String>,
    head: Term<WValRes>,
    tail: Term<CFieldTyList>,
    guard: Term<ZIrOp>,
) -> Term<WFieldListRes>;

k::equations! {
    for AllocPrivateStructStep;
    use WValResCtor::*;
    use WFieldListResCtor::*;
    apss_err: (_, WvErr(m), _, _) => WflErr(m);
    apss_ok: (n, WvOk(w, _, st), t, g) => ConsWFieldListRes(n, w, AllocPrivateStruct(t, g, st));
}

// ============================================================================
// Compact CVal <-> ZKIR Fr wire encoding & decoding
// ============================================================================

/// Encode a `CVal` into its canonical ZKIR `Fr` wire list (matching `compact-krs-compare`).
#[k::function(total, internal)]
pub fn EncodeCValToFrs(val: Term<CVal>, ty: Term<CType>) -> Term<ZIrIntList> {
    EncodeCValUnderlying(val, PeelNewType(ty))
}

#[k::function(total, internal)]
pub fn EncodeCValUnderlying(val: Term<CVal>, ty: Term<CType>) -> Term<ZIrIntList>;

k::equations! {
    for EncodeCValUnderlying;
    use CValCtor::*;
    use CTypeCtor::*;
    use ZIrIntListCtor::*;

    ecf_field: (VField(x), TField()) => ZIntCons(FrMod(x), ZIntNil());
    ecf_uint: (VUint(x), TUint(_)) => ZIntCons(FrMod(x), ZIntNil());
    ecf_bool_t: (VBool(true), TBool()) => ZIntCons(1, ZIntNil());
    ecf_bool_f: (VBool(false), TBool()) => ZIntCons(0, ZIntNil());
    ecf_enum: (VEnum(i), TEnum(_, _)) => ZIntCons(i, ZIntNil());
    ecf_bytes: (VBytes(bs), TBytes(_)) => EncodeBytesToLimbsRev(bs, ZIntNil());
    ecf_vec: (VTuple(vs), TVector(_, e)) => EncodeValListUniform(vs, e);
    ecf_tup: (VTuple(vs), TTuple(ts)) => EncodeValListTuple(vs, ts);
    ecf_struct: (VStruct(fs), TStruct(_, fts)) => EncodeFieldValList(fs, fts);
    #[k::equation(owise)]
    ecf_other: (_, _) => ZIntNil();
}

/// Chunk byte list into 31-byte little-endian limbs and reverse chunk order (ZKIR `Bytes<n>` ABI).
#[k::function(total, internal)]
pub fn EncodeBytesToLimbsRev(bs: Term<CIntList>, acc: Term<ZIrIntList>) -> Term<ZIrIntList>;

k::equations! {
    for EncodeBytesToLimbsRev;
    use CIntListCtor::*;
    use ZIrIntListCtor::*;
    eblr_nil: (IntNil(), acc) => acc;
    eblr_cons: (IntCons(h, t), acc) =>
        EncodeBytesToLimbsRev(
            DropCInts(IntCons(h, t), 31),
            ZIntCons(PackChunkLE(TakeCInts(IntCons(h, t), 31)), acc),
        );
}

#[k::function(total, internal)]
pub fn TakeCInts(xs: Term<CIntList>, n: Term<Int>) -> Term<CIntList>;

k::equations! {
    for TakeCInts;
    use CIntListCtor::*;
    #[k::requires(n <= 0)]
    tci_zero: (_, n) => IntNil();
    tci_nil: (IntNil(), _) => IntNil();
    #[k::requires(n > 0)]
    tci_cons: (IntCons(h, t), n) => IntCons(h, TakeCInts(t, n - 1));
}

#[k::function(total, internal)]
pub fn DropCInts(xs: Term<CIntList>, n: Term<Int>) -> Term<CIntList>;

k::equations! {
    for DropCInts;
    use CIntListCtor::*;
    #[k::requires(n <= 0)]
    dci_zero: (xs, n) => xs;
    dci_nil: (IntNil(), _) => IntNil();
    #[k::requires(n > 0)]
    dci_cons: (IntCons(_, t), n) => DropCInts(t, n - 1);
}

#[k::function(total, internal)]
pub fn PackChunkLE(bs: Term<CIntList>) -> Term<Int>;

k::equations! {
    for PackChunkLE;
    use CIntListCtor::*;
    pcle_nil: IntNil() => 0;
    pcle_cons: IntCons(h, t) => h + (256 * PackChunkLE(t));
}

#[k::function(total, internal)]
pub fn EncodeValListUniform(vs: Term<CValList>, elem_ty: Term<CType>) -> Term<ZIrIntList>;

k::equations! {
    for EncodeValListUniform;
    use CValListCtor::*;
    use ZIrIntListCtor::*;
    evlu_nil: (ValNil(), _) => ZIntNil();
    evlu_cons: (ValCons(h, t), e) => ZIrIntAppend(EncodeCValToFrs(h, e), EncodeValListUniform(t, e));
}

#[k::function(total, internal)]
pub fn EncodeValListTuple(vs: Term<CValList>, ts: Term<CTypeList>) -> Term<ZIrIntList>;

k::equations! {
    for EncodeValListTuple;
    use CValListCtor::*;
    use CTypeListCtor::*;
    use ZIrIntListCtor::*;
    evlt_nil: (ValNil(), TyNil()) => ZIntNil();
    evlt_cons: (ValCons(h, vt), TyCons(ty, tt)) =>
        ZIrIntAppend(EncodeCValToFrs(h, ty), EncodeValListTuple(vt, tt));
    #[k::equation(owise)]
    evlt_other: (_, _) => ZIntNil();
}

#[k::function(total, internal)]
pub fn EncodeFieldValList(fs: Term<CFieldValList>, fts: Term<CFieldTyList>) -> Term<ZIrIntList>;

k::equations! {
    for EncodeFieldValList;
    use CFieldValListCtor::*;
    use CFieldTyListCtor::*;
    use ZIrIntListCtor::*;
    efvl_nil: (FvNil(), FtNil()) => ZIntNil();
    efvl_cons: (FvCons(_, v, vt), FtCons(_, ty, tt)) =>
        ZIrIntAppend(EncodeCValToFrs(v, ty), EncodeFieldValList(vt, tt));
    #[k::equation(owise)]
    efvl_other: (_, _) => ZIntNil();
}

/// Encode bound entry parameter `ValEnv` in parameter declaration order.
#[k::function(total, internal)]
pub fn EncodeEntryArgs(env: Term<ValEnv>, params: Term<ParamSigList>) -> Term<ZIrIntList>;

k::equations! {
    for EncodeEntryArgs;
    use ValEnvCtor::*;
    use ParamSigListCtor::*;
    use ZIrIntListCtor::*;
    eea_nil: (VEnvNil(), PsNil()) => ZIntNil();
    eea_cons: (VEnvCons(_, v, vt), PsCons(_, ty, pt)) =>
        ZIrIntAppend(EncodeCValToFrs(v, ty), EncodeEntryArgs(vt, pt));
    #[k::equation(owise)]
    eea_other: (_, _) => ZIntNil();
}

/// Encode a `WitnessQueue` into the flat ZKIR `private_transcript` `Fr` wire list.
#[k::function(total, internal)]
pub fn EncodeWitnessQueue(wq: Term<WitnessQueue>, tbl: Term<DeclTable>) -> Term<ZIrIntsOrErr>;

k::equations! {
    for EncodeWitnessQueue;
    use WitnessQueueCtor::*;
    use DeclTableCtor::*;
    use ZIrIntListCtor::*;
    use ZIrIntsOrErrCtor::*;

    ewq_nil: (WqNil(), _) => ZOkInts(ZIntNil());
    ewq_cons: (WqCons(name, val, rest), Decls(td, m, l, c, wits, cr, std)) =>
        EncodeWitnessQueueOne(
            LookupWitness(name, wits),
            val,
            td,
            std,
            EncodeWitnessQueue(rest, Decls(td, m, l, c, wits, cr, std)),
        );
}

#[k::function(total, internal)]
pub fn EncodeWitnessQueueOne(
    found: Term<OptWitness>,
    val: Term<CVal>,
    td: Term<compact_krs::semantics::type_res::TypeDeclEnv>,
    std: Term<Bool>,
    rest: Term<ZIrIntsOrErr>,
) -> Term<ZIrIntsOrErr>;

k::equations! {
    for EncodeWitnessQueueOne;
    use OptWitnessCtor::*;
    use ZIrIntsOrErrCtor::*;
    ewqo_err: (_, _, _, _, ZErrInts(m)) => ZErrInts(m);
    ewqo_none: (NoWit(), _, _, _, ZOkInts(_)) => ZErrInts("unknown witness");
    ewqo_some: (SomeWit(_, _, ret, cg), val, td, std, ZOkInts(tail)) =>
        EncodeWitnessQueueTy(ResolveValueType(ret, cg, td, std), val, tail);
}

#[k::function(total, internal)]
pub fn EncodeWitnessQueueTy(
    rty: Term<TypeOrErr>,
    val: Term<CVal>,
    tail: Term<ZIrIntList>,
) -> Term<ZIrIntsOrErr>;

k::equations! {
    for EncodeWitnessQueueTy;
    use TypeOrErrCtor::*;
    use ZIrIntsOrErrCtor::*;
    ewqt_err: (ErrTy(m), _, _) => ZErrInts(m);
    ewqt_ok: (OkTy(ty), val, tail) => ZOkInts(ZIrIntAppend(EncodeCValToFrs(val, ty), tail));
}

/// Decode a flat ZKIR output `Fr` wire list back into a `CVal` of type `ty`.
#[k::function(total, internal)]
pub fn DecodeFrsToCVal(frs: Term<ZIrIntList>, ty: Term<CType>) -> Term<ValOrErr> {
    FinishDecodeFrs(DecodeFrsStep(frs, ty))
}

#[k::function(total, internal)]
pub fn FinishDecodeFrs(res: Term<DecodeRes>) -> Term<ValOrErr>;

k::equations! {
    for FinishDecodeFrs;
    use DecodeResCtor::*;
    use ZIrIntListCtor::*;
    use ValOrErrCtor::*;
    fdf_err: DecErr(m) => ErrVal(m);
    fdf_ok: DecOk(v, ZIntNil()) => OkVal(v);
    fdf_extra: DecOk(_, ZIntCons(_, _)) => ErrVal("extra zkir output wires");
}

#[k::function(total, internal)]
pub fn DecodeFrsStep(frs: Term<ZIrIntList>, ty: Term<CType>) -> Term<DecodeRes> {
    DecodeFrsUnderlying(frs, PeelNewType(ty))
}

#[k::function(total, internal)]
pub fn DecodeFrsUnderlying(frs: Term<ZIrIntList>, ty: Term<CType>) -> Term<DecodeRes>;

k::equations! {
    for DecodeFrsUnderlying;
    use ZIrIntListCtor::*;
    use CTypeCtor::*;
    use CValCtor::*;
    use DecodeResCtor::*;

    dfu_field: (ZIntCons(f, rest), TField()) => DecOk(VField(f), rest);
    dfu_uint: (ZIntCons(f, rest), TUint(_)) => DecOk(VUint(f), rest);
    dfu_bool_0: (ZIntCons(0, rest), TBool()) => DecOk(VBool(false), rest);
    dfu_bool_1: (ZIntCons(1, rest), TBool()) => DecOk(VBool(true), rest);
    dfu_enum: (ZIntCons(i, rest), TEnum(_, vs)) => DecodeEnumDisc(i, NameListLen(vs), rest);
    dfu_bytes: (frs, TBytes(n)) => DecodeFrsBytes(frs, BytesChunkSizesRev(n));
    dfu_vec: (frs, TVector(n, e)) => WrapDecodeList(DecodeFrsTuple(frs, AllocInputVecCont(n, e)));
    dfu_tup: (frs, TTuple(ts)) => WrapDecodeList(DecodeFrsTuple(frs, ts));
    dfu_struct: (frs, TStruct(_, fs)) => WrapDecodeFields(DecodeFrsStruct(frs, fs));
    #[k::equation(owise)]
    dfu_err: (_, _) => DecErr("failed to decode zkir output wires");
}

#[k::function(total, internal)]
pub fn DecodeEnumDisc(
    i: Term<Int>,
    num_variants: Term<Int>,
    rest: Term<ZIrIntList>,
) -> Term<DecodeRes> {
    if i >= 0 && i < num_variants {
        DecodeResCtor::DecOk(CValCtor::VEnum(i), rest)
    } else {
        DecodeResCtor::DecErr("enum discriminant out of bounds")
    }
}

#[k::function(total, internal)]
pub fn DecodeFrsBytes(frs: Term<ZIrIntList>, rev_chunks: Term<CIntList>) -> Term<DecodeRes> {
    DecodeFrsBytesLoop(frs, rev_chunks, CIntListCtor::IntNil())
}

/// Consumes `len(rev_chunks)` limbs from `frs`; each limb unpacks to `k` LE bytes prepended
/// in reverse chunk order so the final byte list is in canonical `[b0, b1, ..., b_{n-1}]` order!
#[k::function(total, internal)]
pub fn DecodeFrsBytesLoop(
    frs: Term<ZIrIntList>,
    rev_chunks: Term<CIntList>,
    acc_bytes: Term<CIntList>,
) -> Term<DecodeRes>;

k::equations! {
    for DecodeFrsBytesLoop;
    use ZIrIntListCtor::*;
    use CIntListCtor::*;
    use CValCtor::*;
    use DecodeResCtor::*;

    dfbl_done: (frs, IntNil(), acc) => DecOk(VBytes(acc), frs);
    dfbl_step: (ZIntCons(limb, rest), IntCons(k, ct), acc) =>
        DecodeFrsBytesLoop(rest, ct, AppendCInts(UnpackChunkLE(limb, k), acc));
    #[k::equation(owise)]
    dfbl_err: (_, _, _) => DecErr("not enough zkir output wires for Bytes");
}

#[k::function(total, internal)]
pub fn UnpackChunkLE(val: Term<Int>, k: Term<Int>) -> Term<CIntList> {
    if k <= 0 {
        CIntListCtor::IntNil()
    } else {
        CIntListCtor::IntCons(
            int::rem_euclid(val, 256),
            UnpackChunkLE(int::div_euclid(val, 256), k - 1),
        )
    }
}

#[k::function(total, internal)]
pub fn AppendCInts(a: Term<CIntList>, b: Term<CIntList>) -> Term<CIntList>;

k::equations! {
    for AppendCInts;
    use CIntListCtor::*;
    aci_nil: (IntNil(), b) => b;
    aci_cons: (IntCons(h, t), b) => IntCons(h, AppendCInts(t, b));
}

#[k::function(total, internal)]
pub fn WrapDecodeList(res: Term<DecodeListRes>) -> Term<DecodeRes>;

k::equations! {
    for WrapDecodeList;
    use DecodeListResCtor::*;
    use DecodeResCtor::*;
    use CValCtor::*;
    wdl_err: DeclErr(m) => DecErr(m);
    wdl_ok: DeclOk(vs, rest) => DecOk(VTuple(vs), rest);
}

#[k::function(total, internal)]
pub fn WrapDecodeFields(res: Term<DecodeFieldRes>) -> Term<DecodeRes>;

k::equations! {
    for WrapDecodeFields;
    use DecodeFieldResCtor::*;
    use DecodeResCtor::*;
    use CValCtor::*;
    wdf_err: DecfErr(m) => DecErr(m);
    wdf_ok: DecfOk(fs, rest) => DecOk(VStruct(fs), rest);
}

#[k::function(total, internal)]
pub fn DecodeFrsTuple(frs: Term<ZIrIntList>, ts: Term<CTypeList>) -> Term<DecodeListRes>;

k::equations! {
    for DecodeFrsTuple;
    use CTypeListCtor::*;
    use CValListCtor::*;
    use DecodeListResCtor::*;
    dft_nil: (frs, TyNil()) => DeclOk(ValNil(), frs);
    dft_cons: (frs, TyCons(h, t)) => DecodeFrsTupleStep(DecodeFrsStep(frs, h), t);
}

#[k::function(total, internal)]
pub fn DecodeFrsTupleStep(head: Term<DecodeRes>, tail: Term<CTypeList>) -> Term<DecodeListRes>;

k::equations! {
    for DecodeFrsTupleStep;
    use DecodeResCtor::*;
    use DecodeListResCtor::*;
    dfts_err: (DecErr(m), _) => DeclErr(m);
    dfts_ok: (DecOk(v, rest), t) => ConsDecodeList(v, DecodeFrsTuple(rest, t));
}

#[k::function(total, internal)]
pub fn ConsDecodeList(v: Term<CVal>, tail: Term<DecodeListRes>) -> Term<DecodeListRes>;

k::equations! {
    for ConsDecodeList;
    use DecodeListResCtor::*;
    use CValListCtor::*;
    cdl_err: (_, DeclErr(m)) => DeclErr(m);
    cdl_ok: (v, DeclOk(vs, rest)) => DeclOk(ValCons(v, vs), rest);
}

#[k::function(total, internal)]
pub fn DecodeFrsStruct(frs: Term<ZIrIntList>, fs: Term<CFieldTyList>) -> Term<DecodeFieldRes>;

k::equations! {
    for DecodeFrsStruct;
    use CFieldTyListCtor::*;
    use CFieldValListCtor::*;
    use DecodeFieldResCtor::*;
    dfs_nil: (frs, FtNil()) => DecfOk(FvNil(), frs);
    dfs_cons: (frs, FtCons(n, ty, t)) => DecodeFrsStructStep(n, DecodeFrsStep(frs, ty), t);
}

#[k::function(total, internal)]
pub fn DecodeFrsStructStep(
    name: Term<String>,
    head: Term<DecodeRes>,
    tail: Term<CFieldTyList>,
) -> Term<DecodeFieldRes>;

k::equations! {
    for DecodeFrsStructStep;
    use DecodeResCtor::*;
    use DecodeFieldResCtor::*;
    dfss_err: (_, DecErr(m), _) => DecfErr(m);
    dfss_ok: (n, DecOk(v, rest), t) => ConsDecodeField(n, v, DecodeFrsStruct(rest, t));
}

#[k::function(total, internal)]
pub fn ConsDecodeField(
    name: Term<String>,
    v: Term<CVal>,
    tail: Term<DecodeFieldRes>,
) -> Term<DecodeFieldRes>;

k::equations! {
    for ConsDecodeField;
    use DecodeFieldResCtor::*;
    use CFieldValListCtor::*;
    cdf_err: (_, _, DecfErr(m)) => DecfErr(m);
    cdf_ok: (n, v, DecfOk(fs, rest)) => DecfOk(FvCons(n, v, fs), rest);
}
