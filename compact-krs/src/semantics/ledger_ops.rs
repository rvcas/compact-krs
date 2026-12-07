//! Full Midnight ledger ADT method signatures and operational execution (M2.2):
//! `Cell<T>`, `Counter`, `Set<T>`, `List<T>`, `Map<K, V>` (including nested ADTs),
//! `MerkleTree<n, T>`, `HistoricMerkleTree<n, T>`, and `Kernel`.

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::type_res::{
    StdlibContractAddressType, StdlibEitherType, StdlibMaybeType, StdlibMerkleDigestType,
    StdlibPublicAddressType, StdlibQualifiedCoinType, StdlibShieldedCoinType, StdlibTokenType,
    StdlibZswapCoinPublicKeyType,
};
use crate::semantics::values::{
    CFieldValListCtor, CIntListCtor, CMapEntryListCtor, CMaxInt, CType, CTypeCtor, CTypeList,
    CTypeListCtor, CVal, CValCtor, CValList, CValListCtor, DefaultVal, IntInList, IsSubType,
    IsValueType, MapDel, MapGet, MapLen, MapPut, OptVal, OptValCtor, Pow2, SetHas, SetInsertVal,
    SetRemoveVal, ValListLen,
};

k::sorts! {
    // Static signature check result for a ledger ADT method call:
    // `(ret_ty, mutates, result_is_adt)` or error.
    LedgerOpRes: KResult;
    // Runtime execution result for a ledger ADT method call:
    // `(return_value, updated_adt_value)` or error.
    AdtExecRes: KResult;
}

#[k::constructors(sort = LedgerOpRes, result = k::KResult, internal)]
pub enum LedgerOpResCtor {
    #[k::syntax("#lopOk ( {ret} , {mutates} , {is_adt} )")]
    LopOk { ret: CType, mutates: Bool, is_adt: Bool },
    #[k::syntax("#lopErr ( {msg} )")]
    LopErr { msg: String },
}

#[k::constructors(sort = AdtExecRes, result = k::KResult, internal)]
pub enum AdtExecResCtor {
    #[k::syntax("#aerOk ( {ret} , {next_adt} )")]
    AerOk { ret: CVal, next_adt: CVal },
    #[k::syntax("#aerErr ( {msg} )")]
    AerErr { msg: String },
}

// ============================================================================
// Static signature checking for all 8 ledger ADTs
// ============================================================================

#[k::function(total, internal)]
pub fn UnitType() -> Term<CType> {
    CTypeCtor::TTuple(CTypeListCtor::TyNil())
}

#[k::function(total, internal)]
pub fn Uint16Type() -> Term<CType> {
    CTypeCtor::TUint(Pow2(16) - 1)
}

#[k::function(total, internal)]
pub fn Uint64Type() -> Term<CType> {
    CTypeCtor::TUint(Pow2(64) - 1)
}

#[k::function(total, internal)]
pub fn Uint128Type() -> Term<CType> {
    CTypeCtor::TUint(Pow2(128) - 1)
}

#[k::function(total, internal)]
pub fn ShieldedRecipientType() -> Term<CType> {
    StdlibEitherType(StdlibZswapCoinPublicKeyType(), StdlibContractAddressType())
}

#[k::function(total, internal)]
pub fn CheckArgCount0(args: Term<CTypeList>) -> Term<Bool>;

k::equations! {
    for CheckArgCount0;
    use CTypeListCtor::*;
    cac0_ok: TyNil() => true;
    #[k::equation(owise)]
    cac0_no: _ => false;
}

#[k::function(total, internal)]
pub fn CheckArg1(args: Term<CTypeList>, expected: Term<CType>) -> Term<Bool>;

k::equations! {
    for CheckArg1;
    use CTypeListCtor::*;
    cac1_ok: (TyCons(a, TyNil()), exp) => IsSubType(a, exp);
    #[k::equation(owise)]
    cac1_no: (_, _) => false;
}

#[k::function(total, internal)]
pub fn CheckArg2(args: Term<CTypeList>, e1: Term<CType>, e2: Term<CType>) -> Term<Bool>;

k::equations! {
    for CheckArg2;
    use CTypeListCtor::*;
    cac2_ok: (TyCons(a, TyCons(b, TyNil())), e1, e2) => IsSubType(a, e1) && IsSubType(b, e2);
    #[k::equation(owise)]
    cac2_no: (_, _, _) => false;
}

#[k::function(total, internal)]
pub fn CheckArg3(
    args: Term<CTypeList>,
    e1: Term<CType>,
    e2: Term<CType>,
    e3: Term<CType>,
) -> Term<Bool>;

k::equations! {
    for CheckArg3;
    use CTypeListCtor::*;
    cac3_ok: (TyCons(a, TyCons(b, TyCons(c, TyNil()))), e1, e2, e3) =>
        IsSubType(a, e1) && IsSubType(b, e2) && IsSubType(c, e3);
    #[k::equation(owise)]
    cac3_no: (_, _, _, _) => false;
}

#[k::function(total, internal)]
pub fn CheckLedgerMethodSig(
    adt: Term<CType>,
    method: Term<String>,
    args: Term<CTypeList>,
    std: Term<Bool>,
) -> Term<LedgerOpRes>;

k::equations! {
    for CheckLedgerMethodSig;
    use CTypeCtor::*;

    clms_counter: (TCounter(), m, args, _) => CheckCounterOp(m, args);
    clms_set: (TSet(et), m, args, std) => CheckSetOp(et, m, args, std);
    clms_list: (TList(et), m, args, std) => CheckListOp(et, m, args, std);
    clms_map: (TMap(kt, vt), m, args, std) => CheckMapOp(kt, vt, m, args, std);
    clms_mt: (TMerkleTree(_, et), m, args, std) => CheckMerkleOp(false, et, m, args, std);
    clms_hmt: (THistoricMerkleTree(_, et), m, args, std) => CheckMerkleOp(true, et, m, args, std);
    clms_kernel: (TKernel(), m, args, _) => CheckKernelOp(m, args);
    #[k::equation(owise)]
    clms_cell: (cell_ty, m, args, std) => CheckCellOp(cell_ty, m, args, std);
}

#[k::function(total, internal)]
pub fn CheckCellOp(
    ty: Term<CType>,
    m: Term<String>,
    args: Term<CTypeList>,
    std: Term<Bool>,
) -> Term<LedgerOpRes> {
    if m.eq::<String>("read") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(ty, false, false)
        } else {
            LedgerOpResCtor::LopErr("Cell.read expects 0 arguments")
        }
    } else if m.eq::<String>("write") {
        if CheckArg1(args, ty) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Cell.write argument type mismatch")
        }
    } else if m.eq::<String>("resetToDefault") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Cell.resetToDefault expects 0 arguments")
        }
    } else if std && m.eq::<String>("writeCoin") && IsSubType(ty, StdlibQualifiedCoinType()) {
        if CheckArg2(args, StdlibShieldedCoinType(), ShieldedRecipientType()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Cell.writeCoin argument type mismatch")
        }
    } else {
        LedgerOpResCtor::LopErr("unknown Cell ledger method")
    }
}

#[k::function(total, internal)]
pub fn CheckCounterOp(m: Term<String>, args: Term<CTypeList>) -> Term<LedgerOpRes> {
    if m.eq::<String>("read") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(Uint64Type(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Counter.read expects 0 arguments")
        }
    } else if m.eq::<String>("lessThan") {
        if CheckArg1(args, Uint64Type()) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Counter.lessThan expects 1 Uint<64> argument")
        }
    } else if m.eq::<String>("increment") || m.eq::<String>("decrement") {
        if CheckArg1(args, Uint16Type()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Counter increment/decrement expects 1 Uint<16> argument")
        }
    } else if m.eq::<String>("resetToDefault") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Counter.resetToDefault expects 0 arguments")
        }
    } else {
        LedgerOpResCtor::LopErr("unknown Counter ledger method")
    }
}

#[k::function(total, internal)]
pub fn CheckSetOp(
    et: Term<CType>,
    m: Term<String>,
    args: Term<CTypeList>,
    std: Term<Bool>,
) -> Term<LedgerOpRes> {
    if m.eq::<String>("isEmpty") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Set.isEmpty expects 0 arguments")
        }
    } else if m.eq::<String>("size") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(Uint64Type(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Set.size expects 0 arguments")
        }
    } else if m.eq::<String>("member") {
        if CheckArg1(args, et) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Set.member argument type mismatch")
        }
    } else if m.eq::<String>("insert") || m.eq::<String>("remove") {
        if CheckArg1(args, et) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Set.insert/remove argument type mismatch")
        }
    } else if m.eq::<String>("resetToDefault") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Set.resetToDefault expects 0 arguments")
        }
    } else if std && m.eq::<String>("insertCoin") && IsSubType(et, StdlibQualifiedCoinType()) {
        if CheckArg2(args, StdlibShieldedCoinType(), ShieldedRecipientType()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Set.insertCoin argument type mismatch")
        }
    } else {
        LedgerOpResCtor::LopErr("unknown Set ledger method")
    }
}

#[k::function(total, internal)]
pub fn CheckListOp(
    et: Term<CType>,
    m: Term<String>,
    args: Term<CTypeList>,
    std: Term<Bool>,
) -> Term<LedgerOpRes> {
    if m.eq::<String>("isEmpty") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("List.isEmpty expects 0 arguments")
        }
    } else if m.eq::<String>("length") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(Uint64Type(), false, false)
        } else {
            LedgerOpResCtor::LopErr("List.length expects 0 arguments")
        }
    } else if m.eq::<String>("head") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(StdlibMaybeType(et), false, false)
        } else {
            LedgerOpResCtor::LopErr("List.head expects 0 arguments")
        }
    } else if m.eq::<String>("pushFront") {
        if CheckArg1(args, et) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("List.pushFront argument type mismatch")
        }
    } else if m.eq::<String>("popFront") || m.eq::<String>("resetToDefault") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("List.popFront/resetToDefault expects 0 arguments")
        }
    } else if std && m.eq::<String>("pushFrontCoin") && IsSubType(et, StdlibQualifiedCoinType()) {
        if CheckArg2(args, StdlibShieldedCoinType(), ShieldedRecipientType()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("List.pushFrontCoin argument type mismatch")
        }
    } else {
        LedgerOpResCtor::LopErr("unknown List ledger method")
    }
}

#[k::function(total, internal)]
pub fn CheckMapOp(
    kt: Term<CType>,
    vt: Term<CType>,
    m: Term<String>,
    args: Term<CTypeList>,
    std: Term<Bool>,
) -> Term<LedgerOpRes> {
    if m.eq::<String>("isEmpty") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Map.isEmpty expects 0 arguments")
        }
    } else if m.eq::<String>("size") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(Uint64Type(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Map.size expects 0 arguments")
        }
    } else if m.eq::<String>("member") {
        if CheckArg1(args, kt) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("Map.member key type mismatch")
        }
    } else if m.eq::<String>("lookup") {
        if CheckArg1(args, kt) {
            LedgerOpResCtor::LopOk(vt, false, !IsValueType(vt))
        } else {
            LedgerOpResCtor::LopErr("Map.lookup key type mismatch")
        }
    } else if m.eq::<String>("insert") {
        if !IsValueType(vt) {
            LedgerOpResCtor::LopErr("Map.insert requires value-typed entries (use insertDefault for nested ADTs)")
        } else if CheckArg2(args, kt, vt) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Map.insert argument type mismatch")
        }
    } else if m.eq::<String>("insertDefault") || m.eq::<String>("remove") {
        if CheckArg1(args, kt) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Map.insertDefault/remove key type mismatch")
        }
    } else if m.eq::<String>("resetToDefault") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Map.resetToDefault expects 0 arguments")
        }
    } else if std && m.eq::<String>("insertCoin") && IsSubType(vt, StdlibQualifiedCoinType()) {
        if CheckArg3(args, kt, StdlibShieldedCoinType(), ShieldedRecipientType()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("Map.insertCoin argument type mismatch")
        }
    } else {
        LedgerOpResCtor::LopErr("unknown Map ledger method")
    }
}

#[k::function(total, internal)]
pub fn CheckMerkleOp(
    hist: Term<Bool>,
    et: Term<CType>,
    m: Term<String>,
    args: Term<CTypeList>,
    std: Term<Bool>,
) -> Term<LedgerOpRes> {
    if m.eq::<String>("isFull") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.isFull expects 0 arguments")
        }
    } else if m.eq::<String>("checkRoot") {
        if !std {
            LedgerOpResCtor::LopErr("MerkleTree.checkRoot requires CompactStandardLibrary")
        } else if CheckArg1(args, StdlibMerkleDigestType()) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.checkRoot expects MerkleTreeDigest")
        }
    } else if m.eq::<String>("insert") {
        if CheckArg1(args, et) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.insert argument type mismatch")
        }
    } else if m.eq::<String>("insertIndex") {
        if CheckArg2(args, et, Uint64Type()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.insertIndex argument type mismatch")
        }
    } else if m.eq::<String>("insertHash") {
        if CheckArg1(args, CTypeCtor::TBytes(32)) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.insertHash expects Bytes<32>")
        }
    } else if m.eq::<String>("insertHashIndex") {
        if CheckArg2(args, CTypeCtor::TBytes(32), Uint64Type()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.insertHashIndex expects (Bytes<32>, Uint<64>)")
        }
    } else if m.eq::<String>("insertIndexDefault") {
        if CheckArg1(args, Uint64Type()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.insertIndexDefault expects Uint<64>")
        }
    } else if m.eq::<String>("resetToDefault") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("MerkleTree.resetToDefault expects 0 arguments")
        }
    } else if hist && m.eq::<String>("resetHistory") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("HistoricMerkleTree.resetHistory expects 0 arguments")
        }
    } else {
        LedgerOpResCtor::LopErr("unknown MerkleTree ledger method")
    }
}

#[k::function(total, internal)]
pub fn CheckKernelOp(m: Term<String>, args: Term<CTypeList>) -> Term<LedgerOpRes> {
    if m.eq::<String>("self") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(StdlibContractAddressType(), false, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.self expects 0 arguments")
        }
    } else if m.eq::<String>("caller") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(StdlibMaybeType(StdlibPublicAddressType()), false, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.caller expects 0 arguments")
        }
    } else if m.eq::<String>("checkpoint") {
        if CheckArgCount0(args) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.checkpoint expects 0 arguments")
        }
    } else if m.eq::<String>("claimZswapNullifier")
        || m.eq::<String>("claimZswapCoinSpend")
        || m.eq::<String>("claimZswapCoinReceive")
    {
        if CheckArg1(args, CTypeCtor::TBytes(32)) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("kernel zswap op expects Bytes<32>")
        }
    } else if m.eq::<String>("claimContractCall") {
        if CheckArg3(args, CTypeCtor::TBytes(32), CTypeCtor::TBytes(32), CTypeCtor::TField()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.claimContractCall expects (Bytes<32>, Bytes<32>, Field)")
        }
    } else if m.eq::<String>("mintShielded") || m.eq::<String>("mintUnshielded") {
        if CheckArg2(args, CTypeCtor::TBytes(32), Uint64Type()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("kernel mint expects (Bytes<32>, Uint<64>)")
        }
    } else {
        CheckKernelUnshieldedOp(m, args)
    }
}

#[k::function(total, internal)]
pub fn CheckKernelUnshieldedOp(m: Term<String>, args: Term<CTypeList>) -> Term<LedgerOpRes> {
    if m.eq::<String>("claimUnshieldedCoinSpend") {
        if CheckArg3(args, StdlibTokenType(), StdlibPublicAddressType(), Uint128Type()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.claimUnshieldedCoinSpend argument type mismatch")
        }
    } else if m.eq::<String>("incUnshieldedOutputs") || m.eq::<String>("incUnshieldedInputs") {
        if CheckArg2(args, StdlibTokenType(), Uint128Type()) {
            LedgerOpResCtor::LopOk(UnitType(), true, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.incUnshielded* expects (TokenType, Uint<128>)")
        }
    } else if m.eq::<String>("balance") {
        if CheckArg1(args, StdlibTokenType()) {
            LedgerOpResCtor::LopOk(Uint128Type(), false, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.balance expects TokenType")
        }
    } else if m.eq::<String>("balanceLessThan") || m.eq::<String>("balanceGreaterThan") {
        if CheckArg2(args, StdlibTokenType(), Uint128Type()) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.balanceLessThan/GreaterThan expects (TokenType, Uint<128>)")
        }
    } else if m.eq::<String>("blockTimeLessThan") || m.eq::<String>("blockTimeGreaterThan") {
        if CheckArg1(args, Uint64Type()) {
            LedgerOpResCtor::LopOk(CTypeCtor::TBool(), false, false)
        } else {
            LedgerOpResCtor::LopErr("kernel.blockTime* expects Uint<64>")
        }
    } else {
        LedgerOpResCtor::LopErr("unknown Kernel method")
    }
}

// ============================================================================
// Runtime execution of ledger ADT operations
// ============================================================================

#[k::function(total, internal)]
pub fn UnitVal() -> Term<CVal> {
    CValCtor::VTuple(CValListCtor::ValNil())
}

#[k::function(total, internal)]
pub fn MakeMaybeVal(is_some: Term<Bool>, val: Term<CVal>) -> Term<CVal> {
    CValCtor::VStruct(CFieldValListCtor::FvCons(
        "is_some",
        CValCtor::VBool(is_some),
        CFieldValListCtor::FvCons("value", val, CFieldValListCtor::FvNil()),
    ))
}

#[k::function(total, internal)]
pub fn ExecAdtOp(
    adt_ty: Term<CType>,
    cur: Term<CVal>,
    m: Term<String>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecAdtOp;
    use CTypeCtor::*;
    use CValCtor::*;

    eao_counter: (TCounter(), VUint(n), m, args) => ExecCounterOp(n, m, args);
    eao_set: (TSet(_), VSet(xs), m, args) => ExecSetOp(xs, m, args);
    eao_list: (TList(et), VList(xs), m, args) => ExecListOp(et, xs, m, args);
    eao_map: (TMap(_, vt), VMap(es), m, args) => ExecMapOp(vt, es, m, args);
    eao_mt: (TMerkleTree(d, et), VMerkle(_, next, leaves, hist), m, args) =>
        ExecMerkleOp(d, et, next, leaves, hist, m, args);
    eao_hmt: (THistoricMerkleTree(d, et), VMerkle(_, next, leaves, hist), m, args) =>
        ExecMerkleOp(d, et, next, leaves, hist, m, args);
    eao_kernel: (TKernel(), VKernel(), m, _) => ExecKernelOp(m);
    #[k::equation(owise)]
    eao_cell: (cell_ty, cur, m, args) => ExecCellOp(cell_ty, cur, m, args);
}

#[k::function(total, internal)]
pub fn ExecCellOp(
    ty: Term<CType>,
    cur: Term<CVal>,
    m: Term<String>,
    args: Term<CValList>,
) -> Term<AdtExecRes> {
    if m.eq::<String>("read") {
        AdtExecResCtor::AerOk(cur, cur)
    } else if m.eq::<String>("resetToDefault") {
        AdtExecResCtor::AerOk(UnitVal(), DefaultVal(ty))
    } else if m.eq::<String>("write") {
        ExecCellWrite(args)
    } else {
        AdtExecResCtor::AerErr("unsupported Cell op at runtime")
    }
}

#[k::function(total, internal)]
pub fn ExecCellWrite(args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecCellWrite;
    use CValListCtor::*;
    use AdtExecResCtor::*;
    ecw_ok: ValCons(v, ValNil()) => AerOk(UnitVal(), v);
    #[k::equation(owise)]
    ecw_err: _ => AerErr("Cell.write expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecCounterOp(n: Term<Int>, m: Term<String>, args: Term<CValList>) -> Term<AdtExecRes> {
    if m.eq::<String>("read") {
        AdtExecResCtor::AerOk(CValCtor::VUint(n), CValCtor::VUint(n))
    } else if m.eq::<String>("resetToDefault") {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VUint(0))
    } else if m.eq::<String>("lessThan") {
        ExecCounterLessThan(n, args)
    } else if m.eq::<String>("increment") {
        ExecCounterInc(n, args)
    } else if m.eq::<String>("decrement") {
        ExecCounterDec(n, args)
    } else {
        AdtExecResCtor::AerErr("unknown Counter method")
    }
}

#[k::function(total, internal)]
pub fn ExecCounterLessThan(n: Term<Int>, args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecCounterLessThan;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    eclt_ok: (n, ValCons(VUint(t), ValNil())) => AerOk(VBool(n < t), VUint(n));
    #[k::equation(owise)]
    eclt_err: (_, _) => AerErr("Counter.lessThan expects Uint");
}

#[k::function(total, internal)]
pub fn ExecCounterInc(n: Term<Int>, args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecCounterInc;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    eci_ok: (n, ValCons(VUint(a), ValNil())) => ExecCounterIncCheck(n + a);
    #[k::equation(owise)]
    eci_err: (_, _) => AerErr("Counter.increment expects Uint");
}

#[k::function(total, internal)]
pub fn ExecCounterIncCheck(next: Term<Int>) -> Term<AdtExecRes> {
    if next > Pow2(64) - 1 {
        AdtExecResCtor::AerErr("Counter overflow")
    } else {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VUint(next))
    }
}

#[k::function(total, internal)]
pub fn ExecCounterDec(n: Term<Int>, args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecCounterDec;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    ecd_ok: (n, ValCons(VUint(a), ValNil())) => ExecCounterDecCheck(n - a);
    #[k::equation(owise)]
    ecd_err: (_, _) => AerErr("Counter.decrement expects Uint");
}

#[k::function(total, internal)]
pub fn ExecCounterDecCheck(next: Term<Int>) -> Term<AdtExecRes> {
    if next < 0 {
        AdtExecResCtor::AerErr("Counter underflow")
    } else {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VUint(next))
    }
}

#[k::function(total, internal)]
pub fn ExecSetOp(xs: Term<CValList>, m: Term<String>, args: Term<CValList>) -> Term<AdtExecRes> {
    if m.eq::<String>("isEmpty") {
        AdtExecResCtor::AerOk(CValCtor::VBool(ValListLen(xs) == 0), CValCtor::VSet(xs))
    } else if m.eq::<String>("size") {
        AdtExecResCtor::AerOk(CValCtor::VUint(ValListLen(xs)), CValCtor::VSet(xs))
    } else if m.eq::<String>("resetToDefault") {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VSet(CValListCtor::ValNil()))
    } else if m.eq::<String>("member") {
        ExecSetMember(xs, args)
    } else if m.eq::<String>("insert") {
        ExecSetInsert(xs, args)
    } else if m.eq::<String>("remove") {
        ExecSetRemove(xs, args)
    } else {
        AdtExecResCtor::AerErr("unsupported Set method at runtime")
    }
}

#[k::function(total, internal)]
pub fn ExecSetMember(xs: Term<CValList>, args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecSetMember;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    esm_ok: (xs, ValCons(v, ValNil())) => AerOk(VBool(SetHas(v, xs)), VSet(xs));
    #[k::equation(owise)]
    esm_err: (_, _) => AerErr("Set.member expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecSetInsert(xs: Term<CValList>, args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecSetInsert;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    esi_ok: (xs, ValCons(v, ValNil())) => AerOk(UnitVal(), VSet(SetInsertVal(v, xs)));
    #[k::equation(owise)]
    esi_err: (_, _) => AerErr("Set.insert expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecSetRemove(xs: Term<CValList>, args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecSetRemove;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    esr_ok: (xs, ValCons(v, ValNil())) => AerOk(UnitVal(), VSet(SetRemoveVal(v, xs)));
    #[k::equation(owise)]
    esr_err: (_, _) => AerErr("Set.remove expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecListOp(
    et: Term<CType>,
    xs: Term<CValList>,
    m: Term<String>,
    args: Term<CValList>,
) -> Term<AdtExecRes> {
    if m.eq::<String>("isEmpty") {
        AdtExecResCtor::AerOk(CValCtor::VBool(ValListLen(xs) == 0), CValCtor::VList(xs))
    } else if m.eq::<String>("length") {
        AdtExecResCtor::AerOk(CValCtor::VUint(ValListLen(xs)), CValCtor::VList(xs))
    } else if m.eq::<String>("head") {
        ExecListHead(et, xs)
    } else if m.eq::<String>("pushFront") {
        ExecListPush(xs, args)
    } else if m.eq::<String>("popFront") {
        ExecListPop(xs)
    } else if m.eq::<String>("resetToDefault") {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VList(CValListCtor::ValNil()))
    } else {
        AdtExecResCtor::AerErr("unsupported List method at runtime")
    }
}

#[k::function(total, internal)]
pub fn ExecListHead(et: Term<CType>, xs: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecListHead;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    elh_nil: (et, ValNil()) => AerOk(MakeMaybeVal(false, DefaultVal(et)), VList(ValNil()));
    elh_cons: (_, ValCons(h, t)) => AerOk(MakeMaybeVal(true, h), VList(ValCons(h, t)));
}

#[k::function(total, internal)]
pub fn ExecListPush(xs: Term<CValList>, args: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecListPush;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    elp_ok: (xs, ValCons(v, ValNil())) => AerOk(UnitVal(), VList(ValCons(v, xs)));
    #[k::equation(owise)]
    elp_err: (_, _) => AerErr("List.pushFront expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecListPop(xs: Term<CValList>) -> Term<AdtExecRes>;

k::equations! {
    for ExecListPop;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    elpop_nil: ValNil() => AerOk(UnitVal(), VList(ValNil()));
    elpop_cons: ValCons(_, t) => AerOk(UnitVal(), VList(t));
}

#[k::function(total, internal)]
pub fn ExecMapOp(
    vt: Term<CType>,
    es: Term<crate::semantics::values::CMapEntryList>,
    m: Term<String>,
    args: Term<CValList>,
) -> Term<AdtExecRes> {
    if m.eq::<String>("isEmpty") {
        AdtExecResCtor::AerOk(CValCtor::VBool(MapLen(es) == 0), CValCtor::VMap(es))
    } else if m.eq::<String>("size") {
        AdtExecResCtor::AerOk(CValCtor::VUint(MapLen(es)), CValCtor::VMap(es))
    } else if m.eq::<String>("resetToDefault") {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VMap(CMapEntryListCtor::MeNil()))
    } else if m.eq::<String>("member") {
        ExecMapMember(es, args)
    } else if m.eq::<String>("lookup") {
        ExecMapLookup(es, args)
    } else if m.eq::<String>("insert") {
        ExecMapInsert(es, args)
    } else if m.eq::<String>("insertDefault") {
        ExecMapInsertDefault(vt, es, args)
    } else if m.eq::<String>("remove") {
        ExecMapRemove(es, args)
    } else {
        AdtExecResCtor::AerErr("unsupported Map method at runtime")
    }
}

#[k::function(total, internal)]
pub fn ExecMapMember(
    es: Term<crate::semantics::values::CMapEntryList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMapMember;
    use CValListCtor::*;
    use AdtExecResCtor::*;
    emm_ok: (es, ValCons(k, ValNil())) => ExecMapMemberRes(MapGet(k, es), es);
    #[k::equation(owise)]
    emm_err: (_, _) => AerErr("Map.member expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecMapMemberRes(
    res: Term<OptVal>,
    es: Term<crate::semantics::values::CMapEntryList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMapMemberRes;
    use OptValCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emmr_no: (NoVal(), es) => AerOk(VBool(false), VMap(es));
    emmr_yes: (SomeVal(_), es) => AerOk(VBool(true), VMap(es));
}

#[k::function(total, internal)]
pub fn ExecMapLookup(
    es: Term<crate::semantics::values::CMapEntryList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMapLookup;
    use CValListCtor::*;
    use AdtExecResCtor::*;
    eml_ok: (es, ValCons(k, ValNil())) => ExecMapLookupRes(MapGet(k, es), es);
    #[k::equation(owise)]
    eml_err: (_, _) => AerErr("Map.lookup expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecMapLookupRes(
    res: Term<OptVal>,
    es: Term<crate::semantics::values::CMapEntryList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMapLookupRes;
    use OptValCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emlr_no: (NoVal(), _) => AerErr("Map.lookup key not found");
    emlr_yes: (SomeVal(v), es) => AerOk(v, VMap(es));
}

#[k::function(total, internal)]
pub fn ExecMapInsert(
    es: Term<crate::semantics::values::CMapEntryList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMapInsert;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emi_ok: (es, ValCons(k, ValCons(v, ValNil()))) => AerOk(UnitVal(), VMap(MapPut(k, v, es)));
    #[k::equation(owise)]
    emi_err: (_, _) => AerErr("Map.insert expects 2 arguments");
}

#[k::function(total, internal)]
pub fn ExecMapInsertDefault(
    vt: Term<CType>,
    es: Term<crate::semantics::values::CMapEntryList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMapInsertDefault;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emid_ok: (vt, es, ValCons(k, ValNil())) =>
        AerOk(UnitVal(), VMap(MapPut(k, DefaultVal(vt), es)));
    #[k::equation(owise)]
    emid_err: (_, _, _) => AerErr("Map.insertDefault expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecMapRemove(
    es: Term<crate::semantics::values::CMapEntryList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMapRemove;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emr_ok: (es, ValCons(k, ValNil())) => AerOk(UnitVal(), VMap(MapDel(k, es)));
    #[k::equation(owise)]
    emr_err: (_, _) => AerErr("Map.remove expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecMerkleOp(
    depth: Term<Int>,
    et: Term<CType>,
    next_idx: Term<Int>,
    leaves: Term<crate::semantics::values::CMapEntryList>,
    hist: Term<crate::semantics::values::CIntList>,
    m: Term<String>,
    args: Term<CValList>,
) -> Term<AdtExecRes> {
    if m.eq::<String>("isFull") {
        AdtExecResCtor::AerOk(
            CValCtor::VBool(next_idx >= Pow2(depth)),
            CValCtor::VMerkle(depth, next_idx, leaves, hist),
        )
    } else if m.eq::<String>("resetToDefault") {
        AdtExecResCtor::AerOk(
            UnitVal(),
            CValCtor::VMerkle(depth, 0, CMapEntryListCtor::MeNil(), CIntListCtor::IntNil()),
        )
    } else if m.eq::<String>("resetHistory") {
        AdtExecResCtor::AerOk(
            UnitVal(),
            CValCtor::VMerkle(depth, next_idx, leaves, CIntListCtor::IntNil()),
        )
    } else if m.eq::<String>("insert") || m.eq::<String>("insertHash") {
        ExecMerkleInsertNext(depth, next_idx, leaves, hist, args)
    } else if m.eq::<String>("insertIndex") || m.eq::<String>("insertHashIndex") {
        ExecMerkleInsertAt(depth, next_idx, leaves, hist, args)
    } else if m.eq::<String>("insertIndexDefault") {
        ExecMerkleInsertDefaultAt(depth, et, next_idx, leaves, hist, args)
    } else if m.eq::<String>("checkRoot") {
        ExecMerkleCheckRoot(depth, next_idx, leaves, hist, args)
    } else {
        AdtExecResCtor::AerErr("unsupported MerkleTree method at runtime")
    }
}

#[k::function(total, internal)]
pub fn ExecMerkleInsertNext(
    depth: Term<Int>,
    next_idx: Term<Int>,
    leaves: Term<crate::semantics::values::CMapEntryList>,
    hist: Term<crate::semantics::values::CIntList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMerkleInsertNext;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emin_ok: (d, n, ls, h, ValCons(v, ValNil())) =>
        ExecMerkleInsertNextChecked(d, n, MapPut(VUint(n), v, ls), h);
    #[k::equation(owise)]
    emin_err: (_, _, _, _, _) => AerErr("MerkleTree.insert expects 1 argument");
}

#[k::function(total, internal)]
pub fn ExecMerkleInsertNextChecked(
    d: Term<Int>,
    n: Term<Int>,
    ls: Term<crate::semantics::values::CMapEntryList>,
    h: Term<crate::semantics::values::CIntList>,
) -> Term<AdtExecRes> {
    if n >= Pow2(d) {
        AdtExecResCtor::AerErr("MerkleTree is full")
    } else {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VMerkle(d, n + 1, ls, h))
    }
}

#[k::function(total, internal)]
pub fn ExecMerkleInsertAt(
    depth: Term<Int>,
    next_idx: Term<Int>,
    leaves: Term<crate::semantics::values::CMapEntryList>,
    hist: Term<crate::semantics::values::CIntList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMerkleInsertAt;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emia_ok: (d, n, ls, h, ValCons(v, ValCons(VUint(idx), ValNil()))) =>
        ExecMerkleInsertAtChecked(d, n, idx, v, ls, h);
    #[k::equation(owise)]
    emia_err: (_, _, _, _, _) => AerErr("MerkleTree.insertIndex expects (value, index)");
}

#[k::function(total, internal)]
pub fn ExecMerkleInsertAtChecked(
    d: Term<Int>,
    n: Term<Int>,
    idx: Term<Int>,
    v: Term<CVal>,
    ls: Term<crate::semantics::values::CMapEntryList>,
    h: Term<crate::semantics::values::CIntList>,
) -> Term<AdtExecRes> {
    if idx < 0 || idx >= Pow2(d) {
        AdtExecResCtor::AerErr("MerkleTree index out of bounds")
    } else {
        AdtExecResCtor::AerOk(
            UnitVal(),
            CValCtor::VMerkle(d, CMaxInt(n, idx + 1), MapPut(CValCtor::VUint(idx), v, ls), h),
        )
    }
}

#[k::function(total, internal)]
pub fn ExecMerkleInsertDefaultAt(
    depth: Term<Int>,
    et: Term<CType>,
    next_idx: Term<Int>,
    leaves: Term<crate::semantics::values::CMapEntryList>,
    hist: Term<crate::semantics::values::CIntList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMerkleInsertDefaultAt;
    use CValListCtor::*;
    use CValCtor::*;
    use AdtExecResCtor::*;
    emida_ok: (d, et, n, ls, h, ValCons(VUint(idx), ValNil())) =>
        ExecMerkleInsertAtChecked(d, n, idx, DefaultVal(et), ls, h);
    #[k::equation(owise)]
    emida_err: (_, _, _, _, _, _) => AerErr("MerkleTree.insertIndexDefault expects Uint<64>");
}

#[k::function(total, internal)]
pub fn ExecMerkleCheckRoot(
    depth: Term<Int>,
    next_idx: Term<Int>,
    leaves: Term<crate::semantics::values::CMapEntryList>,
    hist: Term<crate::semantics::values::CIntList>,
    args: Term<CValList>,
) -> Term<AdtExecRes>;

k::equations! {
    for ExecMerkleCheckRoot;
    use CValListCtor::*;
    use CValCtor::*;
    use CFieldValListCtor::*;
    use AdtExecResCtor::*;
    emcr_ok: (d, n, ls, h, ValCons(VStruct(FvCons(_, VField(rt), FvNil())), ValNil())) =>
        AerOk(VBool(IntInList(rt, h)), VMerkle(d, n, ls, h));
    #[k::equation(owise)]
    emcr_err: (_, _, _, _, _) => AerErr("MerkleTree.checkRoot expects MerkleTreeDigest");
}

#[k::function(total, internal)]
pub fn ExecKernelOp(m: Term<String>) -> Term<AdtExecRes> {
    if m.eq::<String>("checkpoint")
        || m.eq::<String>("claimZswapNullifier")
        || m.eq::<String>("claimZswapCoinSpend")
        || m.eq::<String>("claimZswapCoinReceive")
        || m.eq::<String>("claimContractCall")
        || m.eq::<String>("mintShielded")
        || m.eq::<String>("mintUnshielded")
        || m.eq::<String>("claimUnshieldedCoinSpend")
        || m.eq::<String>("incUnshieldedOutputs")
        || m.eq::<String>("incUnshieldedInputs")
    {
        AdtExecResCtor::AerOk(UnitVal(), CValCtor::VKernel())
    } else if m.eq::<String>("self") {
        AdtExecResCtor::AerOk(DefaultVal(StdlibContractAddressType()), CValCtor::VKernel())
    } else if m.eq::<String>("caller") {
        AdtExecResCtor::AerOk(
            MakeMaybeVal(false, DefaultVal(StdlibPublicAddressType())),
            CValCtor::VKernel(),
        )
    } else if m.eq::<String>("balance") {
        AdtExecResCtor::AerOk(CValCtor::VUint(0), CValCtor::VKernel())
    } else if m.eq::<String>("balanceLessThan")
        || m.eq::<String>("balanceGreaterThan")
        || m.eq::<String>("blockTimeLessThan")
        || m.eq::<String>("blockTimeGreaterThan")
    {
        AdtExecResCtor::AerOk(CValCtor::VBool(false), CValCtor::VKernel())
    } else {
        AdtExecResCtor::AerErr("unknown Kernel method")
    }
}
