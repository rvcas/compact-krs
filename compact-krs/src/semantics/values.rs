//! Runtime values, semantic types, BLS12-381 `Fr` arithmetic, literal parsing,
//! subtyping, cast validation/evaluation, and pragma version checking for `compact-krs`.

use k::builtin::string::String;
use k::builtin::{Bool, Int, int, string};
use k::{KResult, Term};

use crate::lexical::{CompactId, CompactNat, CompactStr};
use crate::syntax::decls::{VerAtom, VerExpr};
use crate::syntax::types::{CompactType, CompactTypeElems};

k::sorts! {
    // Byte / integer list (used for `Bytes<n>` values and helpers).
    CIntList: KResult;
    // Runtime Compact values (also stored in `<result>`).
    CVal: KResult;
    CValList: KResult;
    // Semantic Compact types (`Uint` stores exact inclusive `max_val` in `0 .. 2^248 - 1`).
    CType: KResult;
    CTypeList: KResult;
    // Result wrappers.
    TypeOrErr: KResult;
    TypeListOrErr: KResult;
    ValOrErr: KResult;
    ValListOrErr: KResult;
    ErrOrOk: KResult;
    // Internal `(Int, Int)` pair for version bounds / helpers.
    IntPair: KResult;
}

#[k::constructors(sort = CIntList, result = k::KResult, internal)]
pub enum CIntListCtor {
    #[k::syntax("#intNil")]
    IntNil(),
    #[k::syntax("#intCons ( {head} , {tail} )")]
    IntCons { head: Int, tail: CIntList },
}

#[k::constructors(sort = CVal, result = k::KResult, internal)]
pub enum CValCtor {
    #[k::syntax("#vField ( {n} )")]
    VField { n: Int },
    #[k::syntax("#vUint ( {n} )")]
    VUint { n: Int },
    #[k::syntax("#vBool ( {b} )")]
    VBool { b: Bool },
    #[k::syntax("#vBytes ( {bs} )")]
    VBytes { bs: CIntList },
    #[k::syntax("#vTuple ( {elems} )")]
    VTuple { elems: CValList },
    #[k::syntax("#vNone")]
    VNone(),
}

#[k::constructors(sort = CValList, result = k::KResult, internal)]
pub enum CValListCtor {
    #[k::syntax("#valNil")]
    ValNil(),
    #[k::syntax("#valCons ( {head} , {tail} )")]
    ValCons { head: CVal, tail: CValList },
}

#[k::constructors(sort = CType, result = k::KResult, internal)]
pub enum CTypeCtor {
    #[k::syntax("#tField")]
    TField(),
    #[k::syntax("#tBool")]
    TBool(),
    /// Exact inclusive upper bound `max_val` (`Uint<n>` => `2^n - 1`, `Uint<0..m>` => `m - 1`).
    #[k::syntax("#tUint ( {max_val} )")]
    TUint { max_val: Int },
    #[k::syntax("#tBytes ( {len} )")]
    TBytes { len: Int },
    #[k::syntax("#tVector ( {len} , {elem} )")]
    TVector { len: Int, elem: CType },
    #[k::syntax("#tTuple ( {elems} )")]
    TTuple { elems: CTypeList },
    #[k::syntax("#tCounter")]
    TCounter(),
}

#[k::constructors(sort = CTypeList, result = k::KResult, internal)]
pub enum CTypeListCtor {
    #[k::syntax("#tyNil")]
    TyNil(),
    #[k::syntax("#tyCons ( {head} , {tail} )")]
    TyCons { head: CType, tail: CTypeList },
}

#[k::constructors(sort = TypeOrErr, result = k::KResult, internal)]
pub enum TypeOrErrCtor {
    #[k::syntax("#okTy ( {ty} )")]
    OkTy { ty: CType },
    #[k::syntax("#errTy ( {msg} )")]
    ErrTy { msg: String },
}

#[k::constructors(sort = TypeListOrErr, result = k::KResult, internal)]
pub enum TypeListOrErrCtor {
    #[k::syntax("#okTyList ( {tys} )")]
    OkTyList { tys: CTypeList },
    #[k::syntax("#errTyList ( {msg} )")]
    ErrTyList { msg: String },
}

#[k::constructors(sort = ValOrErr, result = k::KResult, internal)]
pub enum ValOrErrCtor {
    #[k::syntax("#okVal ( {val} )")]
    OkVal { val: CVal },
    #[k::syntax("#errVal ( {msg} )")]
    ErrVal { msg: String },
}

#[k::constructors(sort = ValListOrErr, result = k::KResult, internal)]
pub enum ValListOrErrCtor {
    #[k::syntax("#okValList ( {vals} )")]
    OkValList { vals: CValList },
    #[k::syntax("#errValList ( {msg} )")]
    ErrValList { msg: String },
}

#[k::constructors(sort = ErrOrOk, result = k::KResult, internal)]
pub enum ErrOrOkCtor {
    #[k::syntax("#ok")]
    OkUnit(),
    #[k::syntax("#err ( {msg} )")]
    ErrMsg { msg: String },
}

// ============================================================================
// BLS12-381 Fr arithmetic & Uint bounds constants
// ============================================================================

#[k::function(total, internal, hook = "STRING.token2string")]
pub fn IdToStr(tok: Term<CompactId>) -> Term<String>;

#[k::function(total, internal, hook = "STRING.token2string")]
pub fn NatToStr(tok: Term<CompactNat>) -> Term<String>;

#[k::function(total, internal, hook = "STRING.token2string")]
pub fn StrLitToRaw(tok: Term<CompactStr>) -> Term<String>;

#[k::function(total, internal, hook = "STRING.string2base")]
pub fn StrToBase(text: Term<String>, base: Term<Int>) -> Term<Int>;

/// BLS12-381 scalar field prime `p`.
#[k::function(total, internal)]
pub fn FrPrime() -> Term<Int> {
    StrToBase(
        "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001",
        16,
    )
}

/// Largest representable `Uint` value (`2^248 - 1`).
#[k::function(total, internal)]
pub fn MaxUintVal() -> Term<Int> {
    StrToBase(
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        16,
    )
}

#[k::function(total, assumed = "b >= 0", internal)]
pub fn Pow2(b: Term<Int>) -> Term<Int> {
    int::shift_left(1, b)
}

#[k::function(total, assumed = "modulus > 0", internal)]
pub fn ModPos(x: Term<Int>, modulus: Term<Int>) -> Term<Int> {
    int::rem_euclid(x, modulus)
}

#[k::function(total, internal)]
pub fn FrMod(x: Term<Int>) -> Term<Int> {
    ModPos(x, FrPrime())
}

#[k::function(total, internal)]
pub fn FrAdd(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    FrMod(a + b)
}

#[k::function(total, internal)]
pub fn FrSub(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    FrMod(a - b)
}

#[k::function(total, internal)]
pub fn FrMul(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    FrMod(a * b)
}

#[k::function(total, internal)]
pub fn FrNeg(a: Term<Int>) -> Term<Int> {
    FrMod(0 - a)
}

// ============================================================================
// Token conversion helpers (`CompactId`, `CompactNat`, `CompactStr`)
// ============================================================================

#[k::function(total, assumed = "substr bounds guarded by length >= 2", internal)]
pub fn ParseNatStr(s: Term<String>) -> Term<Int> {
    if string::length(s) >= 2 {
        ParseNatPrefixed(string::substr(s, 0, 2), string::substr(s, 2, string::length(s)), s)
    } else {
        StrToBase(s, 10)
    }
}

#[k::function(total, internal)]
pub fn ParseNatPrefixed(
    prefix: Term<String>,
    rest: Term<String>,
    full: Term<String>,
) -> Term<Int> {
    if prefix.eq::<String>("0x") || prefix.eq::<String>("0X") {
        StrToBase(rest, 16)
    } else {
        ParseNatPrefixedBinOct(prefix, rest, full)
    }
}

#[k::function(total, internal)]
pub fn ParseNatPrefixedBinOct(
    prefix: Term<String>,
    rest: Term<String>,
    full: Term<String>,
) -> Term<Int> {
    if prefix.eq::<String>("0b") || prefix.eq::<String>("0B") {
        StrToBase(rest, 2)
    } else if prefix.eq::<String>("0o") || prefix.eq::<String>("0O") {
        StrToBase(rest, 8)
    } else {
        StrToBase(full, 10)
    }
}

#[k::function(total, internal)]
pub fn ParseNat(n: Term<CompactNat>) -> Term<Int> {
    ParseNatStr(NatToStr(n))
}

/// Unescape a quoted `CompactStr` into a list of byte values (`0..255`).
#[k::function(total, assumed = "CompactStr token has surrounding quotes so length >= 2", internal)]
pub fn ParseStrBytes(s: Term<CompactStr>) -> Term<CIntList> {
    let raw = StrLitToRaw(s);
    let inner = string::substr(raw, 1, string::length(raw) - 1);
    UnescapeBytes(inner, 0, string::length(inner))
}

#[k::function(total, assumed = "0 <= i < len == length(s)", internal)]
pub fn UnescapeBytes(s: Term<String>, i: Term<Int>, len: Term<Int>) -> Term<CIntList> {
    if i >= len {
        CIntListCtor::IntNil()
    } else {
        UnescapeStep(s, i, len, string::substr(s, i, i + 1))
    }
}

#[k::function(total, assumed = "0 <= i < len == length(s) and ch is single char", internal)]
pub fn UnescapeStep(
    s: Term<String>,
    i: Term<Int>,
    len: Term<Int>,
    ch: Term<String>,
) -> Term<CIntList> {
    if string::ord(ch) == 92 && (i + 1) < len {
        CIntListCtor::IntCons(
            UnescapeChar(string::substr(s, i + 1, i + 2)),
            UnescapeBytes(s, i + 2, len),
        )
    } else {
        CIntListCtor::IntCons(string::ord(ch), UnescapeBytes(s, i + 1, len))
    }
}

#[k::function(total, assumed = "ch is a single-character string", internal)]
pub fn UnescapeChar(ch: Term<String>) -> Term<Int> {
    if ch.eq::<String>("n") {
        10
    } else if ch.eq::<String>("r") {
        13
    } else if ch.eq::<String>("t") {
        9
    } else if ch.eq::<String>("0") {
        0
    } else {
        string::ord(ch)
    }
}

// ============================================================================
// List helpers (`CIntList`, `CValList`, `CTypeList`)
// ============================================================================

#[k::function(total, internal)]
pub fn IntListLen(xs: Term<CIntList>) -> Term<Int>;

k::equations! {
    for IntListLen;
    use CIntListCtor::*;
    int_len_nil: IntNil() => 0;
    int_len_cons: IntCons(_, t) => 1 + IntListLen(t);
}

#[k::function(total, internal)]
pub fn IntListGet(xs: Term<CIntList>, idx: Term<Int>) -> Term<Int>;

k::equations! {
    for IntListGet;
    use CIntListCtor::*;
    int_get_zero: (IntCons(h, _), 0) => h;
    #[k::requires(n > 0)]
    int_get_succ: (IntCons(_, t), n) => IntListGet(t, n - 1);
    #[k::equation(owise)]
    int_get_oob: (_, _) => -1;
}

#[k::function(total, internal)]
pub fn ZeroBytes(n: Term<Int>) -> Term<CIntList> {
    if n <= 0 {
        CIntListCtor::IntNil()
    } else {
        CIntListCtor::IntCons(0, ZeroBytes(n - 1))
    }
}

#[k::function(total, internal)]
pub fn UnpackBytesLE(x: Term<Int>, n: Term<Int>) -> Term<CIntList> {
    if n <= 0 {
        CIntListCtor::IntNil()
    } else {
        CIntListCtor::IntCons(int::rem_euclid(x, 256), UnpackBytesLE(int::div_euclid(x, 256), n - 1))
    }
}

#[k::function(total, internal)]
pub fn PackBytesLE(bs: Term<CIntList>) -> Term<Int>;

k::equations! {
    for PackBytesLE;
    use CIntListCtor::*;
    pack_le_nil: IntNil() => 0;
    pack_le_cons: IntCons(h, t) => h + (256 * PackBytesLE(t));
}

#[k::function(total, internal)]
pub fn ValListLen(vs: Term<CValList>) -> Term<Int>;

k::equations! {
    for ValListLen;
    use CValListCtor::*;
    val_len_nil: ValNil() => 0;
    val_len_cons: ValCons(_, t) => 1 + ValListLen(t);
}

#[k::function(total, internal)]
pub fn ValListGet(vs: Term<CValList>, idx: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for ValListGet;
    use CValListCtor::*;
    use ValOrErrCtor::*;
    val_get_zero: (ValCons(h, _), 0) => OkVal(h);
    #[k::requires(n > 0)]
    val_get_succ: (ValCons(_, t), n) => ValListGet(t, n - 1);
    #[k::equation(owise)]
    val_get_oob: (_, _) => ErrVal("index out of bounds");
}

#[k::function(total, internal)]
pub fn RepeatVal(n: Term<Int>, v: Term<CVal>) -> Term<CValList> {
    if n <= 0 {
        CValListCtor::ValNil()
    } else {
        CValListCtor::ValCons(v, RepeatVal(n - 1, v))
    }
}

#[k::function(total, internal)]
pub fn TypeListLen(ts: Term<CTypeList>) -> Term<Int>;

k::equations! {
    for TypeListLen;
    use CTypeListCtor::*;
    ty_len_nil: TyNil() => 0;
    ty_len_cons: TyCons(_, t) => 1 + TypeListLen(t);
}

#[k::function(total, internal)]
pub fn TypeListGet(ts: Term<CTypeList>, idx: Term<Int>) -> Term<TypeOrErr>;

k::equations! {
    for TypeListGet;
    use CTypeListCtor::*;
    use TypeOrErrCtor::*;
    ty_get_zero: (TyCons(h, _), 0) => OkTy(h);
    #[k::requires(n > 0)]
    ty_get_succ: (TyCons(_, t), n) => TypeListGet(t, n - 1);
    #[k::equation(owise)]
    ty_get_oob: (_, _) => ErrTy("tuple index out of bounds");
}

// ============================================================================
// Type resolution (`CompactType` -> `TypeOrErr`)
// ============================================================================

#[k::function(total, internal)]
pub fn ResolveType(ty: Term<CompactType>) -> Term<TypeOrErr>;

k::equations! {
    for ResolveType;
    use crate::syntax::types::CompactTypeSyntax::*;
    use CTypeCtor::*;
    use TypeOrErrCtor::*;

    rt_field: TyField() => OkTy(TField());
    rt_bool: TyBool() => OkTy(TBool());
    rt_uint_bits: TyUintBits(b) => ResolveUintBits(ParseNat(b));
    rt_uint_range: TyUintRange(lo, hi) => ResolveUintRange(ParseNat(lo), ParseNat(hi));
    rt_bytes: TyBytes(len) => ResolveBytesLen(ParseNat(len));
    rt_vec: TyVector(len, elem) => ResolveVectorType(ParseNat(len), ResolveType(elem));
    rt_unit: TyUnit() => OkTy(TTuple(CTypeListCtor::TyNil()));
    rt_tuple: TyTuple(elems) => WrapTupleType(ResolveTypeElems(elems));
    rt_counter: TyCounter() => OkTy(TCounter());
}

#[k::function(total, internal)]
pub fn ResolveUintBits(bits: Term<Int>) -> Term<TypeOrErr> {
    if bits < 0 || bits > 248 {
        TypeOrErrCtor::ErrTy("Uint bit width exceeds maximum 248")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TUint(Pow2(bits) - 1))
    }
}

#[k::function(total, internal)]
pub fn ResolveUintRange(lo: Term<Int>, hi: Term<Int>) -> Term<TypeOrErr> {
    if lo != 0 {
        TypeOrErrCtor::ErrTy("Uint range lower bound must be 0")
    } else if hi <= 0 {
        TypeOrErrCtor::ErrTy("Uint range upper bound must be at least 1")
    } else if (hi - 1) > MaxUintVal() {
        TypeOrErrCtor::ErrTy("Uint range exceeds maximum 248-bit width")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TUint(hi - 1))
    }
}

#[k::function(total, internal)]
pub fn ResolveBytesLen(len: Term<Int>) -> Term<TypeOrErr> {
    if len < 0 || len > 16777216 {
        TypeOrErrCtor::ErrTy("Bytes length out of range")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TBytes(len))
    }
}

#[k::function(total, internal)]
pub fn ResolveVectorType(len: Term<Int>, elem: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for ResolveVectorType;
    use TypeOrErrCtor::*;
    rvt_err: (_, ErrTy(msg)) => ErrTy(msg);
    rvt_ok: (len, OkTy(et)) => ResolveVectorTypeOk(len, et);
}

#[k::function(total, internal)]
pub fn ResolveVectorTypeOk(len: Term<Int>, et: Term<CType>) -> Term<TypeOrErr> {
    if len < 0 || len > 16777216 {
        TypeOrErrCtor::ErrTy("Vector length out of range")
    } else if !IsValueType(et) {
        TypeOrErrCtor::ErrTy("Vector element must be a value type")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TVector(len, et))
    }
}

#[k::function(total, internal)]
pub fn ResolveTypeElems(es: Term<CompactTypeElems>) -> Term<TypeListOrErr>;

k::equations! {
    for ResolveTypeElems;
    use crate::syntax::types::CompactTypeElemsSyntax::*;
    use CTypeListCtor::*;
    use TypeListOrErrCtor::*;

    rte_cons: Cons(h, t) => ConsTypeOrErr(ResolveType(h), ResolveTypeElems(t));
    #[k::equation(owise)]
    rte_single: ty => ConsTypeOrErr(ResolveType(ty), OkTyList(TyNil()));
}

#[k::function(total, internal)]
pub fn ConsTypeOrErr(h: Term<TypeOrErr>, t: Term<TypeListOrErr>) -> Term<TypeListOrErr>;

k::equations! {
    for ConsTypeOrErr;
    use TypeOrErrCtor::*;
    use TypeListOrErrCtor::*;
    use CTypeListCtor::*;

    ctoe_err_h: (ErrTy(msg), _) => ErrTyList(msg);
    ctoe_err_t: (OkTy(_), ErrTyList(msg)) => ErrTyList(msg);
    ctoe_ok: (OkTy(ht), OkTyList(tt)) => OkTyList(TyCons(ht, tt));
}

#[k::function(total, internal)]
pub fn WrapTupleType(res: Term<TypeListOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapTupleType;
    use TypeListOrErrCtor::*;
    use TypeOrErrCtor::*;
    wtt_err: ErrTyList(msg) => ErrTy(msg);
    wtt_ok: OkTyList(ts) => WrapTupleTypeOk(ts);
}

#[k::function(total, internal)]
pub fn WrapTupleTypeOk(ts: Term<CTypeList>) -> Term<TypeOrErr> {
    if AllValueTypes(ts) {
        TypeOrErrCtor::OkTy(CTypeCtor::TTuple(ts))
    } else {
        TypeOrErrCtor::ErrTy("Tuple element must be a value type")
    }
}

#[k::function(total, internal)]
pub fn IsValueType(ty: Term<CType>) -> Term<Bool>;

k::equations! {
    for IsValueType;
    use CTypeCtor::*;
    ivt_counter: TCounter() => false;
    ivt_vec: TVector(_, e) => IsValueType(e);
    ivt_tuple: TTuple(ts) => AllValueTypes(ts);
    #[k::equation(owise)]
    ivt_other: _ => true;
}

#[k::function(total, internal)]
pub fn AllValueTypes(ts: Term<CTypeList>) -> Term<Bool>;

k::equations! {
    for AllValueTypes;
    use CTypeListCtor::*;
    avt_nil: TyNil() => true;
    avt_cons: TyCons(h, t) => IsValueType(h) && AllValueTypes(t);
}

#[k::function(total, internal)]
pub fn ResolveValueType(ty: Term<CompactType>) -> Term<TypeOrErr> {
    CheckValueType(ResolveType(ty))
}

#[k::function(total, internal)]
pub fn CheckValueType(res: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for CheckValueType;
    use TypeOrErrCtor::*;
    cvt_err: ErrTy(msg) => ErrTy(msg);
    cvt_ok: OkTy(t) => CheckValueTypeOk(t);
}

#[k::function(total, internal)]
pub fn CheckValueTypeOk(t: Term<CType>) -> Term<TypeOrErr> {
    if IsValueType(t) {
        TypeOrErrCtor::OkTy(t)
    } else {
        TypeOrErrCtor::ErrTy("ledger ADT type is not allowed in value position")
    }
}

// ============================================================================
// Subtyping, casting, default values, and value equality
// ============================================================================

#[k::function(total, internal)]
pub fn IsSubType(src: Term<CType>, dst: Term<CType>) -> Term<Bool>;

k::equations! {
    for IsSubType;
    use CTypeCtor::*;

    sub_field: (TField(), TField()) => true;
    sub_bool: (TBool(), TBool()) => true;
    sub_uint: (TUint(a), TUint(b)) => a <= b;
    sub_bytes: (TBytes(a), TBytes(b)) => a == b;
    sub_vec_vec: (TVector(n1, e1), TVector(n2, e2)) => (n1 == n2) && IsSubType(e1, e2);
    sub_vec_tup: (TVector(n, e), TTuple(ts)) => (n == TypeListLen(ts)) && AllSubTypeFrom(e, ts);
    sub_tup_vec: (TTuple(ts), TVector(n, e)) => (TypeListLen(ts) == n) && AllSubTypeTo(ts, e);
    sub_tup_tup: (TTuple(t1s), TTuple(t2s)) => TypeListSubType(t1s, t2s);
    #[k::equation(owise)]
    sub_false: (_, _) => false;
}

#[k::function(total, internal)]
pub fn AllSubTypeFrom(src: Term<CType>, dsts: Term<CTypeList>) -> Term<Bool>;

k::equations! {
    for AllSubTypeFrom;
    use CTypeListCtor::*;
    asf_nil: (_, TyNil()) => true;
    asf_cons: (s, TyCons(h, t)) => IsSubType(s, h) && AllSubTypeFrom(s, t);
}

#[k::function(total, internal)]
pub fn AllSubTypeTo(srcs: Term<CTypeList>, dst: Term<CType>) -> Term<Bool>;

k::equations! {
    for AllSubTypeTo;
    use CTypeListCtor::*;
    ast_nil: (TyNil(), _) => true;
    ast_cons: (TyCons(h, t), d) => IsSubType(h, d) && AllSubTypeTo(t, d);
}

#[k::function(total, internal)]
pub fn TypeListSubType(a: Term<CTypeList>, b: Term<CTypeList>) -> Term<Bool>;

k::equations! {
    for TypeListSubType;
    use CTypeListCtor::*;
    tls_nil: (TyNil(), TyNil()) => true;
    tls_cons: (TyCons(h1, t1), TyCons(h2, t2)) => IsSubType(h1, h2) && TypeListSubType(t1, t2);
    #[k::equation(owise)]
    tls_false: (_, _) => false;
}

/// Join two compatible types (e.g. ternary branches or equality operands).
#[k::function(total, internal)]
pub fn JoinTypes(a: Term<CType>, b: Term<CType>) -> Term<TypeOrErr>;

k::equations! {
    for JoinTypes;
    use CTypeCtor::*;
    use TypeOrErrCtor::*;

    jt_uint: (TUint(m1), TUint(m2)) => OkTy(TUint(CMaxInt(m1, m2)));
    #[k::equation(owise)]
    jt_other: (a, b) => JoinTypesOther(a, b);
}

#[k::function(total, internal)]
pub fn JoinTypesOther(a: Term<CType>, b: Term<CType>) -> Term<TypeOrErr> {
    if IsSubType(a, b) {
        TypeOrErrCtor::OkTy(b)
    } else if IsSubType(b, a) {
        TypeOrErrCtor::OkTy(a)
    } else {
        TypeOrErrCtor::ErrTy("incompatible types")
    }
}

#[k::function(total, internal)]
pub fn CMaxInt(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    if a >= b { a } else { b }
}

/// Static cast legality matching Compact (`compact-sema` + `compact-scheme`).
#[k::function(total, internal)]
pub fn CanCast(src: Term<CType>, dst: Term<CType>) -> Term<Bool>;

k::equations! {
    for CanCast;
    use CTypeCtor::*;

    cc_uint_field: (TUint(_), TField()) => true;
    cc_uint_uint: (TUint(_), TUint(_)) => true;
    cc_uint_bool: (TUint(_), TBool()) => true;
    cc_uint_bytes: (TUint(_), TBytes(_)) => true;
    cc_field_uint: (TField(), TUint(_)) => true;
    cc_field_bool: (TField(), TBool()) => true;
    cc_field_bytes: (TField(), TBytes(n)) => n <= 32;
    cc_bool_field: (TBool(), TField()) => true;
    cc_bool_uint: (TBool(), TUint(_)) => true;
    cc_bytes_field: (TBytes(n), TField()) => n <= 31;
    cc_bytes_uint: (TBytes(n), TUint(_)) => n <= 31;
    cc_bytes_vec: (TBytes(n), TVector(m, TUint(max))) => (n == m) && (max >= 255);
    cc_bytes_tup: (TBytes(n), TTuple(ts)) => (n == TypeListLen(ts)) && AllByteUnpackTargets(ts);
    cc_vec_bytes: (TVector(n, TUint(max)), TBytes(m)) => (n == m) && (max <= 255);
    cc_tup_bytes: (TTuple(ts), TBytes(m)) => (TypeListLen(ts) == m) && AllBytePackSources(ts);
    #[k::equation(owise)]
    cc_sub: (s, d) => IsSubType(s, d);
}

#[k::function(total, internal)]
pub fn AllByteUnpackTargets(ts: Term<CTypeList>) -> Term<Bool>;

k::equations! {
    for AllByteUnpackTargets;
    use CTypeListCtor::*;
    use CTypeCtor::*;
    abut_nil: TyNil() => true;
    abut_field: TyCons(TField(), t) => AllByteUnpackTargets(t);
    abut_uint: TyCons(TUint(m), t) => (m >= 255) && AllByteUnpackTargets(t);
    #[k::equation(owise)]
    abut_false: _ => false;
}

#[k::function(total, internal)]
pub fn AllBytePackSources(ts: Term<CTypeList>) -> Term<Bool>;

k::equations! {
    for AllBytePackSources;
    use CTypeListCtor::*;
    use CTypeCtor::*;
    abps_nil: TyNil() => true;
    abps_uint: TyCons(TUint(m), t) => (m <= 255) && AllBytePackSources(t);
    #[k::equation(owise)]
    abps_false: _ => false;
}

/// Default runtime value for `default<T>` and uninitialized ledger cells.
#[k::function(total, internal)]
pub fn DefaultVal(ty: Term<CType>) -> Term<CVal>;

k::equations! {
    for DefaultVal;
    use CTypeCtor::*;
    use CValCtor::*;

    dv_field: TField() => VField(0);
    dv_bool: TBool() => VBool(false);
    dv_uint: TUint(_) => VUint(0);
    dv_bytes: TBytes(n) => VBytes(ZeroBytes(n));
    dv_vec: TVector(n, e) => VTuple(RepeatVal(n, DefaultVal(e)));
    dv_tup: TTuple(ts) => VTuple(DefaultValList(ts));
    dv_counter: TCounter() => VUint(0);
}

#[k::function(total, internal)]
pub fn DefaultValList(ts: Term<CTypeList>) -> Term<CValList>;

k::equations! {
    for DefaultValList;
    use CTypeListCtor::*;
    use CValListCtor::*;
    dvl_nil: TyNil() => ValNil();
    dvl_cons: TyCons(h, t) => ValCons(DefaultVal(h), DefaultValList(t));
}

/// Runtime cast evaluation (`e as T`) with strict Compact range checks.
#[k::function(total, internal)]
pub fn EvalCast(val: Term<CVal>, dst: Term<CType>) -> Term<ValOrErr>;

k::equations! {
    for EvalCast;
    use CValCtor::*;
    use CTypeCtor::*;
    use ValOrErrCtor::*;

    ec_f_f: (VField(x), TField()) => OkVal(VField(x));
    ec_f_u: (VField(x), TUint(m)) => CastIntToUint(x, m);
    ec_f_b: (VField(x), TBool()) => OkVal(VBool(x != 0));
    ec_f_bytes: (VField(x), TBytes(n)) => CastIntToBytes(x, n);

    ec_u_f: (VUint(x), TField()) => OkVal(VField(FrMod(x)));
    ec_u_u: (VUint(x), TUint(m)) => CastIntToUint(x, m);
    ec_u_b: (VUint(x), TBool()) => OkVal(VBool(x != 0));
    ec_u_bytes: (VUint(x), TBytes(n)) => CastIntToBytes(x, n);

    ec_b_f: (VBool(true), TField()) => OkVal(VField(1));
    ec_b_f0: (VBool(false), TField()) => OkVal(VField(0));
    ec_b_u1: (VBool(true), TUint(m)) => CastIntToUint(1, m);
    ec_b_u0: (VBool(false), TUint(m)) => CastIntToUint(0, m);
    ec_b_b: (VBool(b), TBool()) => OkVal(VBool(b));

    ec_bytes_bytes: (VBytes(bs), TBytes(n)) => CheckBytesLen(bs, n);
    ec_bytes_f: (VBytes(bs), TField()) => OkVal(VField(FrMod(PackBytesLE(bs))));
    ec_bytes_u: (VBytes(bs), TUint(m)) => CastIntToUint(PackBytesLE(bs), m);
    ec_bytes_vec: (VBytes(bs), TVector(_, e)) => WrapValList(BytesToValsUniform(bs, e));
    ec_bytes_tup: (VBytes(bs), TTuple(ts)) => WrapValList(BytesToValsTuple(bs, ts));

    ec_tup_bytes: (VTuple(vs), TBytes(n)) => PackValsToBytes(vs, n);
    ec_tup_vec: (VTuple(vs), TVector(_, e)) => WrapValList(CastValListUniform(vs, e));
    ec_tup_tup: (VTuple(vs), TTuple(ts)) => WrapValList(CastValListTuple(vs, ts));

    #[k::equation(owise)]
    ec_fail: (_, _) => ErrVal("invalid runtime cast");
}

#[k::function(total, internal)]
pub fn CastIntToUint(x: Term<Int>, max_val: Term<Int>) -> Term<ValOrErr> {
    if x >= 0 && x <= max_val {
        ValOrErrCtor::OkVal(CValCtor::VUint(x))
    } else {
        ValOrErrCtor::ErrVal("value out of Uint range")
    }
}

#[k::function(total, internal)]
pub fn CastIntToBytes(x: Term<Int>, n: Term<Int>) -> Term<ValOrErr> {
    if n == 0 {
        ValOrErrCtor::OkVal(CValCtor::VBytes(CIntListCtor::IntNil()))
    } else if n <= 31 {
        CastIntToBytesSmall(x, n)
    } else {
        ValOrErrCtor::OkVal(CValCtor::VBytes(UnpackBytesLE(x, n)))
    }
}

#[k::function(total, internal)]
pub fn CastIntToBytesSmall(x: Term<Int>, n: Term<Int>) -> Term<ValOrErr> {
    if x >= 0 && x < Pow2(n * 8) {
        ValOrErrCtor::OkVal(CValCtor::VBytes(UnpackBytesLE(x, n)))
    } else {
        ValOrErrCtor::ErrVal("value does not fit in Bytes<n>")
    }
}

#[k::function(total, internal)]
pub fn CheckBytesLen(bs: Term<CIntList>, n: Term<Int>) -> Term<ValOrErr> {
    if IntListLen(bs) == n {
        ValOrErrCtor::OkVal(CValCtor::VBytes(bs))
    } else {
        ValOrErrCtor::ErrVal("Bytes length mismatch")
    }
}

#[k::function(total, internal)]
pub fn WrapValList(res: Term<ValListOrErr>) -> Term<ValOrErr>;

k::equations! {
    for WrapValList;
    use ValListOrErrCtor::*;
    use ValOrErrCtor::*;
    use CValCtor::*;
    wvl_err: ErrValList(msg) => ErrVal(msg);
    wvl_ok: OkValList(vs) => OkVal(VTuple(vs));
}

#[k::function(total, internal)]
pub fn ConsValOrErr(h: Term<ValOrErr>, t: Term<ValListOrErr>) -> Term<ValListOrErr>;

k::equations! {
    for ConsValOrErr;
    use ValOrErrCtor::*;
    use ValListOrErrCtor::*;
    use CValListCtor::*;
    cvoe_eh: (ErrVal(msg), _) => ErrValList(msg);
    cvoe_et: (OkVal(_), ErrValList(msg)) => ErrValList(msg);
    cvoe_ok: (OkVal(hv), OkValList(tv)) => OkValList(ValCons(hv, tv));
}

#[k::function(total, internal)]
pub fn BytesToValsUniform(bs: Term<CIntList>, ty: Term<CType>) -> Term<ValListOrErr>;

k::equations! {
    for BytesToValsUniform;
    use CIntListCtor::*;
    use CValCtor::*;
    use CValListCtor::*;
    use ValListOrErrCtor::*;
    btvu_nil: (IntNil(), _) => OkValList(ValNil());
    btvu_cons: (IntCons(b, t), ty) => ConsValOrErr(EvalCast(VUint(b), ty), BytesToValsUniform(t, ty));
}

#[k::function(total, internal)]
pub fn BytesToValsTuple(bs: Term<CIntList>, ts: Term<CTypeList>) -> Term<ValListOrErr>;

k::equations! {
    for BytesToValsTuple;
    use CIntListCtor::*;
    use CTypeListCtor::*;
    use CValCtor::*;
    use CValListCtor::*;
    use ValListOrErrCtor::*;
    btvt_nil: (IntNil(), TyNil()) => OkValList(ValNil());
    btvt_cons: (IntCons(b, bt), TyCons(ty, tt)) =>
        ConsValOrErr(EvalCast(VUint(b), ty), BytesToValsTuple(bt, tt));
    #[k::equation(owise)]
    btvt_err: (_, _) => ErrValList("Bytes-to-Tuple length mismatch");
}

#[k::function(total, internal)]
pub fn CastValListUniform(vs: Term<CValList>, ty: Term<CType>) -> Term<ValListOrErr>;

k::equations! {
    for CastValListUniform;
    use CValListCtor::*;
    use ValListOrErrCtor::*;
    cvlu_nil: (ValNil(), _) => OkValList(ValNil());
    cvlu_cons: (ValCons(h, t), ty) => ConsValOrErr(EvalCast(h, ty), CastValListUniform(t, ty));
}

#[k::function(total, internal)]
pub fn CastValListTuple(vs: Term<CValList>, ts: Term<CTypeList>) -> Term<ValListOrErr>;

k::equations! {
    for CastValListTuple;
    use CValListCtor::*;
    use CTypeListCtor::*;
    use ValListOrErrCtor::*;
    cvlt_nil: (ValNil(), TyNil()) => OkValList(ValNil());
    cvlt_cons: (ValCons(h, vt), TyCons(ty, tt)) =>
        ConsValOrErr(EvalCast(h, ty), CastValListTuple(vt, tt));
    #[k::equation(owise)]
    cvlt_err: (_, _) => ErrValList("Tuple cast arity mismatch");
}

#[k::function(total, internal)]
pub fn PackValsToBytes(vs: Term<CValList>, n: Term<Int>) -> Term<ValOrErr> {
    if ValListLen(vs) != n {
        ValOrErrCtor::ErrVal("Bytes pack length mismatch")
    } else {
        PackValsToBytesGo(vs)
    }
}

#[k::function(total, internal)]
pub fn PackValsToBytesGo(vs: Term<CValList>) -> Term<ValOrErr>;

k::equations! {
    for PackValsToBytesGo;
    use CValListCtor::*;
    use CValCtor::*;
    use CIntListCtor::*;
    use ValOrErrCtor::*;

    pvbg_nil: ValNil() => OkVal(VBytes(IntNil()));
    pvbg_cons: ValCons(VUint(b), t) => PackByteStep(b, PackValsToBytesGo(t));
    #[k::equation(owise)]
    pvbg_err: _ => ErrVal("expected byte Uint<8> element");
}

#[k::function(total, internal)]
pub fn PackByteStep(b: Term<Int>, rest: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for PackByteStep;
    use ValOrErrCtor::*;
    use CValCtor::*;
    use CIntListCtor::*;

    pbs_err: (_, ErrVal(msg)) => ErrVal(msg);
    pbs_ok: (b, OkVal(VBytes(bs))) => PackByteCheck(b, bs);
    #[k::equation(owise)]
    pbs_other: (_, _) => ErrVal("internal byte pack error");
}

#[k::function(total, internal)]
pub fn PackByteCheck(b: Term<Int>, bs: Term<CIntList>) -> Term<ValOrErr> {
    if b >= 0 && b <= 255 {
        ValOrErrCtor::OkVal(CValCtor::VBytes(CIntListCtor::IntCons(b, bs)))
    } else {
        ValOrErrCtor::ErrVal("byte value out of 0..255 range")
    }
}

/// Structural value equality across all M2.1 value types.
#[k::function(total, internal)]
pub fn ValEq(a: Term<CVal>, b: Term<CVal>) -> Term<Bool>;

k::equations! {
    for ValEq;
    use CValCtor::*;
    veq_f: (VField(x), VField(y)) => x == y;
    veq_u: (VUint(x), VUint(y)) => x == y;
    veq_b: (VBool(x), VBool(y)) => x == y;
    veq_bs: (VBytes(x), VBytes(y)) => IntListEq(x, y);
    veq_tup: (VTuple(x), VTuple(y)) => ValListEq(x, y);
    veq_none: (VNone(), VNone()) => true;
    #[k::equation(owise)]
    veq_false: (_, _) => false;
}

#[k::function(total, internal)]
pub fn IntListEq(a: Term<CIntList>, b: Term<CIntList>) -> Term<Bool>;

k::equations! {
    for IntListEq;
    use CIntListCtor::*;
    ileq_nil: (IntNil(), IntNil()) => true;
    ileq_cons: (IntCons(h1, t1), IntCons(h2, t2)) => (h1 == h2) && IntListEq(t1, t2);
    #[k::equation(owise)]
    ileq_false: (_, _) => false;
}

#[k::function(total, internal)]
pub fn ValListEq(a: Term<CValList>, b: Term<CValList>) -> Term<Bool>;

k::equations! {
    for ValListEq;
    use CValListCtor::*;
    vleq_nil: (ValNil(), ValNil()) => true;
    vleq_cons: (ValCons(h1, t1), ValCons(h2, t2)) => ValEq(h1, h2) && ValListEq(t1, t2);
    #[k::equation(owise)]
    vleq_false: (_, _) => false;
}

// ============================================================================
// Pragma version checking (matching `compact-sema/src/pragma.rs`)
// ============================================================================

#[k::function(total, internal)]
pub fn CheckPragma(name: Term<CompactId>, ver: Term<VerExpr>) -> Term<ErrOrOk> {
    CheckPragmaStr(IdToStr(name), ver)
}

#[k::function(total, internal)]
pub fn CheckPragmaStr(name: Term<String>, ver: Term<VerExpr>) -> Term<ErrOrOk> {
    if name.eq::<String>("language_version") {
        CheckPragmaResult(EvalVerExpr(ver, 0, 28, 0))
    } else if name.eq::<String>("compiler_version") {
        CheckPragmaResult(EvalVerExpr(ver, 0, 36, 108))
    } else {
        ErrOrOkCtor::ErrMsg("unrecognized pragma setting")
    }
}

#[k::function(total, internal)]
pub fn CheckPragmaResult(ok: Term<Bool>) -> Term<ErrOrOk> {
    if ok {
        ErrOrOkCtor::OkUnit()
    } else {
        ErrOrOkCtor::ErrMsg("pragma version constraint not satisfied")
    }
}

#[k::function(total, internal)]
pub fn EvalVerExpr(e: Term<VerExpr>, mj: Term<Int>, mn: Term<Int>, pt: Term<Int>) -> Term<Bool>;

k::equations! {
    for EvalVerExpr;
    use crate::syntax::decls::VerExprSyntax::*;

    eve_or: (VerOr(l, r), mj, mn, pt) => EvalVerExpr(l, mj, mn, pt) || EvalVerExpr(r, mj, mn, pt);
    eve_and: (VerAnd(l, r), mj, mn, pt) => EvalVerExpr(l, mj, mn, pt) && EvalVerExpr(r, mj, mn, pt);
    eve_not: (VerNot(a), mj, mn, pt) => !VerAtomExact(a, mj, mn, pt);
    eve_lt: (VerLt(a), mj, mn, pt) => VerCmpLower(a, mj, mn, pt) < 0;
    eve_le: (VerLe(a), mj, mn, pt) => VerCmpUpper(a, mj, mn, pt) <= 0;
    eve_gt: (VerGt(a), mj, mn, pt) => VerCmpUpper(a, mj, mn, pt) > 0;
    eve_ge: (VerGe(a), mj, mn, pt) => VerCmpLower(a, mj, mn, pt) >= 0;
    #[k::equation(owise)]
    eve_atom: (a, mj, mn, pt) => VerAtomExact(a, mj, mn, pt);
}

#[k::function(total, internal)]
pub fn VerAtomExact(a: Term<VerAtom>, mj: Term<Int>, mn: Term<Int>, pt: Term<Int>) -> Term<Bool>;

k::equations! {
    for VerAtomExact;
    use crate::syntax::decls::VerAtomSyntax::*;
    vae_1: (Ver1(a), mj, _, _) => mj == ParseNat(a);
    vae_2: (Ver2(a, b), mj, mn, _) => (mj == ParseNat(a)) && (mn == ParseNat(b));
    vae_3: (Ver3(a, b, c), mj, mn, pt) =>
        (mj == ParseNat(a)) && (mn == ParseNat(b)) && (pt == ParseNat(c));
}

#[k::function(total, internal)]
pub fn CmpTuple3(
    a1: Term<Int>,
    a2: Term<Int>,
    a3: Term<Int>,
    b1: Term<Int>,
    b2: Term<Int>,
    b3: Term<Int>,
) -> Term<Int> {
    if a1 != b1 {
        if a1 < b1 { -1 } else { 1 }
    } else if a2 != b2 {
        if a2 < b2 { -1 } else { 1 }
    } else if a3 != b3 {
        if a3 < b3 { -1 } else { 1 }
    } else {
        0
    }
}

/// Compare `(mj, mn, pt)` against `a.lower_bound()`.
#[k::function(total, internal)]
pub fn VerCmpLower(a: Term<VerAtom>, mj: Term<Int>, mn: Term<Int>, pt: Term<Int>) -> Term<Int>;

k::equations! {
    for VerCmpLower;
    use crate::syntax::decls::VerAtomSyntax::*;
    vcl_1: (Ver1(x), mj, mn, pt) => CmpTuple3(mj, mn, pt, ParseNat(x), 0, 0);
    vcl_2: (Ver2(x, y), mj, mn, pt) => CmpTuple3(mj, mn, pt, ParseNat(x), ParseNat(y), 0);
    vcl_3: (Ver3(x, y, z), mj, mn, pt) =>
        CmpTuple3(mj, mn, pt, ParseNat(x), ParseNat(y), ParseNat(z));
}

/// Compare `(mj, mn, pt)` against `a.upper_bound()` (`999999999` acts as `+inf` for wildcard components).
#[k::function(total, internal)]
pub fn VerCmpUpper(a: Term<VerAtom>, mj: Term<Int>, mn: Term<Int>, pt: Term<Int>) -> Term<Int>;

k::equations! {
    for VerCmpUpper;
    use crate::syntax::decls::VerAtomSyntax::*;
    vcu_1: (Ver1(x), mj, mn, pt) => CmpTuple3(mj, mn, pt, ParseNat(x), 999999999, 999999999);
    vcu_2: (Ver2(x, y), mj, mn, pt) => CmpTuple3(mj, mn, pt, ParseNat(x), ParseNat(y), 999999999);
    vcu_3: (Ver3(x, y, z), mj, mn, pt) =>
        CmpTuple3(mj, mn, pt, ParseNat(x), ParseNat(y), ParseNat(z));
}
