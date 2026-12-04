//! `Byte` and `Bytes<n>` value encoding, decoding, list utilities, and pure
//! evaluation helpers for all M1.2 byte instructions.

use k::Term;
use k::builtin::{Bool, Int, Map, int, string};

use crate::semantics::curves::{
    CurveFromBytes, CurveToBytes, DecodeCurveTypedFrs, EncodeCurveVal,
};
use crate::semantics::eval::{BoolToInt, ResolveOp};
use crate::semantics::field::{
    BYTES_PER_FIELD_ELEMENT, FR_BYTES, FR_STORED_BITS, FrAdd, FrMul, MAX_BYTES_LEN, Pow2,
};
use crate::semantics::{
    AppendIntList, IntList, IntListCtor, IntsOrErr, IntsOrErrCtor, OpQueue, OpQueueCtor,
    OpQueueLen, RtType, RtTypeCtor, StrList, StrListCtor, ValOrErr, ValOrErrCtor, ZkirVal,
    ZkirValCtor,
};

// ---------------------------------------------------------------------------
// IntList & StrList helpers
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn IntListLen(xs: Term<IntList>) -> Term<Int>;

k::equations! {
    for IntListLen;
    use IntListCtor::*;

    il_len_nil:  Nil() => 0;
    il_len_cons: Cons(_, t) => 1 + IntListLen(t);
}

#[k::function(total, internal)]
pub fn StrListLen(xs: Term<StrList>) -> Term<Int>;

k::equations! {
    for StrListLen;
    use StrListCtor::*;

    sl_len_nil:  Nil() => 0;
    sl_len_cons: Cons(_, t) => 1 + StrListLen(t);
}

#[k::function(total, internal)]
pub fn IntListEq(a: Term<IntList>, b: Term<IntList>) -> Term<Bool>;

k::equations! {
    for IntListEq;
    use IntListCtor::*;

    il_eq_nil:  (Nil(), Nil()) => true;
    il_eq_cons: (Cons(x, xs), Cons(y, ys)) => x == y && IntListEq(xs, ys);

    #[k::equation(owise)]
    il_eq_diff: (_, _) => false;
}

#[k::function(total, internal)]
pub fn ReverseIntList(xs: Term<IntList>, acc: Term<IntList>) -> Term<IntList>;

k::equations! {
    for ReverseIntList;
    use IntListCtor::*;

    rev_il_nil:  (Nil(), acc) => acc;
    rev_il_cons: (Cons(h, t), acc) => ReverseIntList(t, Cons(h, acc));
}

#[k::function(total, internal)]
pub fn TakeIntList(n: Term<Int>, xs: Term<IntList>) -> Term<IntList>;

k::equations! {
    for TakeIntList;
    use IntListCtor::*;

    #[k::requires(n <= 0)]
    take_il_zero: (n, _) => Nil();

    #[k::requires(n > 0)]
    take_il_nil:  (n, Nil()) => Nil();

    #[k::requires(n > 0)]
    take_il_cons: (n, Cons(h, t)) => Cons(h, TakeIntList(n - 1, t));
}

#[k::function(total, internal)]
pub fn DropIntList(n: Term<Int>, xs: Term<IntList>) -> Term<IntList>;

k::equations! {
    for DropIntList;
    use IntListCtor::*;

    #[k::requires(n <= 0)]
    drop_il_zero: (n, xs) => xs;

    #[k::requires(n > 0)]
    drop_il_nil:  (n, Nil()) => Nil();

    #[k::requires(n > 0)]
    drop_il_cons: (n, Cons(_, t)) => DropIntList(n - 1, t);
}

#[k::function(total, assumed = "only called with 0 <= idx < IntListLen(xs)", internal)]
pub fn NthIntList(idx: Term<Int>, xs: Term<IntList>) -> Term<Int>;

k::equations! {
    for NthIntList;
    use IntListCtor::*;

    nth_il_empty: (_, Nil()) => -1;

    #[k::requires(idx <= 0)]
    nth_il_zero:  (idx, Cons(h, _)) => h;

    #[k::requires(idx > 0)]
    nth_il_step:  (idx, Cons(_, t)) => NthIntList(idx - 1, t);
}

#[k::function(total, internal)]
pub fn MinChunk(a: Term<Int>, b: Term<Int>) -> Term<Int> {
    if a <= b { a } else { b }
}

// ---------------------------------------------------------------------------
// Multi-limb encoding & decoding for Native, Bool, Byte, Bytes<n>
// ---------------------------------------------------------------------------

/// `ceil(n / 31)` for `n >= 1`.
#[k::function(total, assumed = "n >= 1", internal)]
pub fn BytesEncodedLen(n: Term<Int>) -> Term<Int> {
    int::div_euclid(n + BYTES_PER_FIELD_ELEMENT - 1, BYTES_PER_FIELD_ELEMENT)
}

#[k::function(total, internal)]
pub fn EncodedLen(ty: Term<RtType>) -> Term<Int>;

k::equations! {
    for EncodedLen;
    use RtTypeCtor::*;

    enclen_native:   TNative() => 1;
    enclen_bool:     TBool() => 1;
    enclen_byte:     TByte() => 1;
    enclen_bytes:    TBytes(n) => BytesEncodedLen(n);
    enclen_jj_pt:    TJubjubPoint() => 2;
    enclen_jj_s:     TJubjubScalar() => 1;
    enclen_k256_pt:  TSecp256k1Point() => 5;
    enclen_k256_b:   TSecp256k1Base() => 2;
    enclen_k256_s:   TSecp256k1Scalar() => 2;
    enclen_p256_pt:  TSecp256r1Point() => 5;
    enclen_p256_b:   TSecp256r1Base() => 2;
    enclen_p256_s:   TSecp256r1Scalar() => 2;
    enclen_25519_pt: TCurve25519Point() => 4;
    enclen_25519_b:  TCurve25519Base() => 2;
    enclen_25519_s:  TCurve25519Scalar() => 2;
}

/// Convert non-negative integer `val` into `count` little-endian bytes (`0..=255`).
#[k::function(total, assumed = "count >= 0 and val >= 0", internal)]
pub fn IntToLeBytes(val: Term<Int>, count: Term<Int>) -> Term<IntList> {
    if count <= 0 {
        IntListCtor::Nil()
    } else {
        IntListCtor::Cons(
            int::rem_euclid(val, 256),
            IntToLeBytes(int::div_euclid(val, 256), count - 1),
        )
    }
}

/// Pack a short byte list (`<= 31` bytes) into a canonical `Fr` integer (little-endian).
#[k::function(total, internal)]
pub fn LeBytesToInt(bs: Term<IntList>, mult: Term<Int>, acc: Term<Int>) -> Term<Int>;

k::equations! {
    for LeBytesToInt;
    use IntListCtor::*;

    le_b2i_nil:  (Nil(), _, acc) => acc;
    le_b2i_cons: (Cons(b, t), mult, acc) => LeBytesToInt(t, mult * 256, acc + b * mult);
}

/// Interpret an arbitrary-length byte list as a little-endian integer reduced modulo `FrModulus()`.
#[k::function(total, internal)]
pub fn LeBytesToIntMod(bs: Term<IntList>, mult: Term<Int>, acc: Term<Int>) -> Term<Int>;

k::equations! {
    for LeBytesToIntMod;
    use IntListCtor::*;

    le_b2im_nil:  (Nil(), _, acc) => acc;
    le_b2im_cons: (Cons(b, t), mult, acc) =>
        LeBytesToIntMod(t, FrMul(mult, 256), FrAdd(acc, FrMul(b, mult)));
}

/// Pack a byte list into consecutive 31-byte little-endian `Fr` chunks.
#[k::function(total, assumed = "DropIntList strictly shrinks non-empty lists", internal)]
pub fn PackBytesChunks(bs: Term<IntList>) -> Term<IntList>;

k::equations! {
    for PackBytesChunks;
    use IntListCtor::*;

    pack_bc_nil: Nil() => Nil();
    pack_bc_ne:  Cons(h, t) => Cons(
        LeBytesToInt(TakeIntList(BYTES_PER_FIELD_ELEMENT, Cons(h, t)), 1, 0),
        PackBytesChunks(DropIntList(BYTES_PER_FIELD_ELEMENT, Cons(h, t))),
    );
}

/// Encode any runtime `ZkirVal` into its canonical list of `Fr` elements.
#[k::function(total, internal)]
pub fn EncodeVal(val: Term<ZkirVal>) -> Term<IntList>;

k::equations! {
    for EncodeVal;
    use ZkirValCtor::*;
    use IntListCtor::*;

    encode_val_native: VNative(x) => Cons(x, Nil());
    encode_val_bool:   VBool(b) => Cons(BoolToInt(b), Nil());
    encode_val_byte:   VByte(b) => Cons(b, Nil());
    encode_val_bytes:  VBytes(bs) => PackBytesChunks(bs);

    #[k::equation(owise)]
    encode_val_curve: v => EncodeCurveVal(v);
}

#[k::function(total, internal)]
pub fn EvalEncode(v: Term<ValOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for EvalEncode;
    use ValOrErrCtor::*;
    use IntsOrErrCtor::*;

    eval_enc_err: ErrVal(msg) => ErrInts(msg);
    eval_enc_ok:  OkVal(val) => OkInts(EncodeVal(val));
}

/// Decode a list of canonical `Fr` elements according to `ty` (enforcing canonical bounds).
#[k::function(total, internal)]
pub fn DecodeTypedFrs(ty: Term<RtType>, xs: Term<IntList>) -> Term<ValOrErr>;

k::equations! {
    for DecodeTypedFrs;
    use RtTypeCtor::*;
    use ZkirValCtor::*;
    use IntListCtor::*;
    use ValOrErrCtor::*;

    decode_frs_native: (TNative(), Cons(x, Nil())) => OkVal(VNative(x));
    decode_frs_bool_0: (TBool(), Cons(0, Nil())) => OkVal(VBool(false));
    decode_frs_bool_1: (TBool(), Cons(1, Nil())) => OkVal(VBool(true));

    #[k::requires(x != 0 && x != 1)]
    decode_frs_bool_bad: (TBool(), Cons(x, Nil())) => ErrVal("non-canonical Bool encoding");

    decode_frs_byte: (TByte(), Cons(x, Nil())) => DecodeByteInt(x);
    decode_frs_bytes: (TBytes(n), xs) => DecodeBytesVal(n, xs);

    #[k::equation(owise)]
    decode_frs_other: (ty, xs) => DecodeCurveTypedFrs(ty, xs);
}

#[k::function(total, internal)]
pub fn DecodeByteInt(x: Term<Int>) -> Term<ValOrErr> {
    if x >= 0 && x < 256 {
        ValOrErrCtor::OkVal(ZkirValCtor::VByte(x))
    } else {
        ValOrErrCtor::ErrVal("non-canonical Byte encoding")
    }
}

#[k::function(total, internal)]
pub fn DecodeBytesVal(n: Term<Int>, xs: Term<IntList>) -> Term<ValOrErr> {
    if n < 1 || n > MAX_BYTES_LEN {
        ValOrErrCtor::ErrVal("invalid Bytes length")
    } else if IntListLen(xs) != BytesEncodedLen(n) {
        ValOrErrCtor::ErrVal("invalid Bytes encoded limb count")
    } else {
        WrapBytesOrErr(DecodeBytesLimbs(xs, n))
    }
}

#[k::function(total, internal)]
pub fn WrapBytesOrErr(res: Term<IntsOrErr>) -> Term<ValOrErr>;

k::equations! {
    for WrapBytesOrErr;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    wrap_boe_ok:  OkInts(bs) => OkVal(VBytes(bs));
    wrap_boe_err: ErrInts(msg) => ErrVal(msg);
}

#[k::function(total, internal)]
pub fn DecodeBytesLimbs(xs: Term<IntList>, rem: Term<Int>) -> Term<IntsOrErr>;

k::equations! {
    for DecodeBytesLimbs;
    use IntListCtor::*;
    use IntsOrErrCtor::*;

    decode_bl_nil:  (Nil(), _) => OkInts(Nil());
    decode_bl_cons: (Cons(limb, rest), rem) =>
        DecodeBytesLimbStep(limb, MinChunk(rem, BYTES_PER_FIELD_ELEMENT), rest, rem);
}

#[k::function(total, internal)]
pub fn DecodeBytesLimbStep(
    limb: Term<Int>,
    chunk_len: Term<Int>,
    rest: Term<IntList>,
    rem: Term<Int>,
) -> Term<IntsOrErr> {
    if limb < 0 || limb >= Pow2(chunk_len * 8) {
        IntsOrErrCtor::ErrInts("non-canonical Bytes limb")
    } else {
        PrependBytesOrErr(
            IntToLeBytes(limb, chunk_len),
            DecodeBytesLimbs(rest, rem - chunk_len),
        )
    }
}

#[k::function(total, internal)]
pub fn PrependBytesOrErr(prefix: Term<IntList>, rest: Term<IntsOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for PrependBytesOrErr;
    use IntsOrErrCtor::*;

    prep_boe_ok:  (prefix, OkInts(tail)) => OkInts(AppendIntList(prefix, tail));
    prep_boe_err: (_, ErrInts(msg)) => ErrInts(msg);
}

// ---------------------------------------------------------------------------
// Pure evaluators for M1.2 byte instructions
// ---------------------------------------------------------------------------

/// `ToBytes` (`require32 = false`) and `IntoBytes32` (`require32 = true`).
#[k::function(total, internal)]
pub fn EvalToBytes(v: Term<ValOrErr>, require32: Term<Bool>) -> Term<ValOrErr>;

k::equations! {
    for EvalToBytes;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_tb_err: (ErrVal(msg), _) => ErrVal(msg);
    eval_tb_nat: (OkVal(VNative(x)), _) => OkVal(VBytes(IntToLeBytes(x, FR_BYTES)));

    #[k::equation(owise)]
    eval_tb_other: (OkVal(val), req32) => CurveToBytes(val, req32);
}

/// `FromBytes` (`require32 = false`) and `FromBytes32` (`require32 = true`).
#[k::function(total, internal)]
pub fn EvalFromBytes(v: Term<ValOrErr>, ty: Term<RtType>, require32: Term<Bool>) -> Term<ValOrErr>;

k::equations! {
    for EvalFromBytes;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    eval_fb_err:    (ErrVal(msg), _, _) => ErrVal(msg);
    eval_fb_native: (OkVal(VBytes(bs)), TNative(), req32) => EvalFromBytesNative(bs, req32);

    #[k::requires(ty.ne::<K>(TNative()))]
    eval_fb_bytes:  (OkVal(VBytes(bs)), ty, req32) => CurveFromBytes(bs, ty, req32);

    #[k::equation(owise)]
    eval_fb_bad: (_, _, _) => ErrVal("unsupported from_bytes operand or target type");
}

#[k::function(total, internal)]
pub fn EvalFromBytesNative(bs: Term<IntList>, require32: Term<Bool>) -> Term<ValOrErr> {
    if require32 && IntListLen(bs) != FR_BYTES {
        ValOrErrCtor::ErrVal("from_bytes32 requires Bytes<32>")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VNative(LeBytesToIntMod(bs, 1, 0)))
    }
}

/// `Reverse` and `ReverseBytes`: reverse a `Bytes<n>` value.
#[k::function(total, internal)]
pub fn EvalReverse(v: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalReverse;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use IntListCtor::*;

    eval_rev_err:   ErrVal(msg) => ErrVal(msg);
    eval_rev_bytes: OkVal(VBytes(bs)) => OkVal(VBytes(ReverseIntList(bs, Nil())));

    #[k::equation(owise)]
    eval_rev_bad: _ => ErrVal("reverse expects Bytes operand");
}

/// `Slice { bytes, start, len, output }`.
#[k::function(total, internal)]
pub fn EvalSlice(v: Term<ValOrErr>, start: Term<Int>, len: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for EvalSlice;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_slice_err:   (ErrVal(msg), _, _) => ErrVal(msg);
    eval_slice_bytes: (OkVal(VBytes(bs)), start, len) => EvalSliceBytes(bs, start, len);

    #[k::equation(owise)]
    eval_slice_bad: (_, _, _) => ErrVal("slice expects Bytes operand");
}

#[k::function(total, internal)]
pub fn EvalSliceBytes(bs: Term<IntList>, start: Term<Int>, len: Term<Int>) -> Term<ValOrErr> {
    if len < 1 {
        ValOrErrCtor::ErrVal("slice length must be at least 1")
    } else if start < 0 || start + len > IntListLen(bs) {
        ValOrErrCtor::ErrVal("slice out of bounds")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VBytes(TakeIntList(
            len,
            DropIntList(start, bs),
        )))
    }
}

/// `Nth { bytes, index, output }`.
#[k::function(total, internal)]
pub fn EvalNth(v: Term<ValOrErr>, idx: Term<Int>) -> Term<ValOrErr>;

k::equations! {
    for EvalNth;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_nth_err:   (ErrVal(msg), _) => ErrVal(msg);
    eval_nth_bytes: (OkVal(VBytes(bs)), idx) => EvalNthBytes(bs, idx);

    #[k::equation(owise)]
    eval_nth_bad: (_, _) => ErrVal("nth expects Bytes operand");
}

#[k::function(total, internal)]
pub fn EvalNthBytes(bs: Term<IntList>, idx: Term<Int>) -> Term<ValOrErr> {
    if idx < 0 || idx >= IntListLen(bs) {
        ValOrErrCtor::ErrVal("nth out of bounds")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VByte(NthIntList(idx, bs)))
    }
}

/// `Concat { inputs, output }`: concatenate non-empty sequence of `Byte`/`Bytes<m>`.
#[k::function(total, internal)]
pub fn EvalConcat(
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
) -> Term<ValOrErr> {
    FinalizeConcat(EvalConcatCollect(mem, ops))
}

#[k::function(total, internal)]
pub fn EvalConcatCollect(
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
) -> Term<IntsOrErr>;

k::equations! {
    for EvalConcatCollect;
    use IntsOrErrCtor::*;

    concat_col_nil:  (_, OpQueueCtor::Nil()) => OkInts(IntListCtor::Nil());
    concat_col_cons: (mem, OpQueueCtor::Cons(h, t)) =>
        ConcatAppendOne(ResolveOp(mem, h), EvalConcatCollect(mem, t));
}

#[k::function(total, internal)]
pub fn ConcatAppendOne(cur: Term<ValOrErr>, rest: Term<IntsOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for ConcatAppendOne;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use IntsOrErrCtor::*;
    use IntListCtor::*;

    concat_ao_err:   (ErrVal(msg), _) => ErrInts(msg);
    concat_ao_rerr:  (OkVal(_), ErrInts(msg)) => ErrInts(msg);
    concat_ao_byte:  (OkVal(VByte(b)), OkInts(tail)) => OkInts(Cons(b, tail));
    concat_ao_bytes: (OkVal(VBytes(bs)), OkInts(tail)) => OkInts(AppendIntList(bs, tail));

    #[k::equation(owise)]
    concat_ao_bad: (_, _) => ErrInts("concat expects Byte or Bytes inputs");
}

#[k::function(total, internal)]
pub fn FinalizeConcat(res: Term<IntsOrErr>) -> Term<ValOrErr>;

k::equations! {
    for FinalizeConcat;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;

    concat_fin_err: ErrInts(msg) => ErrVal(msg);
    concat_fin_ok:  OkInts(bs) => FinalizeConcatBytes(bs);
}

#[k::function(total, internal)]
pub fn FinalizeConcatBytes(bs: Term<IntList>) -> Term<ValOrErr> {
    if IntListLen(bs) == 0 {
        ValOrErrCtor::ErrVal("concat requires at least one byte of input")
    } else if IntListLen(bs) > MAX_BYTES_LEN {
        ValOrErrCtor::ErrVal("concat result exceeds MAX_BYTES_LEN")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VBytes(bs))
    }
}

/// `BytesIntoNatives { bytes, outputs }`.
#[k::function(total, internal)]
pub fn EvalBytesIntoNatives(v: Term<ValOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for EvalBytesIntoNatives;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use IntsOrErrCtor::*;

    eval_bin_err:   ErrVal(msg) => ErrInts(msg);
    eval_bin_bytes: OkVal(VBytes(bs)) => OkInts(PackBytesChunks(bs));

    #[k::equation(owise)]
    eval_bin_bad: _ => ErrInts("bytes_into_natives expects Bytes operand");
}

/// `BytesFromNatives { inputs, len, output }`.
#[k::function(total, internal)]
pub fn EvalBytesFromNatives(
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
    len: Term<Int>,
) -> Term<ValOrErr> {
    if len < 1 || len > MAX_BYTES_LEN {
        ValOrErrCtor::ErrVal("bytes_from_natives invalid output length")
    } else if OpQueueLen(ops) != BytesEncodedLen(len) {
        ValOrErrCtor::ErrVal("bytes_from_natives input count mismatch")
    } else {
        FinalizeBytesFromNatives(len, CollectNativeOps(mem, ops))
    }
}

#[k::function(total, internal)]
pub fn CollectNativeOps(
    mem: Term<Map<string::String, ZkirVal>>,
    ops: Term<OpQueue>,
) -> Term<IntsOrErr>;

k::equations! {
    for CollectNativeOps;
    use IntsOrErrCtor::*;

    col_nat_nil:  (_, OpQueueCtor::Nil()) => OkInts(IntListCtor::Nil());
    col_nat_cons: (mem, OpQueueCtor::Cons(h, t)) =>
        CollectNativeOne(ResolveOp(mem, h), CollectNativeOps(mem, t));
}

#[k::function(total, internal)]
pub fn CollectNativeOne(cur: Term<ValOrErr>, rest: Term<IntsOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for CollectNativeOne;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use IntsOrErrCtor::*;
    use IntListCtor::*;

    col_no_err:  (ErrVal(msg), _) => ErrInts(msg);
    col_no_rerr: (OkVal(_), ErrInts(msg)) => ErrInts(msg);
    col_no_nat:  (OkVal(VNative(x)), OkInts(tail)) => OkInts(Cons(x, tail));

    #[k::equation(owise)]
    col_no_bad: (_, _) => ErrInts("expected Native operand");
}

#[k::function(total, internal)]
pub fn FinalizeBytesFromNatives(len: Term<Int>, limbs: Term<IntsOrErr>) -> Term<ValOrErr>;

k::equations! {
    for FinalizeBytesFromNatives;
    use IntsOrErrCtor::*;
    use ValOrErrCtor::*;

    fin_bfn_err: (_, ErrInts(msg)) => ErrVal(msg);
    fin_bfn_ok:  (len, OkInts(xs)) => DecodeBytesVal(len, xs);
}

/// `Bytes32IntoLowHigh { bytes, outputs: [lo, hi] }`.
#[k::function(total, internal)]
pub fn EvalBytes32IntoLowHigh(v: Term<ValOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for EvalBytes32IntoLowHigh;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use IntsOrErrCtor::*;

    eval_b32lh_err:   ErrVal(msg) => ErrInts(msg);
    eval_b32lh_bytes: OkVal(VBytes(bs)) => EvalBytes32IntoLowHighBytes(bs);

    #[k::equation(owise)]
    eval_b32lh_bad: _ => ErrInts("bytes32_into_low_high expects Bytes<32>");
}

#[k::function(total, internal)]
pub fn EvalBytes32IntoLowHighBytes(bs: Term<IntList>) -> Term<IntsOrErr> {
    if IntListLen(bs) != FR_BYTES {
        IntsOrErrCtor::ErrInts("bytes32_into_low_high expects Bytes<32>")
    } else {
        IntsOrErrCtor::OkInts(IntListCtor::Cons(
            LeBytesToInt(TakeIntList(BYTES_PER_FIELD_ELEMENT, bs), 1, 0),
            IntListCtor::Cons(
                NthIntList(BYTES_PER_FIELD_ELEMENT, bs),
                IntListCtor::Nil(),
            ),
        ))
    }
}

/// `Bytes32FromLowHigh { inputs: [lo, hi], output }`.
#[k::function(total, internal)]
pub fn EvalBytes32FromLowHigh(vlo: Term<ValOrErr>, vhi: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalBytes32FromLowHigh;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    eval_b32flh_err_lo: (ErrVal(msg), _) => ErrVal(msg);
    eval_b32flh_err_hi: (OkVal(_), ErrVal(msg)) => ErrVal(msg);
    eval_b32flh_nat:    (OkVal(VNative(lo)), OkVal(VNative(hi))) =>
        EvalBytes32FromLowHighNat(lo, hi);

    #[k::equation(owise)]
    eval_b32flh_bad: (_, _) => ErrVal("bytes32_from_low_high expects Native operands");
}

#[k::function(total, internal)]
pub fn EvalBytes32FromLowHighNat(lo: Term<Int>, hi: Term<Int>) -> Term<ValOrErr> {
    if lo >= Pow2(FR_STORED_BITS) || hi >= 256 {
        ValOrErrCtor::ErrVal("bytes32_from_low_high operand out of range")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VBytes(AppendIntList(
            IntToLeBytes(lo, BYTES_PER_FIELD_ELEMENT),
            IntListCtor::Cons(hi, IntListCtor::Nil()),
        )))
    }
}
