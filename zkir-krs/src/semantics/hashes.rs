//! FAB `Alignment` decoding and byte-oriented cryptographic hash functions for M1.4:
//! - `persistent_hash`: SHA-256 (FIPS 180-4) -> `Bytes<32>`
//! - `keccak256`: Keccak-256 (original `0x01` padding) -> `Bytes<32>`
//! - `sha512`: SHA-512 (FIPS 180-4) -> `Bytes<64>`

use k::Term;
use k::builtin::{Int, Map, int, map, string};

use crate::semantics::bytes::{
    DropIntList, IntListLen, IntToLeBytes, ReverseIntList, TakeIntList,
};
use crate::semantics::curves::BeBytesToInt;
use crate::semantics::field::{DecodeNat, Pow2, StrToBase};
use crate::semantics::{
    AppendIntList, IntList, IntListCtor, IntsOrErr, IntsOrErrCtor, RepeatZeros,
};
use crate::syntax::hash_ops::{
    AlignmentAtom, AlignmentAtomSyntax, AlignmentElems, AlignmentElemsSeq, AlignmentList,
    AlignmentListElems, AlignmentListElemsSeq, AlignmentListList, AlignmentListListSyntax,
    AlignmentListSyntax, AlignmentSegment, AlignmentSegmentSyntax,
};

k::sorts! {
    // Result of decoding an alignment prefix from remaining `Fr` inputs.
    FabDecodeRes: k::KResult;
    // 8-word state for SHA-256 and SHA-512 compression.
    ShaState: k::KResult;
}

#[k::constructors(sort = FabDecodeRes, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum FabDecodeResCtor {
    #[k::syntax("#fabOk({bytes}, {rem})")]
    FabOk { bytes: IntList, rem: IntList },
    #[k::syntax("#fabErr({msg})")]
    FabErr { msg: string::String },
}

#[k::constructors(sort = ShaState, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ShaStateCtor {
    #[k::syntax("#shaState({a}, {b}, {c}, {d}, {e}, {f}, {g}, {h})")]
    State { a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int },
}

// ---------------------------------------------------------------------------
// FAB Alignment decoding (`Alignment` + `Vec<Fr>` -> `Vec<u8>`)
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn FabDecodeAlignment(align: Term<AlignmentList>, frs: Term<IntList>) -> Term<IntsOrErr> {
    FabFinish(FabDecodeAlignList(align, frs))
}

#[k::function(total, internal)]
pub fn FabFinish(res: Term<FabDecodeRes>) -> Term<IntsOrErr>;

k::equations! {
    for FabFinish;
    use FabDecodeResCtor::*;
    use IntsOrErrCtor::*;

    fab_fin_ok:  FabOk(bs, _) => OkInts(bs);
    fab_fin_err: FabErr(msg) => ErrInts(msg);
}

#[k::function(total, internal)]
pub fn FabDecodeAlignList(align: Term<AlignmentList>, frs: Term<IntList>) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeAlignList;
    use AlignmentListSyntax::*;
    use FabDecodeResCtor::*;

    fab_al_empty: (Empty(), frs) => FabOk(IntListCtor::Nil(), frs);
    fab_al_ne:    (NonEmpty(es), frs) => FabDecodeAlignElems(es, frs);
}

#[k::function(total, assumed = "AlignmentElems is AlignmentSegment or Cons", internal)]
pub fn FabDecodeAlignElems(es: Term<AlignmentElems>, frs: Term<IntList>) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeAlignElems;

    fab_ae_cons: (AlignmentElemsSeq::Cons(h, t), frs) =>
        FabDecodeAlignRest(FabDecodeSeg(h, frs), t);

    #[k::requires(k::is!(AlignmentSegment, one))]
    fab_ae_one: (one, frs) => FabDecodeSeg(one, frs);
}

#[k::function(total, internal)]
pub fn FabDecodeAlignRest(
    first: Term<FabDecodeRes>,
    rest: Term<AlignmentElems>,
) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeAlignRest;
    use FabDecodeResCtor::*;

    fab_ar_err: (FabErr(msg), _) => FabErr(msg);
    fab_ar_ok:  (FabOk(bs1, rem1), rest) => FabCombine(bs1, FabDecodeAlignElems(rest, rem1));
}

#[k::function(total, internal)]
pub fn FabCombine(bs1: Term<IntList>, res2: Term<FabDecodeRes>) -> Term<FabDecodeRes>;

k::equations! {
    for FabCombine;
    use FabDecodeResCtor::*;

    fab_comb_err: (_, FabErr(msg)) => FabErr(msg);
    fab_comb_ok:  (bs1, FabOk(bs2, rem)) => FabOk(AppendIntList(bs1, bs2), rem);
}

#[k::function(total, internal)]
pub fn FabDecodeSeg(seg: Term<AlignmentSegment>, frs: Term<IntList>) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeSeg;
    use AlignmentSegmentSyntax::*;
    use FabDecodeResCtor::*;

    fab_seg_atom:   (Atom(_, _, _, atom), frs) => FabDecodeAtom(atom, frs);
    fab_seg_option: (Option(_, _, _, opts), _) => FabRejectOption(opts);
}

#[k::function(total, internal)]
pub fn FabRejectOption(opts: Term<AlignmentListList>) -> Term<FabDecodeRes>;

k::equations! {
    for FabRejectOption;
    use AlignmentListListSyntax::*;
    use FabDecodeResCtor::*;

    fab_ro_empty: Empty() => FabErr("alignment option is not supported in-circuit");
    fab_ro_ne:    NonEmpty(es) => FabRejectOptionElems(es);
}

#[k::function(total, internal)]
pub fn FabRejectOptionElems(es: Term<AlignmentListElems>) -> Term<FabDecodeRes>;

k::equations! {
    for FabRejectOptionElems;
    use FabDecodeResCtor::*;

    fab_roe_cons: AlignmentListElemsSeq::Cons(_, t) => FabRejectOptionElems(t);
    #[k::equation(owise)]
    fab_roe_one:  _ => FabErr("alignment option is not supported in-circuit");
}

#[k::function(total, internal)]
pub fn FabDecodeAtom(atom: Term<AlignmentAtom>, frs: Term<IntList>) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeAtom;
    use AlignmentAtomSyntax::*;
    use FabDecodeResCtor::*;

    fab_atom_field: (Field(_, _), frs) => FabDecodeFieldAtom(frs);
    fab_atom_comp:  (Compress(_, _), _) =>
        FabErr("cannot decode compressed value from field elements");
    fab_atom_bytes: (Bytes(_, _, _, len_tok), frs) => FabDecodeBytesAtom(DecodeNat(len_tok), frs);
    fab_atom_bytes_lf: (BytesLenFirst(_, len_tok, _, _), frs) =>
        FabDecodeBytesAtom(DecodeNat(len_tok), frs);
}

#[k::function(total, internal)]
pub fn FabDecodeFieldAtom(frs: Term<IntList>) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeFieldAtom;
    use FabDecodeResCtor::*;
    use IntListCtor::*;

    fab_fa_empty: Nil() => FabErr("cannot decode field element from no data");
    fab_fa_cons:  Cons(f, rest) => FabOk(IntToLeBytes(f, 32), rest);
}

/// Decode a FAB `AlignmentAtom::Bytes { length }` from `frs`:
/// `chunks = length / 31`, `stray = length % 31`.
/// If `stray > 0`, `frs[0]` holds the trailing `stray` bytes (`< 2^(8*stray)`).
/// Then the next `chunks` field elements hold 31-byte chunks in REVERSE order.
#[k::function(total, internal)]
pub fn FabDecodeBytesAtom(len: Term<Int>, frs: Term<IntList>) -> Term<FabDecodeRes> {
    FabDecodeBytesSplit(
        int::div_euclid(len, 31),
        int::rem_euclid(len, 31),
        frs,
    )
}

#[k::function(total, internal)]
pub fn FabDecodeBytesSplit(
    chunks: Term<Int>,
    stray: Term<Int>,
    frs: Term<IntList>,
) -> Term<FabDecodeRes> {
    if stray > 0 {
        if IntListLen(frs) < chunks + 1 {
            FabDecodeResCtor::FabErr("not enough inputs for bytes alignment")
        } else {
            FabDecodeBytesWithStray(chunks, stray, frs)
        }
    } else if IntListLen(frs) < chunks {
        FabDecodeResCtor::FabErr("not enough inputs for bytes alignment")
    } else {
        FabDecodeBytesChunks(
            ReverseIntList(TakeIntList(chunks, frs), IntListCtor::Nil()),
            IntListCtor::Nil(),
            DropIntList(chunks, frs),
        )
    }
}

#[k::function(total, internal)]
pub fn FabDecodeBytesWithStray(
    chunks: Term<Int>,
    stray: Term<Int>,
    frs: Term<IntList>,
) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeBytesWithStray;
    use FabDecodeResCtor::*;
    use IntListCtor::*;

    fab_bws_nil: (_, _, Nil()) => FabErr("not enough inputs for bytes alignment");
    fab_bws_cons: (chunks, stray, Cons(first, rest)) =>
        FabDecodeBytesStrayCheck(chunks, stray, first, rest);
}

#[k::function(total, internal)]
pub fn FabDecodeBytesStrayCheck(
    chunks: Term<Int>,
    stray: Term<Int>,
    first: Term<Int>,
    rest: Term<IntList>,
) -> Term<FabDecodeRes> {
    if first >= Pow2(stray * 8) {
        FabDecodeResCtor::FabErr("bytes alignment limb out of range")
    } else {
        FabDecodeBytesChunks(
            ReverseIntList(TakeIntList(chunks, rest), IntListCtor::Nil()),
            IntToLeBytes(first, stray),
            DropIntList(chunks, rest),
        )
    }
}

#[k::function(total, internal)]
pub fn FabDecodeBytesChunks(
    rev_chunks: Term<IntList>,
    stray_bytes: Term<IntList>,
    rem: Term<IntList>,
) -> Term<FabDecodeRes>;

k::equations! {
    for FabDecodeBytesChunks;
    use FabDecodeResCtor::*;
    use IntListCtor::*;

    fab_bc_nil: (Nil(), stray_bytes, rem) => FabOk(stray_bytes, rem);
    fab_bc_cons: (Cons(c, rest), stray_bytes, rem) =>
        FabDecodeBytesChunkCheck(c, rest, stray_bytes, rem);
}

#[k::function(total, internal)]
pub fn FabDecodeBytesChunkCheck(
    c: Term<Int>,
    rest: Term<IntList>,
    stray_bytes: Term<IntList>,
    rem: Term<IntList>,
) -> Term<FabDecodeRes> {
    if c >= Pow2(248) {
        FabDecodeResCtor::FabErr("bytes alignment chunk limb out of range")
    } else {
        FabCombine(IntToLeBytes(c, 31), FabDecodeBytesChunks(rest, stray_bytes, rem))
    }
}

// ---------------------------------------------------------------------------
// Shared word/byte helpers
// ---------------------------------------------------------------------------

#[k::function(total, assumed = "Map<Int, Int> stores only Int values", internal)]
pub fn MapGetInt(m: Term<Map<Int, Int>>, idx: Term<Int>) -> Term<Int> {
    map::get_or_default(m, idx, 0)
}

#[k::function(total, internal)]
pub fn Mask32() -> Term<Int> {
    4294967295
}

#[k::function(total, internal)]
pub fn Mask64() -> Term<Int> {
    StrToBase("ffffffffffffffff", 16)
}

#[k::function(total, internal)]
pub fn U32(x: Term<Int>) -> Term<Int> {
    int::bit_and(x, Mask32())
}

#[k::function(total, internal)]
pub fn U64(x: Term<Int>) -> Term<Int> {
    int::bit_and(x, Mask64())
}

#[k::function(total, assumed = "0 <= n <= 32", internal)]
pub fn Rotr32(x: Term<Int>, n: Term<Int>) -> Term<Int> {
    int::bit_or(int::shift_right(x, n), U32(int::shift_left(x, 32 - n)))
}

#[k::function(total, assumed = "0 <= n <= 64", internal)]
pub fn Rotr64(x: Term<Int>, n: Term<Int>) -> Term<Int> {
    int::bit_or(int::shift_right(x, n), U64(int::shift_left(x, 64 - n)))
}

#[k::function(total, assumed = "0 <= n <= 64", internal)]
pub fn Rotl64(x: Term<Int>, n: Term<Int>) -> Term<Int> {
    if n == 0 {
        x
    } else {
        int::bit_or(U64(int::shift_left(x, n)), int::shift_right(x, 64 - n))
    }
}

#[k::function(total, internal)]
pub fn IntToBeBytes(n: Term<Int>, count: Term<Int>) -> Term<IntList> {
    ReverseIntList(IntToLeBytes(n, count), IntListCtor::Nil())
}

#[k::function(total, assumed = "shift >= 0", internal)]
pub fn LeBytesToIntRaw(bs: Term<IntList>, shift: Term<Int>, acc: Term<Int>) -> Term<Int>;

k::equations! {
    for LeBytesToIntRaw;
    use IntListCtor::*;

    le_raw_nil:  (Nil(), _, acc) => acc;
    le_raw_cons: (Cons(b, t), shift, acc) =>
        LeBytesToIntRaw(t, shift + 8, int::bit_or(acc, int::shift_left(b, shift)));
}

// ---------------------------------------------------------------------------
// SHA-256 (FIPS 180-4) -> 32 bytes
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn Sha256K(i: Term<Int>) -> Term<Int>;

k::equations! {
    for Sha256K;

    s256_k_00: 0 => 1116352408;
    s256_k_01: 1 => 1899447441;
    s256_k_02: 2 => 3049323471;
    s256_k_03: 3 => 3921009573;
    s256_k_04: 4 => 961987163;
    s256_k_05: 5 => 1508970993;
    s256_k_06: 6 => 2453635748;
    s256_k_07: 7 => 2870763221;
    s256_k_08: 8 => 3624381080;
    s256_k_09: 9 => 310598401;
    s256_k_10: 10 => 607225278;
    s256_k_11: 11 => 1426881987;
    s256_k_12: 12 => 1925078388;
    s256_k_13: 13 => 2162078206;
    s256_k_14: 14 => 2614888103;
    s256_k_15: 15 => 3248222580;
    s256_k_16: 16 => 3835390401;
    s256_k_17: 17 => 4022224774;
    s256_k_18: 18 => 264347078;
    s256_k_19: 19 => 604807628;
    s256_k_20: 20 => 770255983;
    s256_k_21: 21 => 1249150122;
    s256_k_22: 22 => 1555081692;
    s256_k_23: 23 => 1996064986;
    s256_k_24: 24 => 2554220882;
    s256_k_25: 25 => 2821834349;
    s256_k_26: 26 => 2952996808;
    s256_k_27: 27 => 3210313671;
    s256_k_28: 28 => 3336571891;
    s256_k_29: 29 => 3584528711;
    s256_k_30: 30 => 113926993;
    s256_k_31: 31 => 338241895;
    s256_k_32: 32 => 666307205;
    s256_k_33: 33 => 773529912;
    s256_k_34: 34 => 1294757372;
    s256_k_35: 35 => 1396182291;
    s256_k_36: 36 => 1695183700;
    s256_k_37: 37 => 1986661051;
    s256_k_38: 38 => 2177026350;
    s256_k_39: 39 => 2456956037;
    s256_k_40: 40 => 2730485921;
    s256_k_41: 41 => 2820302411;
    s256_k_42: 42 => 3259730800;
    s256_k_43: 43 => 3345764771;
    s256_k_44: 44 => 3516065817;
    s256_k_45: 45 => 3600352804;
    s256_k_46: 46 => 4094571909;
    s256_k_47: 47 => 275423344;
    s256_k_48: 48 => 430227734;
    s256_k_49: 49 => 506948616;
    s256_k_50: 50 => 659060556;
    s256_k_51: 51 => 883997877;
    s256_k_52: 52 => 958139571;
    s256_k_53: 53 => 1322822218;
    s256_k_54: 54 => 1537002063;
    s256_k_55: 55 => 1747873779;
    s256_k_56: 56 => 1955562222;
    s256_k_57: 57 => 2024104815;
    s256_k_58: 58 => 2227730452;
    s256_k_59: 59 => 2361852424;
    s256_k_60: 60 => 2428436474;
    s256_k_61: 61 => 2756734187;
    s256_k_62: 62 => 3204031479;
    s256_k_63: 63 => 3329325298;

    #[k::equation(owise)]
    s256_k_other: _ => 0;
}

#[k::function(total, internal)]
pub fn Sha256Pad(bs: Term<IntList>) -> Term<IntList> {
    Sha256PadWithLen(bs, IntListLen(bs))
}

#[k::function(total, internal)]
pub fn Sha256PadWithLen(bs: Term<IntList>, len: Term<Int>) -> Term<IntList> {
    AppendIntList(
        bs,
        IntListCtor::Cons(
            128,
            AppendIntList(
                RepeatZeros(int::rem_euclid(55 - int::rem_euclid(len, 64), 64)),
                IntToBeBytes(len * 8, 8),
            ),
        ),
    )
}

#[k::function(total, internal)]
pub fn Sha256LoadWords(
    block: Term<IntList>,
    idx: Term<Int>,
    w: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    if idx >= 16 {
        w
    } else {
        Sha256LoadWords(
            DropIntList(4, block),
            idx + 1,
            map::update(w, idx, BeBytesToInt(TakeIntList(4, block), 0)),
        )
    }
}

#[k::function(total, internal)]
pub fn Sha256ExpandSchedule(idx: Term<Int>, w: Term<Map<Int, Int>>) -> Term<Map<Int, Int>> {
    if idx >= 64 {
        w
    } else {
        Sha256ExpandSchedule(
            idx + 1,
            map::update(
                w,
                idx,
                Sha256ScheduleWord(
                    MapGetInt(w, idx - 16),
                    MapGetInt(w, idx - 15),
                    MapGetInt(w, idx - 7),
                    MapGetInt(w, idx - 2),
                ),
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn Sha256ScheduleWord(
    w16: Term<Int>,
    w15: Term<Int>,
    w7: Term<Int>,
    w2: Term<Int>,
) -> Term<Int> {
    U32(
        w16 + int::bit_xor(
            int::bit_xor(Rotr32(w15, 7), Rotr32(w15, 18)),
            int::shift_right(w15, 3),
        ) + w7
            + int::bit_xor(
                int::bit_xor(Rotr32(w2, 17), Rotr32(w2, 19)),
                int::shift_right(w2, 10),
            ),
    )
}

#[k::function(total, internal)]
pub fn Sha256Round(
    i: Term<Int>,
    st: Term<ShaState>,
    wi: Term<Int>,
) -> Term<ShaState>;

k::equations! {
    for Sha256Round;
    use ShaStateCtor::*;

    s256_round: (i, State(a, b, c, d, e, f, g, h), wi) =>
        Sha256RoundStep(
            a,
            b,
            c,
            d,
            e,
            f,
            g,
            U32(
                h + int::bit_xor(
                    int::bit_xor(Rotr32(e, 6), Rotr32(e, 11)),
                    Rotr32(e, 25),
                ) + int::bit_xor(
                    int::bit_and(e, f),
                    int::bit_and(int::bit_xor(e, Mask32()), g),
                ) + Sha256K(i)
                    + wi,
            ),
            U32(
                int::bit_xor(
                    int::bit_xor(Rotr32(a, 2), Rotr32(a, 13)),
                    Rotr32(a, 22),
                ) + int::bit_xor(
                    int::bit_xor(int::bit_and(a, b), int::bit_and(a, c)),
                    int::bit_and(b, c),
                ),
            ),
        );
}

#[k::function(total, internal)]
pub fn Sha256RoundStep(
    a: Term<Int>,
    b: Term<Int>,
    c: Term<Int>,
    d: Term<Int>,
    e: Term<Int>,
    f: Term<Int>,
    g: Term<Int>,
    temp1: Term<Int>,
    temp2: Term<Int>,
) -> Term<ShaState> {
    ShaStateCtor::State(U32(temp1 + temp2), a, b, c, U32(d + temp1), e, f, g)
}

#[k::function(total, internal)]
pub fn Sha256CompressLoop(
    i: Term<Int>,
    st: Term<ShaState>,
    w: Term<Map<Int, Int>>,
) -> Term<ShaState> {
    if i >= 64 {
        st
    } else {
        Sha256CompressLoop(i + 1, Sha256Round(i, st, MapGetInt(w, i)), w)
    }
}

#[k::function(total, internal)]
pub fn Sha256AddState(s1: Term<ShaState>, s2: Term<ShaState>) -> Term<ShaState>;

k::equations! {
    for Sha256AddState;
    use ShaStateCtor::*;

    s256_add: (State(a1, b1, c1, d1, e1, f1, g1, h1), State(a2, b2, c2, d2, e2, f2, g2, h2)) =>
        State(
            U32(a1 + a2),
            U32(b1 + b2),
            U32(c1 + c2),
            U32(d1 + d2),
            U32(e1 + e2),
            U32(f1 + f2),
            U32(g1 + g2),
            U32(h1 + h2),
        );
}

#[k::function(total, internal)]
pub fn Sha256ProcessBlocks(st: Term<ShaState>, padded: Term<IntList>) -> Term<ShaState>;

k::equations! {
    for Sha256ProcessBlocks;
    use IntListCtor::*;

    s256_pb_nil: (st, Nil()) => st;
    s256_pb_step: (st, Cons(b, t)) =>
        Sha256ProcessBlocks(
            Sha256AddState(
                st,
                Sha256CompressLoop(
                    0,
                    st,
                    Sha256ExpandSchedule(16, Sha256LoadWords(TakeIntList(64, Cons(b, t)), 0, map::empty())),
                ),
            ),
            DropIntList(64, Cons(b, t)),
        );
}

#[k::function(total, internal)]
pub fn Sha256StateToBytes(st: Term<ShaState>) -> Term<IntList>;

k::equations! {
    for Sha256StateToBytes;
    use ShaStateCtor::*;

    s256_out: State(a, b, c, d, e, f, g, h) =>
        AppendIntList(
            IntToBeBytes(a, 4),
            AppendIntList(
                IntToBeBytes(b, 4),
                AppendIntList(
                    IntToBeBytes(c, 4),
                    AppendIntList(
                        IntToBeBytes(d, 4),
                        AppendIntList(
                            IntToBeBytes(e, 4),
                            AppendIntList(
                                IntToBeBytes(f, 4),
                                AppendIntList(IntToBeBytes(g, 4), IntToBeBytes(h, 4)),
                            ),
                        ),
                    ),
                ),
            ),
        );
}

/// Compute SHA-256 digest (32 bytes) of a byte list.
#[k::function(total, internal)]
pub fn EvalSha256(bs: Term<IntList>) -> Term<IntList> {
    Sha256StateToBytes(Sha256ProcessBlocks(
        ShaStateCtor::State(
            1779033703,
            3144134277,
            1013904242,
            2773480762,
            1359893119,
            2600822924,
            528734635,
            1541459225,
        ),
        Sha256Pad(bs),
    ))
}

// ---------------------------------------------------------------------------
// SHA-512 (FIPS 180-4) -> 64 bytes
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn Sha512K(i: Term<Int>) -> Term<Int>;

k::equations! {
    for Sha512K;

    s512_k_00: 0 => StrToBase("428a2f98d728ae22", 16);
    s512_k_01: 1 => StrToBase("7137449123ef65cd", 16);
    s512_k_02: 2 => StrToBase("b5c0fbcfec4d3b2f", 16);
    s512_k_03: 3 => StrToBase("e9b5dba58189dbbc", 16);
    s512_k_04: 4 => StrToBase("3956c25bf348b538", 16);
    s512_k_05: 5 => StrToBase("59f111f1b605d019", 16);
    s512_k_06: 6 => StrToBase("923f82a4af194f9b", 16);
    s512_k_07: 7 => StrToBase("ab1c5ed5da6d8118", 16);
    s512_k_08: 8 => StrToBase("d807aa98a3030242", 16);
    s512_k_09: 9 => StrToBase("12835b0145706fbe", 16);
    s512_k_10: 10 => StrToBase("243185be4ee4b28c", 16);
    s512_k_11: 11 => StrToBase("550c7dc3d5ffb4e2", 16);
    s512_k_12: 12 => StrToBase("72be5d74f27b896f", 16);
    s512_k_13: 13 => StrToBase("80deb1fe3b1696b1", 16);
    s512_k_14: 14 => StrToBase("9bdc06a725c71235", 16);
    s512_k_15: 15 => StrToBase("c19bf174cf692694", 16);
    s512_k_16: 16 => StrToBase("e49b69c19ef14ad2", 16);
    s512_k_17: 17 => StrToBase("efbe4786384f25e3", 16);
    s512_k_18: 18 => StrToBase("0fc19dc68b8cd5b5", 16);
    s512_k_19: 19 => StrToBase("240ca1cc77ac9c65", 16);
    s512_k_20: 20 => StrToBase("2de92c6f592b0275", 16);
    s512_k_21: 21 => StrToBase("4a7484aa6ea6e483", 16);
    s512_k_22: 22 => StrToBase("5cb0a9dcbd41fbd4", 16);
    s512_k_23: 23 => StrToBase("76f988da831153b5", 16);
    s512_k_24: 24 => StrToBase("983e5152ee66dfab", 16);
    s512_k_25: 25 => StrToBase("a831c66d2db43210", 16);
    s512_k_26: 26 => StrToBase("b00327c898fb213f", 16);
    s512_k_27: 27 => StrToBase("bf597fc7beef0ee4", 16);
    s512_k_28: 28 => StrToBase("c6e00bf33da88fc2", 16);
    s512_k_29: 29 => StrToBase("d5a79147930aa725", 16);
    s512_k_30: 30 => StrToBase("06ca6351e003826f", 16);
    s512_k_31: 31 => StrToBase("142929670a0e6e70", 16);
    s512_k_32: 32 => StrToBase("27b70a8546d22ffc", 16);
    s512_k_33: 33 => StrToBase("2e1b21385c26c926", 16);
    s512_k_34: 34 => StrToBase("4d2c6dfc5ac42aed", 16);
    s512_k_35: 35 => StrToBase("53380d139d95b3df", 16);
    s512_k_36: 36 => StrToBase("650a73548baf63de", 16);
    s512_k_37: 37 => StrToBase("766a0abb3c77b2a8", 16);
    s512_k_38: 38 => StrToBase("81c2c92e47edaee6", 16);
    s512_k_39: 39 => StrToBase("92722c851482353b", 16);
    s512_k_40: 40 => StrToBase("a2bfe8a14cf10364", 16);
    s512_k_41: 41 => StrToBase("a81a664bbc423001", 16);
    s512_k_42: 42 => StrToBase("c24b8b70d0f89791", 16);
    s512_k_43: 43 => StrToBase("c76c51a30654be30", 16);
    s512_k_44: 44 => StrToBase("d192e819d6ef5218", 16);
    s512_k_45: 45 => StrToBase("d69906245565a910", 16);
    s512_k_46: 46 => StrToBase("f40e35855771202a", 16);
    s512_k_47: 47 => StrToBase("106aa07032bbd1b8", 16);
    s512_k_48: 48 => StrToBase("19a4c116b8d2d0c8", 16);
    s512_k_49: 49 => StrToBase("1e376c085141ab53", 16);
    s512_k_50: 50 => StrToBase("2748774cdf8eeb99", 16);
    s512_k_51: 51 => StrToBase("34b0bcb5e19b48a8", 16);
    s512_k_52: 52 => StrToBase("391c0cb3c5c95a63", 16);
    s512_k_53: 53 => StrToBase("4ed8aa4ae3418acb", 16);
    s512_k_54: 54 => StrToBase("5b9cca4f7763e373", 16);
    s512_k_55: 55 => StrToBase("682e6ff3d6b2b8a3", 16);
    s512_k_56: 56 => StrToBase("748f82ee5defb2fc", 16);
    s512_k_57: 57 => StrToBase("78a5636f43172f60", 16);
    s512_k_58: 58 => StrToBase("84c87814a1f0ab72", 16);
    s512_k_59: 59 => StrToBase("8cc702081a6439ec", 16);
    s512_k_60: 60 => StrToBase("90befffa23631e28", 16);
    s512_k_61: 61 => StrToBase("a4506cebde82bde9", 16);
    s512_k_62: 62 => StrToBase("bef9a3f7b2c67915", 16);
    s512_k_63: 63 => StrToBase("c67178f2e372532b", 16);
    s512_k_64: 64 => StrToBase("ca273eceea26619c", 16);
    s512_k_65: 65 => StrToBase("d186b8c721c0c207", 16);
    s512_k_66: 66 => StrToBase("eada7dd6cde0eb1e", 16);
    s512_k_67: 67 => StrToBase("f57d4f7fee6ed178", 16);
    s512_k_68: 68 => StrToBase("06f067aa72176fba", 16);
    s512_k_69: 69 => StrToBase("0a637dc5a2c898a6", 16);
    s512_k_70: 70 => StrToBase("113f9804bef90dae", 16);
    s512_k_71: 71 => StrToBase("1b710b35131c471b", 16);
    s512_k_72: 72 => StrToBase("28db77f523047d84", 16);
    s512_k_73: 73 => StrToBase("32caab7b40c72493", 16);
    s512_k_74: 74 => StrToBase("3c9ebe0a15c9bebc", 16);
    s512_k_75: 75 => StrToBase("431d67c49c100d4c", 16);
    s512_k_76: 76 => StrToBase("4cc5d4becb3e42b6", 16);
    s512_k_77: 77 => StrToBase("597f299cfc657e2a", 16);
    s512_k_78: 78 => StrToBase("5fcb6fab3ad6faec", 16);
    s512_k_79: 79 => StrToBase("6c44198c4a475817", 16);

    #[k::equation(owise)]
    s512_k_other: _ => 0;
}

#[k::function(total, internal)]
pub fn Sha512Pad(bs: Term<IntList>) -> Term<IntList> {
    Sha512PadWithLen(bs, IntListLen(bs))
}

#[k::function(total, internal)]
pub fn Sha512PadWithLen(bs: Term<IntList>, len: Term<Int>) -> Term<IntList> {
    AppendIntList(
        bs,
        IntListCtor::Cons(
            128,
            AppendIntList(
                RepeatZeros(int::rem_euclid(111 - int::rem_euclid(len, 128), 128)),
                IntToBeBytes(len * 8, 16),
            ),
        ),
    )
}

#[k::function(total, internal)]
pub fn Sha512LoadWords(
    block: Term<IntList>,
    idx: Term<Int>,
    w: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    if idx >= 16 {
        w
    } else {
        Sha512LoadWords(
            DropIntList(8, block),
            idx + 1,
            map::update(w, idx, BeBytesToInt(TakeIntList(8, block), 0)),
        )
    }
}

#[k::function(total, internal)]
pub fn Sha512ExpandSchedule(idx: Term<Int>, w: Term<Map<Int, Int>>) -> Term<Map<Int, Int>> {
    if idx >= 80 {
        w
    } else {
        Sha512ExpandSchedule(
            idx + 1,
            map::update(
                w,
                idx,
                Sha512ScheduleWord(
                    MapGetInt(w, idx - 16),
                    MapGetInt(w, idx - 15),
                    MapGetInt(w, idx - 7),
                    MapGetInt(w, idx - 2),
                ),
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn Sha512ScheduleWord(
    w16: Term<Int>,
    w15: Term<Int>,
    w7: Term<Int>,
    w2: Term<Int>,
) -> Term<Int> {
    U64(
        w16 + int::bit_xor(
            int::bit_xor(Rotr64(w15, 1), Rotr64(w15, 8)),
            int::shift_right(w15, 7),
        ) + w7
            + int::bit_xor(
                int::bit_xor(Rotr64(w2, 19), Rotr64(w2, 61)),
                int::shift_right(w2, 6),
            ),
    )
}

#[k::function(total, internal)]
pub fn Sha512Round(
    i: Term<Int>,
    st: Term<ShaState>,
    wi: Term<Int>,
) -> Term<ShaState>;

k::equations! {
    for Sha512Round;
    use ShaStateCtor::*;

    s512_round: (i, State(a, b, c, d, e, f, g, h), wi) =>
        Sha512RoundStep(
            a,
            b,
            c,
            d,
            e,
            f,
            g,
            U64(
                h + int::bit_xor(
                    int::bit_xor(Rotr64(e, 14), Rotr64(e, 18)),
                    Rotr64(e, 41),
                ) + int::bit_xor(
                    int::bit_and(e, f),
                    int::bit_and(int::bit_xor(e, Mask64()), g),
                ) + Sha512K(i)
                    + wi,
            ),
            U64(
                int::bit_xor(
                    int::bit_xor(Rotr64(a, 28), Rotr64(a, 34)),
                    Rotr64(a, 39),
                ) + int::bit_xor(
                    int::bit_xor(int::bit_and(a, b), int::bit_and(a, c)),
                    int::bit_and(b, c),
                ),
            ),
        );
}

#[k::function(total, internal)]
pub fn Sha512RoundStep(
    a: Term<Int>,
    b: Term<Int>,
    c: Term<Int>,
    d: Term<Int>,
    e: Term<Int>,
    f: Term<Int>,
    g: Term<Int>,
    temp1: Term<Int>,
    temp2: Term<Int>,
) -> Term<ShaState> {
    ShaStateCtor::State(U64(temp1 + temp2), a, b, c, U64(d + temp1), e, f, g)
}

#[k::function(total, internal)]
pub fn Sha512CompressLoop(
    i: Term<Int>,
    st: Term<ShaState>,
    w: Term<Map<Int, Int>>,
) -> Term<ShaState> {
    if i >= 80 {
        st
    } else {
        Sha512CompressLoop(i + 1, Sha512Round(i, st, MapGetInt(w, i)), w)
    }
}

#[k::function(total, internal)]
pub fn Sha512AddState(s1: Term<ShaState>, s2: Term<ShaState>) -> Term<ShaState>;

k::equations! {
    for Sha512AddState;
    use ShaStateCtor::*;

    s512_add: (State(a1, b1, c1, d1, e1, f1, g1, h1), State(a2, b2, c2, d2, e2, f2, g2, h2)) =>
        State(
            U64(a1 + a2),
            U64(b1 + b2),
            U64(c1 + c2),
            U64(d1 + d2),
            U64(e1 + e2),
            U64(f1 + f2),
            U64(g1 + g2),
            U64(h1 + h2),
        );
}

#[k::function(total, internal)]
pub fn Sha512ProcessBlocks(st: Term<ShaState>, padded: Term<IntList>) -> Term<ShaState>;

k::equations! {
    for Sha512ProcessBlocks;
    use IntListCtor::*;

    s512_pb_nil: (st, Nil()) => st;
    s512_pb_step: (st, Cons(b, t)) =>
        Sha512ProcessBlocks(
            Sha512AddState(
                st,
                Sha512CompressLoop(
                    0,
                    st,
                    Sha512ExpandSchedule(16, Sha512LoadWords(TakeIntList(128, Cons(b, t)), 0, map::empty())),
                ),
            ),
            DropIntList(128, Cons(b, t)),
        );
}

#[k::function(total, internal)]
pub fn Sha512StateToBytes(st: Term<ShaState>) -> Term<IntList>;

k::equations! {
    for Sha512StateToBytes;
    use ShaStateCtor::*;

    s512_out: State(a, b, c, d, e, f, g, h) =>
        AppendIntList(
            IntToBeBytes(a, 8),
            AppendIntList(
                IntToBeBytes(b, 8),
                AppendIntList(
                    IntToBeBytes(c, 8),
                    AppendIntList(
                        IntToBeBytes(d, 8),
                        AppendIntList(
                            IntToBeBytes(e, 8),
                            AppendIntList(
                                IntToBeBytes(f, 8),
                                AppendIntList(IntToBeBytes(g, 8), IntToBeBytes(h, 8)),
                            ),
                        ),
                    ),
                ),
            ),
        );
}

/// Compute SHA-512 digest (64 bytes) of a byte list.
#[k::function(total, internal)]
pub fn EvalSha512(bs: Term<IntList>) -> Term<IntList> {
    Sha512StateToBytes(Sha512ProcessBlocks(
        ShaStateCtor::State(
            StrToBase("6a09e667f3bcc908", 16),
            StrToBase("bb67ae8584caa73b", 16),
            StrToBase("3c6ef372fe94f82b", 16),
            StrToBase("a54ff53a5f1d36f1", 16),
            StrToBase("510e527fade682d1", 16),
            StrToBase("9b05688c2b3e6c1f", 16),
            StrToBase("1f83d9abfb41bd6b", 16),
            StrToBase("5be0cd19137e2179", 16),
        ),
        Sha512Pad(bs),
    ))
}

// ---------------------------------------------------------------------------
// Keccak-256 (original Keccak padding `0x01`, rate = 136 bytes) -> 32 bytes
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn KeccakRc(r: Term<Int>) -> Term<Int>;

k::equations! {
    for KeccakRc;

    k_rc_00: 0 => StrToBase("0000000000000001", 16);
    k_rc_01: 1 => StrToBase("0000000000008082", 16);
    k_rc_02: 2 => StrToBase("800000000000808a", 16);
    k_rc_03: 3 => StrToBase("8000000080008000", 16);
    k_rc_04: 4 => StrToBase("000000000000808b", 16);
    k_rc_05: 5 => StrToBase("0000000080000001", 16);
    k_rc_06: 6 => StrToBase("8000000080008081", 16);
    k_rc_07: 7 => StrToBase("8000000000008009", 16);
    k_rc_08: 8 => StrToBase("000000000000008a", 16);
    k_rc_09: 9 => StrToBase("0000000000000088", 16);
    k_rc_10: 10 => StrToBase("0000000080008009", 16);
    k_rc_11: 11 => StrToBase("000000008000000a", 16);
    k_rc_12: 12 => StrToBase("000000008000808b", 16);
    k_rc_13: 13 => StrToBase("800000000000008b", 16);
    k_rc_14: 14 => StrToBase("8000000000008089", 16);
    k_rc_15: 15 => StrToBase("8000000000008003", 16);
    k_rc_16: 16 => StrToBase("8000000000008002", 16);
    k_rc_17: 17 => StrToBase("8000000000000080", 16);
    k_rc_18: 18 => StrToBase("000000000000800a", 16);
    k_rc_19: 19 => StrToBase("800000008000000a", 16);
    k_rc_20: 20 => StrToBase("8000000080008081", 16);
    k_rc_21: 21 => StrToBase("8000000000008080", 16);
    k_rc_22: 22 => StrToBase("0000000080000001", 16);
    k_rc_23: 23 => StrToBase("8000000080008008", 16);

    #[k::equation(owise)]
    k_rc_other: _ => 0;
}

#[k::function(total, internal)]
pub fn KeccakRho(idx: Term<Int>) -> Term<Int>;

k::equations! {
    for KeccakRho;

    k_rho_00: 0 => 0;
    k_rho_01: 1 => 1;
    k_rho_02: 2 => 62;
    k_rho_03: 3 => 28;
    k_rho_04: 4 => 27;
    k_rho_05: 5 => 36;
    k_rho_06: 6 => 44;
    k_rho_07: 7 => 6;
    k_rho_08: 8 => 55;
    k_rho_09: 9 => 20;
    k_rho_10: 10 => 3;
    k_rho_11: 11 => 10;
    k_rho_12: 12 => 43;
    k_rho_13: 13 => 25;
    k_rho_14: 14 => 39;
    k_rho_15: 15 => 41;
    k_rho_16: 16 => 45;
    k_rho_17: 17 => 15;
    k_rho_18: 18 => 21;
    k_rho_19: 19 => 8;
    k_rho_20: 20 => 18;
    k_rho_21: 21 => 2;
    k_rho_22: 22 => 61;
    k_rho_23: 23 => 56;
    k_rho_24: 24 => 14;

    #[k::equation(owise)]
    k_rho_other: _ => 0;
}

#[k::function(total, internal)]
pub fn KeccakPad(bs: Term<IntList>) -> Term<IntList> {
    KeccakPadRem(bs, int::rem_euclid(IntListLen(bs), 136))
}

#[k::function(total, internal)]
pub fn KeccakPadRem(bs: Term<IntList>, rem: Term<Int>) -> Term<IntList> {
    if rem == 135 {
        AppendIntList(bs, IntListCtor::Cons(129, IntListCtor::Nil()))
    } else {
        AppendIntList(
            bs,
            IntListCtor::Cons(
                1,
                AppendIntList(
                    RepeatZeros(134 - rem),
                    IntListCtor::Cons(128, IntListCtor::Nil()),
                ),
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn KeccakAbsorbBlock(
    lane: Term<Int>,
    block: Term<IntList>,
    st: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    if lane >= 17 {
        st
    } else {
        KeccakAbsorbBlock(
            lane + 1,
            DropIntList(8, block),
            map::update(
                st,
                lane,
                int::bit_xor(
                    MapGetInt(st, lane),
                    LeBytesToIntRaw(TakeIntList(8, block), 0, 0),
                ),
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn KeccakColParity(st: Term<Map<Int, Int>>, x: Term<Int>) -> Term<Int> {
    int::bit_xor(
        int::bit_xor(
            int::bit_xor(
                int::bit_xor(
                    MapGetInt(st, x),
                    MapGetInt(st, x + 5),
                ),
                MapGetInt(st, x + 10),
            ),
            MapGetInt(st, x + 15),
        ),
        MapGetInt(st, x + 20),
    )
}

#[k::function(total, internal)]
pub fn KeccakThetaD(c: Term<Map<Int, Int>>, x: Term<Int>) -> Term<Int> {
    int::bit_xor(
        MapGetInt(c, int::rem_euclid(x + 4, 5)),
        Rotl64(MapGetInt(c, int::rem_euclid(x + 1, 5)), 1),
    )
}

#[k::function(total, internal)]
pub fn KeccakComputeC(
    x: Term<Int>,
    st: Term<Map<Int, Int>>,
    c: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    if x >= 5 {
        c
    } else {
        KeccakComputeC(x + 1, st, map::update(c, x, KeccakColParity(st, x)))
    }
}

#[k::function(total, internal)]
pub fn KeccakApplyTheta(
    idx: Term<Int>,
    st: Term<Map<Int, Int>>,
    c: Term<Map<Int, Int>>,
    out: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    if idx >= 25 {
        out
    } else {
        KeccakApplyTheta(
            idx + 1,
            st,
            c,
            map::update(
                out,
                idx,
                int::bit_xor(
                    MapGetInt(st, idx),
                    KeccakThetaD(c, int::rem_euclid(idx, 5)),
                ),
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn KeccakRhoPi(
    idx: Term<Int>,
    st: Term<Map<Int, Int>>,
    b: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    if idx >= 25 {
        b
    } else {
        KeccakRhoPi(
            idx + 1,
            st,
            KeccakRhoPiWrite(
                int::rem_euclid(idx, 5),
                int::div_euclid(idx, 5),
                Rotl64(MapGetInt(st, idx), KeccakRho(idx)),
                b,
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn KeccakRhoPiWrite(
    x: Term<Int>,
    y: Term<Int>,
    val: Term<Int>,
    b: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    map::update(b, y + 5 * int::rem_euclid(2 * x + 3 * y, 5), val)
}

#[k::function(total, internal)]
pub fn KeccakChi(
    idx: Term<Int>,
    b: Term<Map<Int, Int>>,
    out: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    if idx >= 25 {
        out
    } else {
        KeccakChi(
            idx + 1,
            b,
            KeccakChiWrite(
                idx,
                int::rem_euclid(idx, 5),
                int::div_euclid(idx, 5),
                b,
                out,
            ),
        )
    }
}

#[k::function(total, internal)]
pub fn KeccakChiWrite(
    idx: Term<Int>,
    x: Term<Int>,
    y: Term<Int>,
    b: Term<Map<Int, Int>>,
    out: Term<Map<Int, Int>>,
) -> Term<Map<Int, Int>> {
    map::update(
        out,
        idx,
        int::bit_xor(
            MapGetInt(b, idx),
            int::bit_and(
                int::bit_xor(MapGetInt(b, int::rem_euclid(x + 1, 5) + 5 * y), Mask64()),
                MapGetInt(b, int::rem_euclid(x + 2, 5) + 5 * y),
            ),
        ),
    )
}

#[k::function(total, internal)]
pub fn KeccakRound(r: Term<Int>, st: Term<Map<Int, Int>>) -> Term<Map<Int, Int>> {
    KeccakIota(
        r,
        KeccakChi(
            0,
            KeccakRhoPi(
                0,
                KeccakApplyTheta(0, st, KeccakComputeC(0, st, map::empty()), map::empty()),
                map::empty(),
            ),
            map::empty(),
        ),
    )
}

#[k::function(total, internal)]
pub fn KeccakIota(r: Term<Int>, st: Term<Map<Int, Int>>) -> Term<Map<Int, Int>> {
    map::update(st, 0, int::bit_xor(MapGetInt(st, 0), KeccakRc(r)))
}

#[k::function(total, internal)]
pub fn KeccakPermLoop(r: Term<Int>, st: Term<Map<Int, Int>>) -> Term<Map<Int, Int>> {
    if r >= 24 {
        st
    } else {
        KeccakPermLoop(r + 1, KeccakRound(r, st))
    }
}

#[k::function(total, internal)]
pub fn KeccakProcessBlocks(st: Term<Map<Int, Int>>, padded: Term<IntList>) -> Term<Map<Int, Int>>;

k::equations! {
    for KeccakProcessBlocks;
    use IntListCtor::*;

    keccak_pb_nil: (st, Nil()) => st;
    keccak_pb_step: (st, Cons(b, t)) =>
        KeccakProcessBlocks(
            KeccakPermLoop(0, KeccakAbsorbBlock(0, TakeIntList(136, Cons(b, t)), st)),
            DropIntList(136, Cons(b, t)),
        );
}

#[k::function(total, internal)]
pub fn KeccakSqueeze32(st: Term<Map<Int, Int>>) -> Term<IntList> {
    AppendIntList(
        IntToLeBytes(MapGetInt(st, 0), 8),
        AppendIntList(
            IntToLeBytes(MapGetInt(st, 1), 8),
            AppendIntList(
                IntToLeBytes(MapGetInt(st, 2), 8),
                IntToLeBytes(MapGetInt(st, 3), 8),
            ),
        ),
    )
}

/// Compute Keccak-256 digest (32 bytes) of a byte list.
#[k::function(total, internal)]
pub fn EvalKeccak256(bs: Term<IntList>) -> Term<IntList> {
    KeccakSqueeze32(KeccakProcessBlocks(map::empty(), KeccakPad(bs)))
}

