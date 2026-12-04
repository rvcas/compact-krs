//! Elliptic curve prime-field arithmetic, Edwards & Weierstrass group laws,
//! foreign-field public-input encoding/decoding, point compression/decompression,
//! and pure instruction evaluators for M1.3 (`Jubjub`, `Secp256k1`, `Secp256r1`,
//! `Curve25519`).

use k::Term;
use k::builtin::{Bool, Int, int};

use crate::semantics::bytes::{
    DropIntList, IntListLen, IntToLeBytes, LeBytesToInt, NthIntList, ReverseIntList, TakeIntList,
};
use crate::semantics::field::{FrModulus, Pow2, PowMod, StrToBase};
use crate::semantics::{
    AppendIntList, IntList, IntListCtor, RepeatZeros, RtType, RtTypeCtor, ValOrErr, ValOrErrCtor,
    ZkirVal, ZkirValCtor,
};

// ---------------------------------------------------------------------------
// Generic prime-field arithmetic modulo m
// ---------------------------------------------------------------------------

#[k::function(total, assumed = "m > 1", internal)]
pub fn ModAdd(a: Term<Int>, b: Term<Int>, m: Term<Int>) -> Term<Int> {
    int::rem_euclid(a + b, m)
}

#[k::function(total, assumed = "m > 1", internal)]
pub fn ModSub(a: Term<Int>, b: Term<Int>, m: Term<Int>) -> Term<Int> {
    int::rem_euclid(a - b, m)
}

#[k::function(total, assumed = "m > 1", internal)]
pub fn ModMul(a: Term<Int>, b: Term<Int>, m: Term<Int>) -> Term<Int> {
    int::rem_euclid(a * b, m)
}

#[k::function(total, internal)]
pub fn ModNeg(a: Term<Int>, m: Term<Int>) -> Term<Int> {
    if a == 0 {
        0
    } else {
        m - a
    }
}

#[k::function(total, assumed = "m is prime and 0 < a < m", internal)]
pub fn ModInv(a: Term<Int>, m: Term<Int>) -> Term<Int> {
    PowMod(a, m - 2, m)
}

/// Interpret little-endian bytes as an integer reduced modulo `m`.
#[k::function(total, internal)]
pub fn LeBytesToIntModP(
    bs: Term<IntList>,
    mult: Term<Int>,
    acc: Term<Int>,
    m: Term<Int>,
) -> Term<Int>;

k::equations! {
    for LeBytesToIntModP;
    use IntListCtor::*;

    le_b2imp_nil:  (Nil(), _, acc, _) => acc;
    le_b2imp_cons: (Cons(b, t), mult, acc, m) =>
        LeBytesToIntModP(t, ModMul(mult, 256, m), ModAdd(acc, ModMul(b, mult, m), m), m);
}

/// Interpret big-endian bytes as a non-negative integer.
#[k::function(total, internal)]
pub fn BeBytesToInt(bs: Term<IntList>, acc: Term<Int>) -> Term<Int>;

k::equations! {
    for BeBytesToInt;
    use IntListCtor::*;

    be_b2i_nil:  (Nil(), acc) => acc;
    be_b2i_cons: (Cons(b, t), acc) => BeBytesToInt(t, acc * 256 + b);
}

#[k::function(total, internal)]
pub fn AllZeroBytes(bs: Term<IntList>) -> Term<Bool>;

k::equations! {
    for AllZeroBytes;
    use IntListCtor::*;

    azb_nil:  Nil() => true;
    azb_cons: Cons(b, t) => b == 0 && AllZeroBytes(t);
}

// ---------------------------------------------------------------------------
// Curve & field parameters (matching midnight-curves 0.3.1 bit-for-bit)
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn JubjubScalarMod() -> Term<Int> {
    StrToBase(
        "0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7",
        16,
    )
}

#[k::function(total, internal)]
pub fn JubjubEdwardsD() -> Term<Int> {
    StrToBase(
        "2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1",
        16,
    )
}

#[k::function(total, internal)]
pub fn JubjubGenX() -> Term<Int> {
    StrToBase(
        "03ea5c4673a121ca35ed37ee3b172f5ee04315c657fbe375f512dfea318d56fe5",
        16,
    )
}

#[k::function(total, internal)]
pub fn JubjubGenY() -> Term<Int> {
    StrToBase(
        "57137b83ea6edb4f78f7d30d3f616cb3b9aa6e8e40808413c10cea38d50c55cb",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256k1BaseMod() -> Term<Int> {
    StrToBase(
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256k1ScalarMod() -> Term<Int> {
    StrToBase(
        "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256k1GenX() -> Term<Int> {
    StrToBase(
        "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256k1GenY() -> Term<Int> {
    StrToBase(
        "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256r1BaseMod() -> Term<Int> {
    StrToBase(
        "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256r1ScalarMod() -> Term<Int> {
    StrToBase(
        "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256r1B() -> Term<Int> {
    StrToBase(
        "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256r1GenX() -> Term<Int> {
    StrToBase(
        "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
        16,
    )
}

#[k::function(total, internal)]
pub fn Secp256r1GenY() -> Term<Int> {
    StrToBase(
        "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
        16,
    )
}

#[k::function(total, internal)]
pub fn Curve25519BaseMod() -> Term<Int> {
    StrToBase(
        "7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed",
        16,
    )
}

#[k::function(total, internal)]
pub fn Curve25519ScalarMod() -> Term<Int> {
    StrToBase(
        "1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",
        16,
    )
}

#[k::function(total, internal)]
pub fn Curve25519EdwardsD() -> Term<Int> {
    StrToBase(
        "52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3",
        16,
    )
}

#[k::function(total, internal)]
pub fn Curve25519GenX() -> Term<Int> {
    StrToBase(
        "216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a",
        16,
    )
}

#[k::function(total, internal)]
pub fn Curve25519GenY() -> Term<Int> {
    StrToBase(
        "6666666666666666666666666666666666666666666666666666666666666658",
        16,
    )
}

// ---------------------------------------------------------------------------
// Type classification & foreign-field limb layout
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn FieldModulus(ty: Term<RtType>) -> Term<Int>;

k::equations! {
    for FieldModulus;
    use RtTypeCtor::*;

    fmod_native:  TNative() => FrModulus();
    fmod_jj_s:    TJubjubScalar() => JubjubScalarMod();
    fmod_k256_b:  TSecp256k1Base() => Secp256k1BaseMod();
    fmod_k256_s:  TSecp256k1Scalar() => Secp256k1ScalarMod();
    fmod_p256_b:  TSecp256r1Base() => Secp256r1BaseMod();
    fmod_p256_s:  TSecp256r1Scalar() => Secp256r1ScalarMod();
    fmod_25519_b: TCurve25519Base() => Curve25519BaseMod();
    fmod_25519_s: TCurve25519Scalar() => Curve25519ScalarMod();

    #[k::equation(owise)]
    fmod_other: _ => 0;
}

/// Low-batch bit width for foreign-field public-input encoding (`204` for Curve25519Scalar, `192` for others).
#[k::function(total, internal)]
pub fn ForeignLoBits(ty: Term<RtType>) -> Term<Int>;

k::equations! {
    for ForeignLoBits;
    use RtTypeCtor::*;

    flobits_c25519_s: TCurve25519Scalar() => 204;

    #[k::equation(owise)]
    flobits_other: _ => 192;
}

/// High-batch bit width for foreign-field public-input encoding (`51` for Curve25519Scalar, `64` for others).
#[k::function(total, internal)]
pub fn ForeignHiBits(ty: Term<RtType>) -> Term<Int>;

k::equations! {
    for ForeignHiBits;
    use RtTypeCtor::*;

    fhibits_c25519_s: TCurve25519Scalar() => 51;

    #[k::equation(owise)]
    fhibits_other: _ => 64;
}

/// Encode a foreign-field element `v` (`0 <= v < m`) into 2 native `Fr` elements,
/// applying the unique-zero `-1` shift used by `midnight_circuits::AssignedField`.
#[k::function(total, assumed = "lo_bits >= 0 and m > 1", internal)]
pub fn EncodeForeignField(v: Term<Int>, m: Term<Int>, lo_bits: Term<Int>) -> Term<IntList> {
    EncodeForeignShifted(ModSub(v, 1, m), Pow2(lo_bits))
}

#[k::function(total, assumed = "base > 0", internal)]
pub fn EncodeForeignShifted(shifted: Term<Int>, base: Term<Int>) -> Term<IntList> {
    IntListCtor::Cons(
        int::rem_euclid(shifted, base),
        IntListCtor::Cons(int::div_euclid(shifted, base), IntListCtor::Nil()),
    )
}

/// Decode a foreign-field element from 2 native `Fr` elements `[f0, f1]` (canonical check).
#[k::function(total, internal)]
pub fn DecodeForeignField(ty: Term<RtType>, f0: Term<Int>, f1: Term<Int>) -> Term<ValOrErr> {
    DecodeForeignFieldParams(
        ty,
        f0,
        f1,
        FieldModulus(ty),
        Pow2(ForeignLoBits(ty)),
        Pow2(ForeignHiBits(ty)),
    )
}

#[k::function(total, internal)]
pub fn DecodeForeignFieldParams(
    ty: Term<RtType>,
    f0: Term<Int>,
    f1: Term<Int>,
    m: Term<Int>,
    lo_bound: Term<Int>,
    hi_bound: Term<Int>,
) -> Term<ValOrErr> {
    if f0 < 0 || f0 >= lo_bound || f1 < 0 || f1 >= hi_bound {
        ValOrErrCtor::ErrVal("foreign field limb out of range")
    } else if f0 + f1 * lo_bound >= m {
        ValOrErrCtor::ErrVal("non-canonical foreign field encoding")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VField(ty, ModAdd(f0 + f1 * lo_bound, 1, m)))
    }
}

/// Encode a curve point or non-native field value into its canonical `Fr` list.
#[k::function(total, internal)]
pub fn EncodeCurveVal(val: Term<ZkirVal>) -> Term<IntList>;

k::equations! {
    for EncodeCurveVal;
    use ZkirValCtor::*;
    use RtTypeCtor::*;
    use IntListCtor::*;

    enc_cv_jj_s: VField(TJubjubScalar(), s) => Cons(s, Nil());

    #[k::requires(ty.ne::<K>(TJubjubScalar()))]
    enc_cv_foreign: VField(ty, v) =>
        EncodeForeignField(v, FieldModulus(ty), ForeignLoBits(ty));

    enc_cv_jj_pt: VPointAffine(TJubjubPoint(), x, y) => Cons(x, Cons(y, Nil()));

    enc_cv_c25519_pt: VPointAffine(TCurve25519Point(), x, y) =>
        AppendIntList(
            EncodeForeignField(x, Curve25519BaseMod(), 192),
            EncodeForeignField(y, Curve25519BaseMod(), 192),
        );

    enc_cv_k256_pt: VPointAffine(TSecp256k1Point(), x, y) =>
        AppendIntList(
            EncodeForeignField(x, Secp256k1BaseMod(), 192),
            AppendIntList(
                EncodeForeignField(y, Secp256k1BaseMod(), 192),
                Cons(0, Nil()),
            ),
        );

    enc_cv_p256_pt: VPointAffine(TSecp256r1Point(), x, y) =>
        AppendIntList(
            EncodeForeignField(x, Secp256r1BaseMod(), 192),
            AppendIntList(
                EncodeForeignField(y, Secp256r1BaseMod(), 192),
                Cons(0, Nil()),
            ),
        );

    enc_cv_k256_inf: VPointInf(TSecp256k1Point()) =>
        AppendIntList(
            EncodeForeignField(0, Secp256k1BaseMod(), 192),
            AppendIntList(
                EncodeForeignField(0, Secp256k1BaseMod(), 192),
                Cons(1, Nil()),
            ),
        );

    enc_cv_p256_inf: VPointInf(TSecp256r1Point()) =>
        AppendIntList(
            EncodeForeignField(0, Secp256r1BaseMod(), 192),
            AppendIntList(
                EncodeForeignField(0, Secp256r1BaseMod(), 192),
                Cons(1, Nil()),
            ),
        );

    #[k::equation(owise)]
    enc_cv_other: _ => Nil();
}

// ---------------------------------------------------------------------------
// Twisted Edwards curve arithmetic (a = -1): Jubjub & Curve25519
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn EdwardsOnCurve(x: Term<Int>, y: Term<Int>, p: Term<Int>, d: Term<Int>) -> Term<Bool> {
    ModSub(ModMul(y, y, p), ModMul(x, x, p), p)
        == ModAdd(
            1,
            ModMul(d, ModMul(ModMul(x, x, p), ModMul(y, y, p), p), p),
            p,
        )
}

#[k::function(total, internal)]
pub fn EdwardsAdd(
    ty: Term<RtType>,
    x1: Term<Int>,
    y1: Term<Int>,
    x2: Term<Int>,
    y2: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
) -> Term<ZkirVal> {
    EdwardsAddWithT(
        ty,
        x1,
        y1,
        x2,
        y2,
        ModMul(d, ModMul(ModMul(x1, x2, p), ModMul(y1, y2, p), p), p),
        p,
    )
}

#[k::function(total, internal)]
pub fn EdwardsAddWithT(
    ty: Term<RtType>,
    x1: Term<Int>,
    y1: Term<Int>,
    x2: Term<Int>,
    y2: Term<Int>,
    t: Term<Int>,
    p: Term<Int>,
) -> Term<ZkirVal> {
    ZkirValCtor::VPointAffine(
        ty,
        ModMul(
            ModAdd(ModMul(x1, y2, p), ModMul(y1, x2, p), p),
            ModInv(ModAdd(1, t, p), p),
            p,
        ),
        ModMul(
            ModAdd(ModMul(y1, y2, p), ModMul(x1, x2, p), p),
            ModInv(ModSub(1, t, p), p),
            p,
        ),
    )
}

#[k::function(total, assumed = "s >= 0; terminates by halving s", internal)]
pub fn EdwardsScalarMul(
    ty: Term<RtType>,
    px: Term<Int>,
    py: Term<Int>,
    s: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
) -> Term<ZkirVal> {
    EdwardsScalarMulLoop(
        ty,
        ZkirValCtor::VPointAffine(ty, 0, 1),
        ZkirValCtor::VPointAffine(ty, px, py),
        s,
        p,
        d,
    )
}

#[k::function(total, assumed = "s >= 0; terminates by halving s", internal)]
pub fn EdwardsScalarMulLoop(
    ty: Term<RtType>,
    acc: Term<ZkirVal>,
    base: Term<ZkirVal>,
    s: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
) -> Term<ZkirVal> {
    if s <= 0 {
        acc
    } else if int::rem_euclid(s, 2) == 1 {
        EdwardsScalarMulLoop(
            ty,
            EdwardsAddVals(ty, acc, base, p, d),
            EdwardsAddVals(ty, base, base, p, d),
            int::div_euclid(s, 2),
            p,
            d,
        )
    } else {
        EdwardsScalarMulLoop(
            ty,
            acc,
            EdwardsAddVals(ty, base, base, p, d),
            int::div_euclid(s, 2),
            p,
            d,
        )
    }
}

#[k::function(total, internal)]
pub fn EdwardsAddVals(
    ty: Term<RtType>,
    a: Term<ZkirVal>,
    b: Term<ZkirVal>,
    p: Term<Int>,
    d: Term<Int>,
) -> Term<ZkirVal>;

k::equations! {
    for EdwardsAddVals;
    use ZkirValCtor::*;

    ed_av_ok: (ty, VPointAffine(_, x1, y1), VPointAffine(_, x2, y2), p, d) =>
        EdwardsAdd(ty, x1, y1, x2, y2, p, d);

    #[k::equation(owise)]
    ed_av_other: (ty, _, _, _, _) => VPointAffine(ty, 0, 1);
}

#[k::function(total, internal)]
pub fn IsEdwardsIdentity(pt: Term<ZkirVal>) -> Term<Bool>;

k::equations! {
    for IsEdwardsIdentity;
    use ZkirValCtor::*;

    is_ed_id_ok: VPointAffine(_, x, y) => x == 0 && y == 1;

    #[k::equation(owise)]
    is_ed_id_other: _ => false;
}

/// Prime-order subgroup check on twisted Edwards curve: `on_curve && r * P == (0, 1)`.
#[k::function(total, internal)]
pub fn EdwardsInSubgroup(
    ty: Term<RtType>,
    x: Term<Int>,
    y: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
    r: Term<Int>,
) -> Term<Bool> {
    if !EdwardsOnCurve(x, y, p, d) {
        false
    } else {
        IsEdwardsIdentity(EdwardsScalarMul(ty, x, y, r, p, d))
    }
}

// ---------------------------------------------------------------------------
// Short Weierstrass curve arithmetic (y^2 = x^3 + ax + b): Secp256k1 & Secp256r1
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn WeierstrassOnCurve(
    x: Term<Int>,
    y: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<Bool> {
    ModMul(y, y, p)
        == ModAdd(
            ModAdd(ModMul(ModMul(x, x, p), x, p), ModMul(a, x, p), p),
            b,
            p,
        )
}

#[k::function(total, internal)]
pub fn WeierstrassAdd(
    ty: Term<RtType>,
    p1: Term<ZkirVal>,
    p2: Term<ZkirVal>,
    p: Term<Int>,
    a: Term<Int>,
) -> Term<ZkirVal>;

k::equations! {
    for WeierstrassAdd;
    use ZkirValCtor::*;

    w_add_inf_both: (ty, VPointInf(_), VPointInf(_), _, _) => VPointInf(ty);
    w_add_inf_l: (_, VPointInf(_), VPointAffine(t, x, y), _, _) => VPointAffine(t, x, y);
    w_add_inf_r: (_, VPointAffine(t, x, y), VPointInf(_), _, _) => VPointAffine(t, x, y);
    w_add_aff: (ty, VPointAffine(_, x1, y1), VPointAffine(_, x2, y2), p, a) =>
        WeierstrassAddAffine(ty, x1, y1, x2, y2, p, a);

    #[k::equation(owise)]
    w_add_other: (ty, _, _, _, _) => VPointInf(ty);
}

#[k::function(total, internal)]
pub fn WeierstrassAddAffine(
    ty: Term<RtType>,
    x1: Term<Int>,
    y1: Term<Int>,
    x2: Term<Int>,
    y2: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
) -> Term<ZkirVal> {
    if x1 == x2 {
        if ModAdd(y1, y2, p) == 0 {
            ZkirValCtor::VPointInf(ty)
        } else {
            WeierstrassFromSlope(
                ty,
                x1,
                y1,
                x2,
                ModMul(
                    ModAdd(ModMul(3, ModMul(x1, x1, p), p), a, p),
                    ModInv(ModMul(2, y1, p), p),
                    p,
                ),
                p,
            )
        }
    } else {
        WeierstrassFromSlope(
            ty,
            x1,
            y1,
            x2,
            ModMul(ModSub(y2, y1, p), ModInv(ModSub(x2, x1, p), p), p),
            p,
        )
    }
}

#[k::function(total, internal)]
pub fn WeierstrassFromSlope(
    ty: Term<RtType>,
    x1: Term<Int>,
    y1: Term<Int>,
    x2: Term<Int>,
    lam: Term<Int>,
    p: Term<Int>,
) -> Term<ZkirVal> {
    WeierstrassFinish(
        ty,
        x1,
        y1,
        lam,
        ModSub(ModSub(ModMul(lam, lam, p), x1, p), x2, p),
        p,
    )
}

#[k::function(total, internal)]
pub fn WeierstrassFinish(
    ty: Term<RtType>,
    x1: Term<Int>,
    y1: Term<Int>,
    lam: Term<Int>,
    x3: Term<Int>,
    p: Term<Int>,
) -> Term<ZkirVal> {
    ZkirValCtor::VPointAffine(ty, x3, ModSub(ModMul(lam, ModSub(x1, x3, p), p), y1, p))
}

#[k::function(total, assumed = "s >= 0; terminates by halving s", internal)]
pub fn WeierstrassScalarMul(
    ty: Term<RtType>,
    pt: Term<ZkirVal>,
    s: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
) -> Term<ZkirVal> {
    WeierstrassScalarMulLoop(ty, ZkirValCtor::VPointInf(ty), pt, s, p, a)
}

#[k::function(total, assumed = "s >= 0; terminates by halving s", internal)]
pub fn WeierstrassScalarMulLoop(
    ty: Term<RtType>,
    acc: Term<ZkirVal>,
    base: Term<ZkirVal>,
    s: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
) -> Term<ZkirVal> {
    if s <= 0 {
        acc
    } else if int::rem_euclid(s, 2) == 1 {
        WeierstrassScalarMulLoop(
            ty,
            WeierstrassAdd(ty, acc, base, p, a),
            WeierstrassAdd(ty, base, base, p, a),
            int::div_euclid(s, 2),
            p,
            a,
        )
    } else {
        WeierstrassScalarMulLoop(
            ty,
            acc,
            WeierstrassAdd(ty, base, base, p, a),
            int::div_euclid(s, 2),
            p,
            a,
        )
    }
}

// ---------------------------------------------------------------------------
// Unified curve dispatchers (Add, Neg, EcMul, EcMulGenerator, Coords)
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn CurveAddPoints(ty: Term<RtType>, p1: Term<ZkirVal>, p2: Term<ZkirVal>) -> Term<ZkirVal>;

k::equations! {
    for CurveAddPoints;
    use RtTypeCtor::*;

    cadd_jj: (TJubjubPoint(), p1, p2) =>
        EdwardsAddVals(TJubjubPoint(), p1, p2, FrModulus(), JubjubEdwardsD());
    cadd_c25519: (TCurve25519Point(), p1, p2) =>
        EdwardsAddVals(TCurve25519Point(), p1, p2, Curve25519BaseMod(), Curve25519EdwardsD());
    cadd_k256: (TSecp256k1Point(), p1, p2) =>
        WeierstrassAdd(TSecp256k1Point(), p1, p2, Secp256k1BaseMod(), 0);
    cadd_p256: (TSecp256r1Point(), p1, p2) =>
        WeierstrassAdd(TSecp256r1Point(), p1, p2, Secp256r1BaseMod(), Secp256r1BaseMod() - 3);

    #[k::equation(owise)]
    cadd_other: (_, p1, _) => p1;
}

#[k::function(total, internal)]
pub fn CurveNegPoint(pt: Term<ZkirVal>) -> Term<ZkirVal>;

k::equations! {
    for CurveNegPoint;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    cneg_jj:     VPointAffine(TJubjubPoint(), x, y) =>
        VPointAffine(TJubjubPoint(), ModNeg(x, FrModulus()), y);
    cneg_c25519: VPointAffine(TCurve25519Point(), x, y) =>
        VPointAffine(TCurve25519Point(), ModNeg(x, Curve25519BaseMod()), y);
    cneg_k256:   VPointAffine(TSecp256k1Point(), x, y) =>
        VPointAffine(TSecp256k1Point(), x, ModNeg(y, Secp256k1BaseMod()));
    cneg_p256:   VPointAffine(TSecp256r1Point(), x, y) =>
        VPointAffine(TSecp256r1Point(), x, ModNeg(y, Secp256r1BaseMod()));
    cneg_inf:    VPointInf(ty) => VPointInf(ty);

    #[k::equation(owise)]
    cneg_other: p => p;
}

#[k::function(total, internal)]
pub fn EvalEcMul(vp: Term<ValOrErr>, vs: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalEcMul;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    eval_ecmul_err_p: (ErrVal(msg), _) => ErrVal(msg);
    eval_ecmul_err_s: (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    eval_ecmul_jj: (OkVal(VPointAffine(TJubjubPoint(), x, y)), OkVal(VField(TJubjubScalar(), s))) =>
        OkVal(EdwardsScalarMul(TJubjubPoint(), x, y, s, FrModulus(), JubjubEdwardsD()));

    eval_ecmul_c25519: (OkVal(VPointAffine(TCurve25519Point(), x, y)), OkVal(VField(TCurve25519Scalar(), s))) =>
        OkVal(EdwardsScalarMul(TCurve25519Point(), x, y, s, Curve25519BaseMod(), Curve25519EdwardsD()));

    eval_ecmul_k256_aff: (OkVal(VPointAffine(TSecp256k1Point(), x, y)), OkVal(VField(TSecp256k1Scalar(), s))) =>
        OkVal(WeierstrassScalarMul(TSecp256k1Point(), VPointAffine(TSecp256k1Point(), x, y), s, Secp256k1BaseMod(), 0));
    eval_ecmul_k256_inf: (OkVal(VPointInf(TSecp256k1Point())), OkVal(VField(TSecp256k1Scalar(), _))) =>
        OkVal(VPointInf(TSecp256k1Point()));

    eval_ecmul_p256_aff: (OkVal(VPointAffine(TSecp256r1Point(), x, y)), OkVal(VField(TSecp256r1Scalar(), s))) =>
        OkVal(WeierstrassScalarMul(TSecp256r1Point(), VPointAffine(TSecp256r1Point(), x, y), s, Secp256r1BaseMod(), Secp256r1BaseMod() - 3));
    eval_ecmul_p256_inf: (OkVal(VPointInf(TSecp256r1Point())), OkVal(VField(TSecp256r1Scalar(), _))) =>
        OkVal(VPointInf(TSecp256r1Point()));

    #[k::equation(owise)]
    eval_ecmul_bad: (_, _) => ErrVal("unsupported ec_mul types");
}

#[k::function(total, internal)]
pub fn EvalEcMulGenerator(vs: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalEcMulGenerator;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    eval_ecmulg_err: ErrVal(msg) => ErrVal(msg);
    eval_ecmulg_jj: OkVal(VField(TJubjubScalar(), s)) =>
        OkVal(EdwardsScalarMul(TJubjubPoint(), JubjubGenX(), JubjubGenY(), s, FrModulus(), JubjubEdwardsD()));
    eval_ecmulg_k256: OkVal(VField(TSecp256k1Scalar(), s)) =>
        OkVal(WeierstrassScalarMul(TSecp256k1Point(), VPointAffine(TSecp256k1Point(), Secp256k1GenX(), Secp256k1GenY()), s, Secp256k1BaseMod(), 0));
    eval_ecmulg_p256: OkVal(VField(TSecp256r1Scalar(), s)) =>
        OkVal(WeierstrassScalarMul(TSecp256r1Point(), VPointAffine(TSecp256r1Point(), Secp256r1GenX(), Secp256r1GenY()), s, Secp256r1BaseMod(), Secp256r1BaseMod() - 3));
    eval_ecmulg_c25519: OkVal(VField(TCurve25519Scalar(), s)) =>
        OkVal(EdwardsScalarMul(TCurve25519Point(), Curve25519GenX(), Curve25519GenY(), s, Curve25519BaseMod(), Curve25519EdwardsD()));

    #[k::equation(owise)]
    eval_ecmulg_bad: _ => ErrVal("unsupported ec_mul_generator scalar type");
}

#[k::function(total, assumed = "JubjubScalarMod() is the non-zero Jubjub scalar prime", internal)]
pub fn EvalJubjubScalarFromNative(vn: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalJubjubScalarFromNative;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    eval_jsfn_err: ErrVal(msg) => ErrVal(msg);
    eval_jsfn_ok:  OkVal(VNative(x)) =>
        OkVal(VField(TJubjubScalar(), int::rem_euclid(x, JubjubScalarMod())));

    #[k::equation(owise)]
    eval_jsfn_bad: _ => ErrVal("jubjub_scalar_from_native expects Native operand");
}

#[k::function(total, internal)]
pub fn EvalFromCoordinates(vx: Term<ValOrErr>, vy: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for EvalFromCoordinates;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    eval_fc_err_x: (ErrVal(msg), _) => ErrVal(msg);
    eval_fc_err_y: (OkVal(_), ErrVal(msg)) => ErrVal(msg);

    eval_fc_jj: (OkVal(VNative(x)), OkVal(VNative(y))) => CheckFromCoordsEdwards(
        TJubjubPoint(),
        x,
        y,
        FrModulus(),
        JubjubEdwardsD(),
        JubjubScalarMod(),
    );

    eval_fc_k256: (OkVal(VField(TSecp256k1Base(), x)), OkVal(VField(TSecp256k1Base(), y))) =>
        CheckFromCoordsWeierstrass(TSecp256k1Point(), x, y, Secp256k1BaseMod(), 0, 7);

    eval_fc_p256: (OkVal(VField(TSecp256r1Base(), x)), OkVal(VField(TSecp256r1Base(), y))) =>
        CheckFromCoordsWeierstrass(
            TSecp256r1Point(),
            x,
            y,
            Secp256r1BaseMod(),
            Secp256r1BaseMod() - 3,
            Secp256r1B(),
        );

    eval_fc_c25519: (OkVal(VField(TCurve25519Base(), x)), OkVal(VField(TCurve25519Base(), y))) =>
        CheckFromCoordsEdwards(
            TCurve25519Point(),
            x,
            y,
            Curve25519BaseMod(),
            Curve25519EdwardsD(),
            Curve25519ScalarMod(),
        );

    #[k::equation(owise)]
    eval_fc_bad: (_, _) => ErrVal("unsupported from_coordinates types");
}

#[k::function(total, internal)]
pub fn CheckFromCoordsEdwards(
    ty: Term<RtType>,
    x: Term<Int>,
    y: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
    r: Term<Int>,
) -> Term<ValOrErr> {
    if EdwardsInSubgroup(ty, x, y, p, d, r) {
        ValOrErrCtor::OkVal(ZkirValCtor::VPointAffine(ty, x, y))
    } else {
        ValOrErrCtor::ErrVal("coordinates not in Edwards prime-order subgroup")
    }
}

#[k::function(total, internal)]
pub fn CheckFromCoordsWeierstrass(
    ty: Term<RtType>,
    x: Term<Int>,
    y: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<ValOrErr> {
    if WeierstrassOnCurve(x, y, p, a, b) {
        ValOrErrCtor::OkVal(ZkirValCtor::VPointAffine(ty, x, y))
    } else {
        ValOrErrCtor::ErrVal("coordinates not on Weierstrass curve")
    }
}

// ---------------------------------------------------------------------------
// Curve decoding from public-input limbs (DecodeCurveTypedFrs)
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn DecodeCurveTypedFrs(ty: Term<RtType>, xs: Term<IntList>) -> Term<ValOrErr>;

k::equations! {
    for DecodeCurveTypedFrs;
    use RtTypeCtor::*;
    use IntListCtor::*;
    use ValOrErrCtor::*;

    dec_c_jj_s: (TJubjubScalar(), Cons(s, Nil())) => DecodeJubjubScalar(s);
    dec_c_jj_pt: (TJubjubPoint(), Cons(x, Cons(y, Nil()))) => CheckFromCoordsEdwards(
        TJubjubPoint(),
        x,
        y,
        FrModulus(),
        JubjubEdwardsD(),
        JubjubScalarMod(),
    );

    dec_c_k256_b:  (TSecp256k1Base(), Cons(f0, Cons(f1, Nil()))) =>
        DecodeForeignField(TSecp256k1Base(), f0, f1);
    dec_c_k256_s:  (TSecp256k1Scalar(), Cons(f0, Cons(f1, Nil()))) =>
        DecodeForeignField(TSecp256k1Scalar(), f0, f1);
    dec_c_p256_b:  (TSecp256r1Base(), Cons(f0, Cons(f1, Nil()))) =>
        DecodeForeignField(TSecp256r1Base(), f0, f1);
    dec_c_p256_s:  (TSecp256r1Scalar(), Cons(f0, Cons(f1, Nil()))) =>
        DecodeForeignField(TSecp256r1Scalar(), f0, f1);
    dec_c_25519_b: (TCurve25519Base(), Cons(f0, Cons(f1, Nil()))) =>
        DecodeForeignField(TCurve25519Base(), f0, f1);
    dec_c_25519_s: (TCurve25519Scalar(), Cons(f0, Cons(f1, Nil()))) =>
        DecodeForeignField(TCurve25519Scalar(), f0, f1);

    dec_c_25519_pt: (TCurve25519Point(), Cons(x0, Cons(x1, Cons(y0, Cons(y1, Nil()))))) =>
        DecodeCurve25519PointCoords(
            DecodeForeignField(TCurve25519Base(), x0, x1),
            DecodeForeignField(TCurve25519Base(), y0, y1),
        );

    dec_c_k256_pt: (TSecp256k1Point(), Cons(x0, Cons(x1, Cons(y0, Cons(y1, Cons(is_id, Nil())))))) =>
        DecodeWeierstrassPointCoords(
            TSecp256k1Point(),
            DecodeForeignField(TSecp256k1Base(), x0, x1),
            DecodeForeignField(TSecp256k1Base(), y0, y1),
            is_id,
            Secp256k1BaseMod(),
            0,
            7,
        );

    dec_c_p256_pt: (TSecp256r1Point(), Cons(x0, Cons(x1, Cons(y0, Cons(y1, Cons(is_id, Nil())))))) =>
        DecodeWeierstrassPointCoords(
            TSecp256r1Point(),
            DecodeForeignField(TSecp256r1Base(), x0, x1),
            DecodeForeignField(TSecp256r1Base(), y0, y1),
            is_id,
            Secp256r1BaseMod(),
            Secp256r1BaseMod() - 3,
            Secp256r1B(),
        );

    #[k::equation(owise)]
    dec_c_bad: (_, _) => ErrVal("invalid curve encoded length");
}

#[k::function(total, internal)]
pub fn DecodeJubjubScalar(s: Term<Int>) -> Term<ValOrErr> {
    if s >= 0 && s < JubjubScalarMod() {
        ValOrErrCtor::OkVal(ZkirValCtor::VField(RtTypeCtor::TJubjubScalar(), s))
    } else {
        ValOrErrCtor::ErrVal("non-canonical JubjubScalar encoding")
    }
}

#[k::function(total, internal)]
pub fn DecodeCurve25519PointCoords(vx: Term<ValOrErr>, vy: Term<ValOrErr>) -> Term<ValOrErr>;

k::equations! {
    for DecodeCurve25519PointCoords;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    dec_c25519_err_x: (ErrVal(msg), _) => ErrVal(msg);
    dec_c25519_err_y: (OkVal(_), ErrVal(msg)) => ErrVal(msg);
    dec_c25519_ok: (OkVal(VField(_, x)), OkVal(VField(_, y))) => CheckFromCoordsEdwards(
        TCurve25519Point(),
        x,
        y,
        Curve25519BaseMod(),
        Curve25519EdwardsD(),
        Curve25519ScalarMod(),
    );

    #[k::equation(owise)]
    dec_c25519_bad: (_, _) => ErrVal("invalid Curve25519 point coordinates");
}

#[k::function(total, internal)]
pub fn DecodeWeierstrassPointCoords(
    ty: Term<RtType>,
    vx: Term<ValOrErr>,
    vy: Term<ValOrErr>,
    is_id: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<ValOrErr>;

k::equations! {
    for DecodeWeierstrassPointCoords;
    use ValOrErrCtor::*;
    use ZkirValCtor::*;

    dec_w_err_x: (_, ErrVal(msg), _, _, _, _, _) => ErrVal(msg);
    dec_w_err_y: (_, OkVal(_), ErrVal(msg), _, _, _, _) => ErrVal(msg);
    dec_w_ok: (ty, OkVal(VField(_, x)), OkVal(VField(_, y)), is_id, p, a, b) =>
        DecodeWeierstrassPointCheck(ty, x, y, is_id, p, a, b);

    #[k::equation(owise)]
    dec_w_bad: (_, _, _, _, _, _, _) => ErrVal("invalid Weierstrass point coordinates");
}

#[k::function(total, internal)]
pub fn DecodeWeierstrassPointCheck(
    ty: Term<RtType>,
    x: Term<Int>,
    y: Term<Int>,
    is_id: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<ValOrErr> {
    if is_id == 1 {
        if x == 0 && y == 0 {
            ValOrErrCtor::OkVal(ZkirValCtor::VPointInf(ty))
        } else {
            ValOrErrCtor::ErrVal("non-canonical Weierstrass identity encoding")
        }
    } else if is_id == 0 {
        CheckFromCoordsWeierstrass(ty, x, y, p, a, b)
    } else {
        ValOrErrCtor::ErrVal("non-canonical Weierstrass is_id flag")
    }
}

// ---------------------------------------------------------------------------
// Point compression (`ToBytes`) & decompression (`FromBytes`)
// ---------------------------------------------------------------------------

/// Compress Edwards `(x, y)` into 32 LE bytes of `y` with `x mod 2` in bit 255.
#[k::function(total, internal)]
pub fn CompressEdwards(x: Term<Int>, y: Term<Int>) -> Term<IntList> {
    CompressEdwardsSetSign(IntToLeBytes(y, 32), int::rem_euclid(x, 2))
}

#[k::function(total, internal)]
pub fn CompressEdwardsSetSign(y_bytes: Term<IntList>, sign: Term<Int>) -> Term<IntList> {
    AppendIntList(
        TakeIntList(31, y_bytes),
        IntListCtor::Cons(NthIntList(31, y_bytes) + 128 * sign, IntListCtor::Nil()),
    )
}

/// Compress Weierstrass affine `(x, y)` into 33 SEC1 bytes (`0x02 | (y mod 2)` ++ BE(x)).
#[k::function(total, internal)]
pub fn CompressSec1Affine(x: Term<Int>, y: Term<Int>) -> Term<IntList> {
    IntListCtor::Cons(
        2 + int::rem_euclid(y, 2),
        ReverseIntList(IntToLeBytes(x, 32), IntListCtor::Nil()),
    )
}

/// `ToBytes` / `IntoBytes32` for curve fields and points.
#[k::function(total, internal)]
pub fn CurveToBytes(val: Term<ZkirVal>, require32: Term<Bool>) -> Term<ValOrErr>;

k::equations! {
    for CurveToBytes;
    use ZkirValCtor::*;
    use RtTypeCtor::*;
    use ValOrErrCtor::*;

    ctb_field: (VField(_, v), _) => OkVal(VBytes(IntToLeBytes(v, 32)));
    ctb_jj: (VPointAffine(TJubjubPoint(), x, y), _) => OkVal(VBytes(CompressEdwards(x, y)));
    ctb_c25519: (VPointAffine(TCurve25519Point(), x, y), _) => OkVal(VBytes(CompressEdwards(x, y)));
    ctb_k256_aff: (VPointAffine(TSecp256k1Point(), x, y), req32) =>
        ReturnSec1Bytes(CompressSec1Affine(x, y), req32);
    ctb_p256_aff: (VPointAffine(TSecp256r1Point(), x, y), req32) =>
        ReturnSec1Bytes(CompressSec1Affine(x, y), req32);
    ctb_k256_inf: (VPointInf(TSecp256k1Point()), req32) =>
        ReturnSec1Bytes(RepeatZeros(33), req32);
    ctb_p256_inf: (VPointInf(TSecp256r1Point()), req32) =>
        ReturnSec1Bytes(RepeatZeros(33), req32);

    #[k::equation(owise)]
    ctb_other: (_, _) => ErrVal("unsupported to_bytes type");
}

#[k::function(total, internal)]
pub fn ReturnSec1Bytes(bs: Term<IntList>, require32: Term<Bool>) -> Term<ValOrErr> {
    if require32 {
        ValOrErrCtor::ErrVal("into_bytes32 requires 32-byte encoding")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VBytes(bs))
    }
}

/// Square root modulo `p = 2^255 - 19` (`p = 5 mod 8`); returns `-1` if non-residue.
#[k::function(total, internal)]
pub fn SqrtCurve25519(z: Term<Int>) -> Term<Int> {
    SqrtCurve25519Check(
        z,
        PowMod(
            z,
            int::div_euclid(Curve25519BaseMod() + 3, 8),
            Curve25519BaseMod(),
        ),
        Curve25519BaseMod(),
    )
}

#[k::function(total, internal)]
pub fn SqrtCurve25519Check(z: Term<Int>, cand: Term<Int>, p: Term<Int>) -> Term<Int> {
    if ModMul(cand, cand, p) == z {
        cand
    } else {
        SqrtCurve25519Alt(
            z,
            ModMul(cand, PowMod(2, int::div_euclid(p - 1, 4), p), p),
            p,
        )
    }
}

#[k::function(total, internal)]
pub fn SqrtCurve25519Alt(z: Term<Int>, cand: Term<Int>, p: Term<Int>) -> Term<Int> {
    if ModMul(cand, cand, p) == z {
        cand
    } else {
        -1
    }
}

/// Square root modulo BLS12-381 `Fr` (`p - 1 = 2^32 * q`, `z = 7` non-residue) via Tonelli-Shanks.
/// Returns `-1` if `n` is not a quadratic residue.
#[k::function(total, assumed = "Pow2(32) > 0", internal)]
pub fn SqrtFr(n: Term<Int>) -> Term<Int> {
    if n == 0 {
        0
    } else if PowMod(n, int::div_euclid(FrModulus() - 1, 2), FrModulus()) != 1 {
        -1
    } else {
        TonelliStart(n, int::div_euclid(FrModulus() - 1, Pow2(32)), FrModulus())
    }
}

#[k::function(total, internal)]
pub fn TonelliStart(n: Term<Int>, q: Term<Int>, p: Term<Int>) -> Term<Int> {
    TonelliLoop(
        32,
        PowMod(7, q, p),
        PowMod(n, q, p),
        PowMod(n, int::div_euclid(q + 1, 2), p),
        p,
    )
}

#[k::function(total, assumed = "m strictly decreases from 32 to 0", internal)]
pub fn TonelliLoop(
    m: Term<Int>,
    c: Term<Int>,
    t: Term<Int>,
    r: Term<Int>,
    p: Term<Int>,
) -> Term<Int> {
    if t == 1 {
        r
    } else {
        TonelliStep(m, c, t, r, TonelliFindI(t, 0, p), p)
    }
}

#[k::function(total, assumed = "t is a 2^i-th root of unity so loop terminates in < 32 steps", internal)]
pub fn TonelliFindI(cur: Term<Int>, i: Term<Int>, p: Term<Int>) -> Term<Int> {
    if cur == 1 {
        i
    } else {
        TonelliFindI(ModMul(cur, cur, p), i + 1, p)
    }
}

#[k::function(total, assumed = "0 < i < m <= 32", internal)]
pub fn TonelliStep(
    m: Term<Int>,
    c: Term<Int>,
    t: Term<Int>,
    r: Term<Int>,
    i: Term<Int>,
    p: Term<Int>,
) -> Term<Int> {
    TonelliAdvance(i, PowMod(c, Pow2(m - i - 1), p), t, r, p)
}

#[k::function(total, internal)]
pub fn TonelliAdvance(
    i: Term<Int>,
    b: Term<Int>,
    t: Term<Int>,
    r: Term<Int>,
    p: Term<Int>,
) -> Term<Int> {
    TonelliLoop(
        i,
        ModMul(b, b, p),
        ModMul(t, ModMul(b, b, p), p),
        ModMul(r, b, p),
        p,
    )
}

/// Decompress 32-byte Edwards point (`JubjubPoint` or `Curve25519Point`).
#[k::function(total, internal)]
pub fn DecompressEdwards(
    ty: Term<RtType>,
    bs: Term<IntList>,
    p: Term<Int>,
    d: Term<Int>,
    r: Term<Int>,
    is_jubjub: Term<Bool>,
) -> Term<ValOrErr> {
    if IntListLen(bs) != 32 {
        ValOrErrCtor::ErrVal("compressed Edwards point must be 32 bytes")
    } else {
        DecompressEdwardsParsed(
            ty,
            LeBytesToInt(
                AppendIntList(
                    TakeIntList(31, bs),
                    IntListCtor::Cons(
                        int::rem_euclid(NthIntList(31, bs), 128),
                        IntListCtor::Nil(),
                    ),
                ),
                1,
                0,
            ),
            int::div_euclid(NthIntList(31, bs), 128),
            p,
            d,
            r,
            is_jubjub,
        )
    }
}

#[k::function(total, internal)]
pub fn DecompressEdwardsParsed(
    ty: Term<RtType>,
    y: Term<Int>,
    sign: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
    r: Term<Int>,
    is_jubjub: Term<Bool>,
) -> Term<ValOrErr> {
    if y >= p {
        ValOrErrCtor::ErrVal("non-canonical compressed Edwards y coordinate")
    } else {
        DecompressEdwardsSolve(
            ty,
            y,
            sign,
            ModSub(ModMul(y, y, p), 1, p),
            ModAdd(1, ModMul(d, ModMul(y, y, p), p), p),
            p,
            d,
            r,
            is_jubjub,
        )
    }
}

#[k::function(total, internal)]
pub fn DecompressEdwardsSolve(
    ty: Term<RtType>,
    y: Term<Int>,
    sign: Term<Int>,
    num: Term<Int>,
    den: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
    r: Term<Int>,
    is_jubjub: Term<Bool>,
) -> Term<ValOrErr> {
    if den == 0 {
        ValOrErrCtor::ErrVal("invalid Edwards point encoding")
    } else if is_jubjub {
        DecompressEdwardsFinish(
            ty,
            SqrtFr(ModMul(num, ModInv(den, p), p)),
            y,
            sign,
            p,
            d,
            r,
        )
    } else {
        DecompressEdwardsFinish(
            ty,
            SqrtCurve25519(ModMul(num, ModInv(den, p), p)),
            y,
            sign,
            p,
            d,
            r,
        )
    }
}

#[k::function(total, internal)]
pub fn DecompressEdwardsFinish(
    ty: Term<RtType>,
    x_root: Term<Int>,
    y: Term<Int>,
    sign: Term<Int>,
    p: Term<Int>,
    d: Term<Int>,
    r: Term<Int>,
) -> Term<ValOrErr> {
    if x_root < 0 {
        ValOrErrCtor::ErrVal("invalid Edwards point encoding (no sqrt)")
    } else if x_root == 0 && sign == 1 {
        ValOrErrCtor::ErrVal("non-canonical Edwards negative zero x")
    } else if int::rem_euclid(x_root, 2) == sign {
        CheckFromCoordsEdwards(ty, x_root, y, p, d, r)
    } else {
        CheckFromCoordsEdwards(ty, ModNeg(x_root, p), y, p, d, r)
    }
}

/// Decompress 33-byte SEC1 compressed Weierstrass point (`p = 3 mod 4`).
#[k::function(total, internal)]
pub fn DecompressSec1(
    ty: Term<RtType>,
    bs: Term<IntList>,
    p: Term<Int>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<ValOrErr> {
    if IntListLen(bs) != 33 {
        ValOrErrCtor::ErrVal("SEC1 compressed point must be 33 bytes")
    } else if AllZeroBytes(bs) {
        ValOrErrCtor::OkVal(ZkirValCtor::VPointInf(ty))
    } else {
        DecompressSec1NonId(ty, NthIntList(0, bs), BeBytesToInt(DropIntList(1, bs), 0), p, a, b)
    }
}

#[k::function(total, internal)]
pub fn DecompressSec1NonId(
    ty: Term<RtType>,
    prefix: Term<Int>,
    x: Term<Int>,
    p: Term<Int>,
    a: Term<Int>,
    b: Term<Int>,
) -> Term<ValOrErr> {
    if (prefix != 2 && prefix != 3) || x >= p {
        ValOrErrCtor::ErrVal("invalid SEC1 compressed point")
    } else {
        DecompressSec1Root(
            ty,
            x,
            prefix - 2,
            ModAdd(ModAdd(ModMul(ModMul(x, x, p), x, p), ModMul(a, x, p), p), b, p),
            p,
        )
    }
}

#[k::function(total, internal)]
pub fn DecompressSec1Root(
    ty: Term<RtType>,
    x: Term<Int>,
    sign: Term<Int>,
    y2: Term<Int>,
    p: Term<Int>,
) -> Term<ValOrErr> {
    DecompressSec1Finish(ty, x, sign, y2, PowMod(y2, int::div_euclid(p + 1, 4), p), p)
}

#[k::function(total, internal)]
pub fn DecompressSec1Finish(
    ty: Term<RtType>,
    x: Term<Int>,
    sign: Term<Int>,
    y2: Term<Int>,
    y_root: Term<Int>,
    p: Term<Int>,
) -> Term<ValOrErr> {
    if ModMul(y_root, y_root, p) != y2 {
        ValOrErrCtor::ErrVal("SEC1 x coordinate not on curve")
    } else if y_root == 0 && sign == 1 {
        ValOrErrCtor::ErrVal("non-canonical SEC1 negative zero y")
    } else if int::rem_euclid(y_root, 2) == sign {
        ValOrErrCtor::OkVal(ZkirValCtor::VPointAffine(ty, x, y_root))
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VPointAffine(ty, x, ModNeg(y_root, p)))
    }
}

/// `FromBytes` / `FromBytes32` for curve fields and points.
#[k::function(total, internal)]
pub fn CurveFromBytes(
    bs: Term<IntList>,
    ty: Term<RtType>,
    require32: Term<Bool>,
) -> Term<ValOrErr>;

k::equations! {
    for CurveFromBytes;
    use RtTypeCtor::*;
    use ValOrErrCtor::*;

    cfb_jj_s:    (bs, TJubjubScalar(), req32) =>
        FromBytesField(bs, TJubjubScalar(), JubjubScalarMod(), req32);
    cfb_k256_b:  (bs, TSecp256k1Base(), req32) =>
        FromBytesField(bs, TSecp256k1Base(), Secp256k1BaseMod(), req32);
    cfb_k256_s:  (bs, TSecp256k1Scalar(), req32) =>
        FromBytesField(bs, TSecp256k1Scalar(), Secp256k1ScalarMod(), req32);
    cfb_p256_b:  (bs, TSecp256r1Base(), req32) =>
        FromBytesField(bs, TSecp256r1Base(), Secp256r1BaseMod(), req32);
    cfb_p256_s:  (bs, TSecp256r1Scalar(), req32) =>
        FromBytesField(bs, TSecp256r1Scalar(), Secp256r1ScalarMod(), req32);
    cfb_25519_b: (bs, TCurve25519Base(), req32) =>
        FromBytesField(bs, TCurve25519Base(), Curve25519BaseMod(), req32);
    cfb_25519_s: (bs, TCurve25519Scalar(), req32) =>
        FromBytesField(bs, TCurve25519Scalar(), Curve25519ScalarMod(), req32);

    cfb_jj_pt: (bs, TJubjubPoint(), _) => DecompressEdwards(
        TJubjubPoint(),
        bs,
        FrModulus(),
        JubjubEdwardsD(),
        JubjubScalarMod(),
        true,
    );
    cfb_25519_pt: (bs, TCurve25519Point(), _) => DecompressEdwards(
        TCurve25519Point(),
        bs,
        Curve25519BaseMod(),
        Curve25519EdwardsD(),
        Curve25519ScalarMod(),
        false,
    );
    cfb_k256_pt: (bs, TSecp256k1Point(), req32) =>
        FromBytesSec1(TSecp256k1Point(), bs, Secp256k1BaseMod(), 0, 7, req32);
    cfb_p256_pt: (bs, TSecp256r1Point(), req32) =>
        FromBytesSec1(
            TSecp256r1Point(),
            bs,
            Secp256r1BaseMod(),
            Secp256r1BaseMod() - 3,
            Secp256r1B(),
            req32,
        );

    #[k::equation(owise)]
    cfb_other: (_, _, _) => ErrVal("unsupported from_bytes target type");
}

#[k::function(total, internal)]
pub fn FromBytesField(
    bs: Term<IntList>,
    ty: Term<RtType>,
    m: Term<Int>,
    require32: Term<Bool>,
) -> Term<ValOrErr> {
    if require32 && IntListLen(bs) != 32 {
        ValOrErrCtor::ErrVal("from_bytes32 requires Bytes<32>")
    } else {
        ValOrErrCtor::OkVal(ZkirValCtor::VField(ty, LeBytesToIntModP(bs, 1, 0, m)))
    }
}

#[k::function(total, internal)]
pub fn FromBytesSec1(
    ty: Term<RtType>,
    bs: Term<IntList>,
    p: Term<Int>,
    a: Term<Int>,
    b: Term<Int>,
    require32: Term<Bool>,
) -> Term<ValOrErr> {
    if require32 {
        ValOrErrCtor::ErrVal("from_bytes32 cannot decode 33-byte SEC1 point")
    } else {
        DecompressSec1(ty, bs, p, a, b)
    }
}
