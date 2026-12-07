//! ZKIR JSON lexical grammar: JSON whitespace layout, atomic JSON keyword tokens,
//! and value token sorts (`VarStr`, `HexImmStr`, `NatLit`).
//!
//! All quoted JSON keyword tokens are declared as atomic `#[k::token]` sorts so:
//! 1. Whitespace inside JSON string literals is strictly rejected.
//! 2. Quoted JSON strings never collide with K's builtin `STRING` sort in `ZKIR` rules.
//! 3. Keywords are completely disjoint from `VarStr` (`"%..."`) and `HexImmStr` (`"-?0[xX]..."`).

use k::{KItem, KResult};

k::lexical! {
    /// Hexadecimal byte pair (2 hex digits = 1 byte, matching `const_hex::decode`).
    HexByte = r"[0-9a-fA-F][0-9a-fA-F]";
    /// Characters allowed inside a ZKIR variable name after `%`.
    VarBodyChar = r#"[^\"\\\r\n]"#;
}

k::layout! {
    r"([\ \t\r\n])",
}

k::sorts! {
    impl KItem for
        VarStr, HexImmStr, NatLit,
        KCircuit, KPreimage, KVersion, KMajor, KMinor, KInputs, KOutputs, KDoComm, KInstructions,
        KName, KType, KBindingInput, KPrivTx, KPubTxIn, KPubTxOut, KCommComm,
        TyNative, TyBool, TyByte, TyBytes,
        TyJubjubPoint, TyJubjubScalar,
        TySecp256k1Point, TySecp256k1Base, TySecp256k1Scalar,
        TySecp256r1Point, TySecp256r1Base, TySecp256r1Scalar,
        TyCurve25519Point, TyCurve25519Base, TyCurve25519Scalar,
        KOp, KA, KB, KOutput, KBit, KVal, KVals, KCond, KBits, KDivisor, KModulus, KEncoding,
        KInput, KGuard, KBytes, KStart, KLen, KIndex, KScalar, KPoint, KNative,
        KAlignment, KTag, KValue, KLength, TagAtom, TagOption, TagField, TagCompress,
        OpAdd, OpMul, OpNeg, OpInv, OpNot, OpAnd, OpOr, OpXor, OpTestEq, OpCondSelect, OpCopy,
        OpLessThan, OpAssert, OpConstrainEq, OpConstrainBool, OpConstrainBits, OpDivModPow2,
        OpReconstitute, OpLoadConstant, OpEncode, OpPublicInput, OpPrivateInput, OpImpact,
        OpOutput,
        OpToBytes, OpFromBytes, OpReverse, OpSlice, OpNth, OpConcat,
        OpBytesIntoNatives, OpBytesFromNatives,
        OpIntoBytes32, OpFromBytes32, OpReverseBytes, OpBytes32IntoLowHigh, OpBytes32FromLowHigh,
        OpEcMul, OpEcMulGenerator, OpIntoCoordinates, OpFromCoordinates, OpJubjubScalarFromNative,
        OpTransientHash, OpPersistentHash, OpKeccak256, OpSha512, OpHashToCurve;
    impl KResult for
        VarStr, HexImmStr, NatLit,
        KCircuit, KPreimage, KVersion, KMajor, KMinor, KInputs, KOutputs, KDoComm, KInstructions,
        KName, KType, KBindingInput, KPrivTx, KPubTxIn, KPubTxOut, KCommComm,
        TyNative, TyBool, TyByte, TyBytes,
        TyJubjubPoint, TyJubjubScalar,
        TySecp256k1Point, TySecp256k1Base, TySecp256k1Scalar,
        TySecp256r1Point, TySecp256r1Base, TySecp256r1Scalar,
        TyCurve25519Point, TyCurve25519Base, TyCurve25519Scalar,
        KOp, KA, KB, KOutput, KBit, KVal, KVals, KCond, KBits, KDivisor, KModulus, KEncoding,
        KInput, KGuard, KBytes, KStart, KLen, KIndex, KScalar, KPoint, KNative,
        KAlignment, KTag, KValue, KLength, TagAtom, TagOption, TagField, TagCompress,
        OpAdd, OpMul, OpNeg, OpInv, OpNot, OpAnd, OpOr, OpXor, OpTestEq, OpCondSelect, OpCopy,
        OpLessThan, OpAssert, OpConstrainEq, OpConstrainBool, OpConstrainBits, OpDivModPow2,
        OpReconstitute, OpLoadConstant, OpEncode, OpPublicInput, OpPrivateInput, OpImpact,
        OpOutput,
        OpToBytes, OpFromBytes, OpReverse, OpSlice, OpNth, OpConcat,
        OpBytesIntoNatives, OpBytesFromNatives,
        OpIntoBytes32, OpFromBytes32, OpReverseBytes, OpBytes32IntoLowHigh, OpBytes32FromLowHigh,
        OpEcMul, OpEcMulGenerator, OpIntoCoordinates, OpFromCoordinates, OpJubjubScalarFromNative,
        OpTransientHash, OpPersistentHash, OpKeccak256, OpSha512, OpHashToCurve;
}

// ---------------------------------------------------------------------------
// Value tokens
// ---------------------------------------------------------------------------

/// Quoted ZKIR variable identifier starting with `%` (e.g. `"%v_0"`, `"%x.1"`).
#[k::token(regex = r#"\"%{VarBodyChar}+\""#)]
pub struct VarStr(pub String);

/// Quoted ZKIR little-endian hex field immediate (`"0x00"`, `"-0x01"`, `"0X0a1b"`).
#[k::token(regex = r#"\"-?0[xX]{HexByte}+\""#)]
pub struct HexImmStr(pub String);

/// Canonical unsigned JSON integer (`0` or `[1-9][0-9]*`).
#[k::token(regex = r"0|[1-9][0-9]*")]
pub struct NatLit(pub String);

// ---------------------------------------------------------------------------
// Atomic JSON key, type, and opcode string tokens
// ---------------------------------------------------------------------------

#[k::token(regex = r#"\"circuit\""#)] pub struct KCircuit(pub String);
#[k::token(regex = r#"\"preimage\""#)] pub struct KPreimage(pub String);
#[k::token(regex = r#"\"version\""#)] pub struct KVersion(pub String);
#[k::token(regex = r#"\"major\""#)] pub struct KMajor(pub String);
#[k::token(regex = r#"\"minor\""#)] pub struct KMinor(pub String);
#[k::token(regex = r#"\"inputs\""#)] pub struct KInputs(pub String);
#[k::token(regex = r#"\"outputs\""#)] pub struct KOutputs(pub String);
#[k::token(regex = r#"\"do_communications_commitment\""#)] pub struct KDoComm(pub String);
#[k::token(regex = r#"\"instructions\""#)] pub struct KInstructions(pub String);
#[k::token(regex = r#"\"name\""#)] pub struct KName(pub String);
#[k::token(regex = r#"\"type\""#)] pub struct KType(pub String);
#[k::token(regex = r#"\"binding_input\""#)] pub struct KBindingInput(pub String);
#[k::token(regex = r#"\"private_transcript\""#)] pub struct KPrivTx(pub String);
#[k::token(regex = r#"\"public_transcript_inputs\""#)] pub struct KPubTxIn(pub String);
#[k::token(regex = r#"\"public_transcript_outputs\""#)] pub struct KPubTxOut(pub String);
#[k::token(regex = r#"\"communications_commitment\""#)] pub struct KCommComm(pub String);

#[k::token(regex = r#"\"Scalar<BLS12-381>\""#)] pub struct TyNative(pub String);
#[k::token(regex = r#"\"Bool\""#)] pub struct TyBool(pub String);
#[k::token(regex = r#"\"Byte\""#)] pub struct TyByte(pub String);
/// Canonical `Bytes<n>` type token (`n >= 1`, no leading zeros; upper bound `<= 2^24` checked semantically).
#[k::token(regex = r#"\"Bytes<[1-9][0-9]*>\""#)] pub struct TyBytes(pub String);
#[k::token(regex = r#"\"Point<Jubjub>\""#)] pub struct TyJubjubPoint(pub String);
#[k::token(regex = r#"\"Scalar<Jubjub>\""#)] pub struct TyJubjubScalar(pub String);
#[k::token(regex = r#"\"Point<Secp256k1>\""#)] pub struct TySecp256k1Point(pub String);
#[k::token(regex = r#"\"Base<Secp256k1>\""#)] pub struct TySecp256k1Base(pub String);
#[k::token(regex = r#"\"Scalar<Secp256k1>\""#)] pub struct TySecp256k1Scalar(pub String);
#[k::token(regex = r#"\"Point<Secp256r1>\""#)] pub struct TySecp256r1Point(pub String);
#[k::token(regex = r#"\"Base<Secp256r1>\""#)] pub struct TySecp256r1Base(pub String);
#[k::token(regex = r#"\"Scalar<Secp256r1>\""#)] pub struct TySecp256r1Scalar(pub String);
#[k::token(regex = r#"\"Point<Curve25519>\""#)] pub struct TyCurve25519Point(pub String);
#[k::token(regex = r#"\"Base<Curve25519>\""#)] pub struct TyCurve25519Base(pub String);
#[k::token(regex = r#"\"Scalar<Curve25519>\""#)] pub struct TyCurve25519Scalar(pub String);

#[k::token(regex = r#"\"op\""#)] pub struct KOp(pub String);
#[k::token(regex = r#"\"a\""#)] pub struct KA(pub String);
#[k::token(regex = r#"\"b\""#)] pub struct KB(pub String);
#[k::token(regex = r#"\"output\""#)] pub struct KOutput(pub String);
#[k::token(regex = r#"\"bit\""#)] pub struct KBit(pub String);
#[k::token(regex = r#"\"val\""#)] pub struct KVal(pub String);
#[k::token(regex = r#"\"vals\""#)] pub struct KVals(pub String);
#[k::token(regex = r#"\"cond\""#)] pub struct KCond(pub String);
#[k::token(regex = r#"\"bits\""#)] pub struct KBits(pub String);
#[k::token(regex = r#"\"divisor\""#)] pub struct KDivisor(pub String);
#[k::token(regex = r#"\"modulus\""#)] pub struct KModulus(pub String);
#[k::token(regex = r#"\"encoding\""#)] pub struct KEncoding(pub String);
#[k::token(regex = r#"\"input\""#)] pub struct KInput(pub String);
#[k::token(regex = r#"\"guard\""#)] pub struct KGuard(pub String);
#[k::token(regex = r#"\"bytes\""#)] pub struct KBytes(pub String);
#[k::token(regex = r#"\"start\""#)] pub struct KStart(pub String);
#[k::token(regex = r#"\"len\""#)] pub struct KLen(pub String);
#[k::token(regex = r#"\"index\""#)] pub struct KIndex(pub String);
#[k::token(regex = r#"\"scalar\""#)] pub struct KScalar(pub String);
#[k::token(regex = r#"\"point\""#)] pub struct KPoint(pub String);
#[k::token(regex = r#"\"native\""#)] pub struct KNative(pub String);
#[k::token(regex = r#"\"alignment\""#)] pub struct KAlignment(pub String);
#[k::token(regex = r#"\"tag\""#)] pub struct KTag(pub String);
#[k::token(regex = r#"\"value\""#)] pub struct KValue(pub String);
#[k::token(regex = r#"\"length\""#)] pub struct KLength(pub String);
#[k::token(regex = r#"\"atom\""#)] pub struct TagAtom(pub String);
#[k::token(regex = r#"\"option\""#)] pub struct TagOption(pub String);
#[k::token(regex = r#"\"field\""#)] pub struct TagField(pub String);
#[k::token(regex = r#"\"compress\""#)] pub struct TagCompress(pub String);

#[k::token(regex = r#"\"add\""#)] pub struct OpAdd(pub String);
#[k::token(regex = r#"\"mul\""#)] pub struct OpMul(pub String);
#[k::token(regex = r#"\"neg\""#)] pub struct OpNeg(pub String);
#[k::token(regex = r#"\"inv\""#)] pub struct OpInv(pub String);
#[k::token(regex = r#"\"not\""#)] pub struct OpNot(pub String);
#[k::token(regex = r#"\"and\""#)] pub struct OpAnd(pub String);
#[k::token(regex = r#"\"or\""#)] pub struct OpOr(pub String);
#[k::token(regex = r#"\"xor\""#)] pub struct OpXor(pub String);
#[k::token(regex = r#"\"test_eq\""#)] pub struct OpTestEq(pub String);
#[k::token(regex = r#"\"cond_select\""#)] pub struct OpCondSelect(pub String);
#[k::token(regex = r#"\"copy\""#)] pub struct OpCopy(pub String);
#[k::token(regex = r#"\"less_than\""#)] pub struct OpLessThan(pub String);
#[k::token(regex = r#"\"assert\""#)] pub struct OpAssert(pub String);
#[k::token(regex = r#"\"constrain_eq\""#)] pub struct OpConstrainEq(pub String);
#[k::token(regex = r#"\"constrain_to_boolean\""#)] pub struct OpConstrainBool(pub String);
#[k::token(regex = r#"\"constrain_bits\""#)] pub struct OpConstrainBits(pub String);
#[k::token(regex = r#"\"div_mod_power_of_two\""#)] pub struct OpDivModPow2(pub String);
#[k::token(regex = r#"\"reconstitute_field\""#)] pub struct OpReconstitute(pub String);
#[k::token(regex = r#"\"load_constant\""#)] pub struct OpLoadConstant(pub String);
#[k::token(regex = r#"\"encode\""#)] pub struct OpEncode(pub String);
#[k::token(regex = r#"\"public_input\""#)] pub struct OpPublicInput(pub String);
#[k::token(regex = r#"\"private_input\""#)] pub struct OpPrivateInput(pub String);
#[k::token(regex = r#"\"impact\""#)] pub struct OpImpact(pub String);
#[k::token(regex = r#"\"output\""#)] pub struct OpOutput(pub String);

// Byte & Bytes<n> opcodes (M1.2)
#[k::token(regex = r#"\"to_bytes\""#)] pub struct OpToBytes(pub String);
#[k::token(regex = r#"\"from_bytes\""#)] pub struct OpFromBytes(pub String);
#[k::token(regex = r#"\"reverse\""#)] pub struct OpReverse(pub String);
#[k::token(regex = r#"\"slice\""#)] pub struct OpSlice(pub String);
#[k::token(regex = r#"\"nth\""#)] pub struct OpNth(pub String);
#[k::token(regex = r#"\"concat\""#)] pub struct OpConcat(pub String);
#[k::token(regex = r#"\"bytes_into_natives\""#)] pub struct OpBytesIntoNatives(pub String);
#[k::token(regex = r#"\"bytes_from_natives\""#)] pub struct OpBytesFromNatives(pub String);
#[k::token(regex = r#"\"into_bytes32\""#)] pub struct OpIntoBytes32(pub String);
#[k::token(regex = r#"\"from_bytes32\""#)] pub struct OpFromBytes32(pub String);
#[k::token(regex = r#"\"reverse_bytes\""#)] pub struct OpReverseBytes(pub String);
#[k::token(regex = r#"\"bytes32_into_low_high\""#)] pub struct OpBytes32IntoLowHigh(pub String);
#[k::token(regex = r#"\"bytes32_from_low_high\""#)] pub struct OpBytes32FromLowHigh(pub String);

// Elliptic-curve opcodes (M1.3)
#[k::token(regex = r#"\"ec_mul\""#)] pub struct OpEcMul(pub String);
#[k::token(regex = r#"\"ec_mul_generator\""#)] pub struct OpEcMulGenerator(pub String);
#[k::token(regex = r#"\"into_coordinates\""#)] pub struct OpIntoCoordinates(pub String);
#[k::token(regex = r#"\"from_coordinates\""#)] pub struct OpFromCoordinates(pub String);
#[k::token(regex = r#"\"jubjub_scalar_from_native\""#)] pub struct OpJubjubScalarFromNative(pub String);

// Hash opcodes (M1.4)
#[k::token(regex = r#"\"transient_hash\""#)] pub struct OpTransientHash(pub String);
#[k::token(regex = r#"\"persistent_hash\""#)] pub struct OpPersistentHash(pub String);
#[k::token(regex = r#"\"keccak256\""#)] pub struct OpKeccak256(pub String);
#[k::token(regex = r#"\"sha512\""#)] pub struct OpSha512(pub String);
#[k::token(regex = r#"\"hash_to_curve\""#)] pub struct OpHashToCurve(pub String);
