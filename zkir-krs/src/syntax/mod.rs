//! Concrete JSON syntax for ZKIR v3.0–3.2 circuits and execution test envelopes.

pub mod byte_ops;
pub mod core_ops;
pub mod curve_ops;
pub mod hash_ops;

use k::KResult;
use k::builtin::Bool;

use crate::lexical::{
    HexImmStr, KBindingInput, KCircuit, KCommComm, KDoComm, KInputs, KInstructions, KMajor, KMinor,
    KName, KOutputs, KPreimage, KPrivTx, KPubTxIn, KPubTxOut, KType, KVersion, NatLit, TyBool,
    TyByte, TyBytes, TyCurve25519Base, TyCurve25519Point, TyCurve25519Scalar, TyJubjubPoint,
    TyJubjubScalar, TyNative, TySecp256k1Base, TySecp256k1Point, TySecp256k1Scalar,
    TySecp256r1Base, TySecp256r1Point, TySecp256r1Scalar, VarStr,
};
use crate::{ZkirDocument, ZkirDocumentSort};

k::sorts! {
    // Standalone ZKIR circuit JSON object (`IrSource`).
    ZkirCircuit: ZkirDocument;
    // Execution test envelope `{ "circuit": ..., "preimage": ... }`.
    ZkirTest: ZkirDocument;

    // Comma-separated top-level circuit fields (order-independent).
    CircuitFields: KResult;
    CircuitField: CircuitFields;

    // Comma-separated `ProofPreimage` fields (order-independent).
    PreimageFields: KResult;
    PreimageField: PreimageFields;
    // `ProofPreimage` JSON object.
    ZkirPreimage: KResult;

    // ZKIR `IrType` string literal (open sort; extended across milestones).
    ZkirTypeElems: KResult;
    ZkirType: ZkirTypeElems;
    ZkirTypeList: KResult;
    impl ZkirType for
        TyNative, TyBool, TyByte, TyBytes,
        TyJubjubPoint, TyJubjubScalar,
        TySecp256k1Point, TySecp256k1Base, TySecp256k1Scalar,
        TySecp256r1Point, TySecp256r1Base, TySecp256r1Scalar,
        TyCurve25519Point, TyCurve25519Base, TyCurve25519Scalar;

    // Typed input declaration `{ "name": "%x", "type": "..." }`.
    TypedInputElems: KResult;
    TypedInput: TypedInputElems;
    TypedInputList: KResult;

    // ZKIR instruction (open sort; instruction families contribute constructors).
    ZkirInstrElems: KResult;
    ZkirInstr: ZkirInstrElems;
    ZkirInstrList: KResult;

    // JSON array of operands (`["%a", "0x01"]`) and optional operand (`null` | `Operand`).
    OperandElems: KResult;
    OptOperand: KResult;
    Operand: OperandElems + OptOperand;
    OperandList: KResult;
    impl Operand for VarStr, HexImmStr;

    // JSON array of variable names (`["%q", "%r"]`).
    VarList: KResult;
    VarElems: KResult;
    impl VarElems for VarStr;

    // JSON array of hex immediates (`["0x01", "0x2a"]`).
    HexImmList: KResult;
    HexImmElems: KResult;
    impl HexImmElems for HexImmStr;
}

// ---------------------------------------------------------------------------
// Top-level circuit & test envelope
// ---------------------------------------------------------------------------

#[k::constructors(sort = ZkirCircuit, result = k::KResult)]
#[rustfmt::skip]
pub enum ZkirCircuitSyntax {
    #[k::syntax("{{ {fields} }}")]
    Circuit { fields: CircuitFields },
}

#[k::constructors(sort = CircuitFields, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum CircuitFieldsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: CircuitField, tail: CircuitFields },
}

#[k::constructors(sort = CircuitField, result = k::KResult)]
#[rustfmt::skip]
pub enum CircuitFieldSyntax {
    #[k::syntax("{kv} : {{ {kmaj} : {major} , {kmin} : {minor} }}")]
    Version { kv: KVersion, kmaj: KMajor, major: NatLit, kmin: KMinor, minor: NatLit },
    #[k::syntax("{ki} : {inputs}")]
    Inputs { ki: KInputs, inputs: TypedInputList },
    #[k::syntax("{ko} : {outputs}")]
    Outputs { ko: KOutputs, outputs: ZkirTypeList },
    #[k::syntax("{kc} : {flag}")]
    DoCommComm { kc: KDoComm, flag: Bool },
    #[k::syntax("{kn} : {instructions}")]
    Instructions { kn: KInstructions, instructions: ZkirInstrList },
}

#[k::constructors(sort = ZkirTest, result = k::KResult)]
#[rustfmt::skip]
pub enum ZkirTestSyntax {
    #[k::syntax("{{ {kc} : {circuit} , {kp} : {preimage} }}")]
    Test {
        kc: KCircuit,
        circuit: ZkirCircuit,
        kp: KPreimage,
        preimage: ZkirPreimage,
    },
}

#[k::constructors(sort = ZkirPreimage, result = k::KResult)]
#[rustfmt::skip]
pub enum ZkirPreimageSyntax {
    #[k::syntax("{{ }}")]
    Empty(),
    #[k::syntax("{{ {fields} }}")]
    Fields { fields: PreimageFields },
}

#[k::constructors(sort = PreimageFields, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum PreimageFieldsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: PreimageField, tail: PreimageFields },
}

#[k::constructors(sort = PreimageField, result = k::KResult)]
#[rustfmt::skip]
pub enum PreimageFieldSyntax {
    #[k::syntax("{kb} : {val}")]
    BindingInput { kb: KBindingInput, val: HexImmStr },
    #[k::syntax("{ki} : {vals}")]
    Inputs { ki: KInputs, vals: HexImmList },
    #[k::syntax("{kp} : {vals}")]
    PrivateTranscript { kp: KPrivTx, vals: HexImmList },
    #[k::syntax("{kpi} : {vals}")]
    PublicTranscriptInputs { kpi: KPubTxIn, vals: HexImmList },
    #[k::syntax("{kpo} : {vals}")]
    PublicTranscriptOutputs { kpo: KPubTxOut, vals: HexImmList },
    #[k::syntax("{kcc} : null")]
    CommunicationsCommitmentNull { kcc: KCommComm },
    #[k::syntax("{kcc} : [ {comm} , {rand} ]")]
    CommunicationsCommitmentPair { kcc: KCommComm, comm: HexImmStr, rand: HexImmStr },
}

// ---------------------------------------------------------------------------
// Types & typed inputs (M1.1: Native & Bool)
// ---------------------------------------------------------------------------

#[k::constructors(sort = ZkirTypeElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum ZkirTypeElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: ZkirType, tail: ZkirTypeElems },
}

#[k::constructors(sort = ZkirTypeList, result = k::KResult)]
#[rustfmt::skip]
pub enum ZkirTypeListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: ZkirTypeElems },
}

#[k::constructors(sort = TypedInput, result = k::KResult)]
#[rustfmt::skip]
pub enum TypedInputSyntax {
    #[k::syntax("{{ {kn} : {name} , {kt} : {ty} }}")]
    Input { kn: KName, name: VarStr, kt: KType, ty: ZkirType },
}

#[k::constructors(sort = TypedInputElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum TypedInputElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: TypedInput, tail: TypedInputElems },
}

#[k::constructors(sort = TypedInputList, result = k::KResult)]
#[rustfmt::skip]
pub enum TypedInputListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: TypedInputElems },
}

// ---------------------------------------------------------------------------
// Instruction, operand, variable, and hex-immediate lists
// ---------------------------------------------------------------------------

#[k::constructors(sort = ZkirInstrElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum ZkirInstrElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: ZkirInstr, tail: ZkirInstrElems },
}

#[k::constructors(sort = ZkirInstrList, result = k::KResult)]
#[rustfmt::skip]
pub enum ZkirInstrListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: ZkirInstrElems },
}

#[k::constructors(sort = OperandElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum OperandElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: Operand, tail: OperandElems },
}

#[k::constructors(sort = OperandList, result = k::KResult)]
#[rustfmt::skip]
pub enum OperandListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: OperandElems },
}

#[k::constructors(sort = OptOperand, result = k::KResult)]
#[rustfmt::skip]
pub enum OptOperandSyntax {
    #[k::syntax("null")]
    Null(),
}

#[k::constructors(sort = VarElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum VarElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: VarStr, tail: VarElems },
}

#[k::constructors(sort = VarList, result = k::KResult)]
#[rustfmt::skip]
pub enum VarListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: VarElems },
}

#[k::constructors(sort = HexImmElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum HexImmElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: HexImmStr, tail: HexImmElems },
}

#[k::constructors(sort = HexImmList, result = k::KResult)]
#[rustfmt::skip]
pub enum HexImmListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: HexImmElems },
}
