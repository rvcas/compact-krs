//! Core ZKIR v3.0–3.2 instruction concrete JSON syntax (Native `Fr`, `Bool`,
//! constraints, transcript I/O, constants, encoding, and `Output` terminator).
//!
//! Each instruction's JSON field order matches `midnight_zkir::Instruction`'s
//! `serde` representation (`#[serde(rename_all = "snake_case", tag = "op")]`).

use crate::lexical::{
    KA, KB, KBit, KBits, KCond, KDivisor, KEncoding, KGuard, KInput, KInputs, KModulus, KOp,
    KOutput, KOutputs, KType, KVal, KVals, NatLit, OpAdd, OpAnd, OpAssert, OpCondSelect,
    OpConstrainBits, OpConstrainBool, OpConstrainEq, OpCopy, OpDivModPow2, OpEncode, OpImpact,
    OpInv, OpLessThan, OpLoadConstant, OpMul, OpNeg, OpNot, OpOr, OpOutput, OpPrivateInput,
    OpPublicInput, OpReconstitute, OpTestEq, OpXor, VarStr,
};
use crate::syntax::{HexImmList, Operand, OperandList, OptOperand, VarList, ZkirInstr, ZkirType};

#[k::constructors(sort = ZkirInstr, result = k::KResult)]
#[rustfmt::skip]
pub enum CoreInstrSyntax {
    // -- Arithmetic & field ops --
    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {kb} : {b} , {ko} : {output} }}")]
    Add { kop: KOp, op: OpAdd, ka: KA, a: Operand, kb: KB, b: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {kb} : {b} , {ko} : {output} }}")]
    Mul { kop: KOp, op: OpMul, ka: KA, a: Operand, kb: KB, b: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {ko} : {output} }}")]
    Neg { kop: KOp, op: OpNeg, ka: KA, a: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {ko} : {output} }}")]
    Inv { kop: KOp, op: OpInv, ka: KA, a: Operand, ko: KOutput, output: VarStr },

    // -- Boolean & logic ops --
    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {ko} : {output} }}")]
    Not { kop: KOp, op: OpNot, ka: KA, a: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ki} : {inputs} , {ko} : {output} }}")]
    And { kop: KOp, op: OpAnd, ki: KInputs, inputs: OperandList, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ki} : {inputs} , {ko} : {output} }}")]
    Or { kop: KOp, op: OpOr, ki: KInputs, inputs: OperandList, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ki} : {inputs} , {ko} : {output} }}")]
    Xor { kop: KOp, op: OpXor, ki: KInputs, inputs: OperandList, ko: KOutput, output: VarStr },

    // -- Comparison, selection, copy --
    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {kb} : {b} , {ko} : {output} }}")]
    TestEq { kop: KOp, op: OpTestEq, ka: KA, a: Operand, kb: KB, b: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kbit} : {bit} , {ka} : {a} , {kb} : {b} , {ko} : {output} }}")]
    CondSelect { kop: KOp, op: OpCondSelect, kbit: KBit, bit: Operand, ka: KA, a: Operand, kb: KB, b: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kv} : {val} , {ko} : {output} }}")]
    Copy { kop: KOp, op: OpCopy, kv: KVal, val: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {kb} : {b} , {kbits} : {bits} , {ko} : {output} }}")]
    LessThan { kop: KOp, op: OpLessThan, ka: KA, a: Operand, kb: KB, b: Operand, kbits: KBits, bits: NatLit, ko: KOutput, output: VarStr },

    // -- Constraints & assertions --
    #[k::syntax("{{ {kop} : {op} , {kc} : {cond} }}")]
    Assert { kop: KOp, op: OpAssert, kc: KCond, cond: Operand },

    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {kb} : {b} }}")]
    ConstrainEq { kop: KOp, op: OpConstrainEq, ka: KA, a: Operand, kb: KB, b: Operand },

    #[k::syntax("{{ {kop} : {op} , {kv} : {val} }}")]
    ConstrainToBoolean { kop: KOp, op: OpConstrainBool, kv: KVal, val: Operand },

    #[k::syntax("{{ {kop} : {op} , {kv} : {val} , {kbits} : {bits} }}")]
    ConstrainBits { kop: KOp, op: OpConstrainBits, kv: KVal, val: Operand, kbits: KBits, bits: NatLit },

    // -- Power-of-two decomposition & field reconstitution --
    #[k::syntax("{{ {kop} : {op} , {kv} : {val} , {kbits} : {bits} , {kos} : {outputs} }}")]
    DivModPowerOfTwo { kop: KOp, op: OpDivModPow2, kv: KVal, val: Operand, kbits: KBits, bits: NatLit, kos: KOutputs, outputs: VarList },

    #[k::syntax("{{ {kop} : {op} , {kd} : {divisor} , {km} : {modulus} , {kbits} : {bits} , {ko} : {output} }}")]
    ReconstituteField { kop: KOp, op: OpReconstitute, kd: KDivisor, divisor: Operand, km: KModulus, modulus: Operand, kbits: KBits, bits: NatLit, ko: KOutput, output: VarStr },

    // -- Constants & encoding --
    #[k::syntax("{{ {kop} : {op} , {kt} : {ty} , {ke} : {encoding} , {ko} : {output} }}")]
    LoadConstant { kop: KOp, op: OpLoadConstant, kt: KType, ty: ZkirType, ke: KEncoding, encoding: HexImmList, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ki} : {input} , {kos} : {outputs} }}")]
    Encode { kop: KOp, op: OpEncode, ki: KInput, input: Operand, kos: KOutputs, outputs: VarList },

    // -- Transcript I/O, Impact & Output terminator --
    #[k::syntax("{{ {kop} : {op} , {kg} : {guard} , {kt} : {ty} , {ko} : {output} }}")]
    PublicInputGuarded { kop: KOp, op: OpPublicInput, kg: KGuard, guard: OptOperand, kt: KType, ty: ZkirType, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kt} : {ty} , {ko} : {output} }}")]
    PublicInput { kop: KOp, op: OpPublicInput, kt: KType, ty: ZkirType, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kg} : {guard} , {kt} : {ty} , {ko} : {output} }}")]
    PrivateInputGuarded { kop: KOp, op: OpPrivateInput, kg: KGuard, guard: OptOperand, kt: KType, ty: ZkirType, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kt} : {ty} , {ko} : {output} }}")]
    PrivateInput { kop: KOp, op: OpPrivateInput, kt: KType, ty: ZkirType, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kg} : {guard} , {ki} : {inputs} }}")]
    Impact { kop: KOp, op: OpImpact, kg: KGuard, guard: Operand, ki: KInputs, inputs: OperandList },

    #[k::syntax("{{ {kop} : {op} , {kvs} : {vals} }}")]
    Output { kop: KOp, op: OpOutput, kvs: KVals, vals: OperandList },
}
