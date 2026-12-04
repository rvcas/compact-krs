//! ZKIR v3.0–3.2 `Byte` & `Bytes<n>` instruction concrete JSON syntax (M1.2).
//!
//! Covers ZKIR 3.1/3.2 variable-length byte operations (`to_bytes`, `from_bytes`,
//! `reverse`, `slice`, `nth`, `concat`, `bytes_into_natives`, `bytes_from_natives`)
//! as well as the deprecated ZKIR 3.0 `Bytes<32>` bridges (`into_bytes32`,
//! `from_bytes32`, `reverse_bytes`, `bytes32_into_low_high`, `bytes32_from_low_high`).

use crate::lexical::{
    KBytes, KIndex, KInput, KInputs, KLen, KOp, KOutput, KOutputs, KStart, KType, NatLit,
    OpBytes32FromLowHigh, OpBytes32IntoLowHigh, OpBytesFromNatives, OpBytesIntoNatives, OpConcat,
    OpFromBytes, OpFromBytes32, OpIntoBytes32, OpNth, OpReverse, OpReverseBytes, OpSlice,
    OpToBytes, VarStr,
};
use crate::syntax::{Operand, OperandList, VarList, ZkirInstr, ZkirType};

#[k::constructors(sort = ZkirInstr, result = k::KResult)]
#[rustfmt::skip]
pub enum ByteInstrSyntax {
    // -- Variable-length Bytes<n> & Byte ops --
    #[k::syntax("{{ {kop} : {op} , {ki} : {input} , {ko} : {output} }}")]
    ToBytes { kop: KOp, op: OpToBytes, ki: KInput, input: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {kt} : {ty} , {ko} : {output} }}")]
    FromBytes { kop: KOp, op: OpFromBytes, kb: KBytes, bytes: Operand, kt: KType, ty: ZkirType, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {ko} : {output} }}")]
    Reverse { kop: KOp, op: OpReverse, kb: KBytes, bytes: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {ks} : {start} , {kl} : {len} , {ko} : {output} }}")]
    Slice { kop: KOp, op: OpSlice, kb: KBytes, bytes: Operand, ks: KStart, start: NatLit, kl: KLen, len: NatLit, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {kx} : {index} , {ko} : {output} }}")]
    Nth { kop: KOp, op: OpNth, kb: KBytes, bytes: Operand, kx: KIndex, index: NatLit, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ki} : {inputs} , {ko} : {output} }}")]
    Concat { kop: KOp, op: OpConcat, ki: KInputs, inputs: OperandList, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {kos} : {outputs} }}")]
    BytesIntoNatives { kop: KOp, op: OpBytesIntoNatives, kb: KBytes, bytes: Operand, kos: KOutputs, outputs: VarList },

    #[k::syntax("{{ {kop} : {op} , {ki} : {inputs} , {kl} : {len} , {ko} : {output} }}")]
    BytesFromNatives { kop: KOp, op: OpBytesFromNatives, ki: KInputs, inputs: OperandList, kl: KLen, len: NatLit, ko: KOutput, output: VarStr },

    // -- Deprecated ZKIR 3.0 Bytes<32> bridges --
    #[k::syntax("{{ {kop} : {op} , {ki} : {input} , {ko} : {output} }}")]
    IntoBytes32 { kop: KOp, op: OpIntoBytes32, ki: KInput, input: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {kt} : {ty} , {ko} : {output} }}")]
    FromBytes32 { kop: KOp, op: OpFromBytes32, kb: KBytes, bytes: Operand, kt: KType, ty: ZkirType, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {ko} : {output} }}")]
    ReverseBytes { kop: KOp, op: OpReverseBytes, kb: KBytes, bytes: Operand, ko: KOutput, output: VarStr },

    #[k::syntax("{{ {kop} : {op} , {kb} : {bytes} , {kos} : [ {lo} , {hi} ] }}")]
    Bytes32IntoLowHigh { kop: KOp, op: OpBytes32IntoLowHigh, kb: KBytes, bytes: Operand, kos: KOutputs, lo: VarStr, hi: VarStr },

    #[k::syntax("{{ {kop} : {op} , {ki} : [ {lo} , {hi} ] , {ko} : {output} }}")]
    Bytes32FromLowHigh { kop: KOp, op: OpBytes32FromLowHigh, ki: KInputs, lo: Operand, hi: Operand, ko: KOutput, output: VarStr },
}
