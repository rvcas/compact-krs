//! ZKIR v3.0–3.2 hash instruction and FAB `Alignment` concrete JSON syntax (M1.4).
//!
//! Covers `transient_hash` (Poseidon), `hash_to_curve` (Poseidon + SVDW to Jubjub),
//! `persistent_hash` (SHA-256), `keccak256` (Keccak-256), and `sha512` (SHA-512),
//! along with `base_crypto::fab::Alignment` JSON syntax.

use k::KResult;

use crate::lexical::{
    KAlignment, KBytes, KInputs, KLength, KOp, KOutput, KTag, KValue, NatLit, OpHashToCurve,
    OpKeccak256, OpPersistentHash, OpSha512, OpTransientHash, TagAtom, TagCompress, TagField,
    TagOption, VarStr,
};
use crate::syntax::{OperandList, ZkirInstr};

k::sorts! {
    // FAB `Alignment` (`Vec<AlignmentSegment>`).
    AlignmentElems: KResult;
    AlignmentSegment: AlignmentElems;
    // Nested `Vec<Alignment>` for `AlignmentSegment::Option`.
    AlignmentListElems: KResult;
    AlignmentList: AlignmentListElems;
    AlignmentListList: KResult;
    // FAB `AlignmentAtom` (`field`, `bytes`, `compress`).
    AlignmentAtom: KResult;
}

#[k::constructors(sort = AlignmentElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum AlignmentElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: AlignmentSegment, tail: AlignmentElems },
}

#[k::constructors(sort = AlignmentList, result = k::KResult)]
#[rustfmt::skip]
pub enum AlignmentListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: AlignmentElems },
}

#[k::constructors(sort = AlignmentListElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum AlignmentListElemsSeq {
    #[k::syntax("{head} , {tail}")]
    Cons { head: AlignmentList, tail: AlignmentListElems },
}

#[k::constructors(sort = AlignmentListList, result = k::KResult)]
#[rustfmt::skip]
pub enum AlignmentListListSyntax {
    #[k::syntax("[ ]")]
    Empty(),
    #[k::syntax("[ {elems} ]")]
    NonEmpty { elems: AlignmentListElems },
}

#[k::constructors(sort = AlignmentSegment, result = k::KResult)]
#[rustfmt::skip]
pub enum AlignmentSegmentSyntax {
    #[k::syntax("{{ {kt} : {ta} , {kv} : {atom} }}")]
    Atom { kt: KTag, ta: TagAtom, kv: KValue, atom: AlignmentAtom },

    #[k::syntax("{{ {kt} : {to} , {kv} : {opts} }}")]
    Option { kt: KTag, to: TagOption, kv: KValue, opts: AlignmentListList },
}

#[k::constructors(sort = AlignmentAtom, result = k::KResult)]
#[rustfmt::skip]
pub enum AlignmentAtomSyntax {
    #[k::syntax("{{ {kt} : {tf} }}")]
    Field { kt: KTag, tf: TagField },

    #[k::syntax("{{ {kt} : {tc} }}")]
    Compress { kt: KTag, tc: TagCompress },

    #[k::syntax("{{ {kt} : {tb} , {kl} : {len} }}")]
    Bytes { kt: KTag, tb: KBytes, kl: KLength, len: NatLit },

    #[k::syntax("{{ {kl} : {len} , {kt} : {tb} }}")]
    BytesLenFirst { kl: KLength, len: NatLit, kt: KTag, tb: KBytes },
}

#[k::constructors(sort = ZkirInstr, result = k::KResult)]
#[rustfmt::skip]
pub enum HashInstrSyntax {
    #[k::syntax("{{ {kop} : {op} , {ki} : {inputs} , {ko} : {output} }}")]
    TransientHash {
        kop: KOp,
        op: OpTransientHash,
        ki: KInputs,
        inputs: OperandList,
        ko: KOutput,
        output: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {ki} : {inputs} , {ko} : {output} }}")]
    HashToCurve {
        kop: KOp,
        op: OpHashToCurve,
        ki: KInputs,
        inputs: OperandList,
        ko: KOutput,
        output: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {ka} : {alignment} , {ki} : {inputs} , {ko} : {output} }}")]
    PersistentHash {
        kop: KOp,
        op: OpPersistentHash,
        ka: KAlignment,
        alignment: AlignmentList,
        ki: KInputs,
        inputs: OperandList,
        ko: KOutput,
        output: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {ka} : {alignment} , {ki} : {inputs} , {ko} : {output} }}")]
    Keccak256 {
        kop: KOp,
        op: OpKeccak256,
        ka: KAlignment,
        alignment: AlignmentList,
        ki: KInputs,
        inputs: OperandList,
        ko: KOutput,
        output: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {ka} : {alignment} , {ki} : {inputs} , {ko} : {output} }}")]
    Sha512 {
        kop: KOp,
        op: OpSha512,
        ka: KAlignment,
        alignment: AlignmentList,
        ki: KInputs,
        inputs: OperandList,
        ko: KOutput,
        output: VarStr,
    },
}
