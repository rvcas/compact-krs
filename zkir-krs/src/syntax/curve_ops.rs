//! ZKIR v3.0–3.2 elliptic-curve instruction concrete JSON syntax (M1.3).
//!
//! Covers scalar multiplication (`ec_mul`, `ec_mul_generator`), affine
//! coordinate extraction/construction (`into_coordinates`, `from_coordinates`),
//! and native-to-Jubjub-scalar reduction (`jubjub_scalar_from_native`) across
//! Jubjub, Secp256k1, Secp256r1, and Curve25519.

use crate::lexical::{
    KA, KInputs, KNative, KOp, KOutput, KOutputs, KPoint, KScalar, OpEcMul, OpEcMulGenerator,
    OpFromCoordinates, OpIntoCoordinates, OpJubjubScalarFromNative, VarStr,
};
use crate::syntax::{Operand, ZkirInstr};

#[k::constructors(sort = ZkirInstr, result = k::KResult)]
#[rustfmt::skip]
pub enum CurveInstrSyntax {
    #[k::syntax("{{ {kop} : {op} , {ka} : {a} , {ks} : {scalar} , {ko} : {output} }}")]
    EcMul {
        kop: KOp,
        op: OpEcMul,
        ka: KA,
        a: Operand,
        ks: KScalar,
        scalar: Operand,
        ko: KOutput,
        output: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {ks} : {scalar} , {ko} : {output} }}")]
    EcMulGenerator {
        kop: KOp,
        op: OpEcMulGenerator,
        ks: KScalar,
        scalar: Operand,
        ko: KOutput,
        output: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {kp} : {point} , {kos} : [ {x} , {y} ] }}")]
    IntoCoordinates {
        kop: KOp,
        op: OpIntoCoordinates,
        kp: KPoint,
        point: Operand,
        kos: KOutputs,
        x: VarStr,
        y: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {ki} : [ {x} , {y} ] , {ko} : {output} }}")]
    FromCoordinates {
        kop: KOp,
        op: OpFromCoordinates,
        ki: KInputs,
        x: Operand,
        y: Operand,
        ko: KOutput,
        output: VarStr,
    },

    #[k::syntax("{{ {kop} : {op} , {kn} : {native} , {ko} : {output} }}")]
    JubjubScalarFromNative {
        kop: KOp,
        op: OpJubjubScalarFromNative,
        kn: KNative,
        native: Operand,
        ko: KOutput,
        output: VarStr,
    },
}
