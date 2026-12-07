//! Execution test envelope syntax (`.compact-test`, M2.2).
//!
//! Supports primitive values, `@bytes[...]`, tuples/vectors `[...]`,
//! enum variants `Enum.Variant`, and struct values `Struct { field: val, ... }`.

use k::KResult;
use k::builtin::Bool;

use crate::lexical::{AtBytes, AtContract, AtRun, AtWitnesses, CompactId, CompactNat, CompactStr};
use crate::syntax::decls::CompactProgram;

k::sorts! {
    CompactTest: KResult;

    TestValElems: KResult;
    TestVal: TestValElems;
    impl TestVal for Bool;
    TestArgGroup: KResult;

    TestFieldElems: KResult;
    TestField: TestFieldElems;

    TestByteElems: KResult;
    impl TestByteElems for CompactNat;

    WitnessEventElems: KResult;
    WitnessEventSyntaxSort: WitnessEventElems;
    WitnessGroup: KResult;
}

#[k::constructors(sort = CompactTest, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactTestSyntax {
    #[k::syntax("{kw_run} {entry} {args} {kw_contract} {contract}")]
    RunNoWitness {
        kw_run: AtRun,
        entry: CompactId,
        args: TestArgGroup,
        kw_contract: AtContract,
        contract: CompactProgram,
    },
    #[k::syntax("{kw_run} {entry} {args} {witnesses} {kw_contract} {contract}")]
    RunWithWitness {
        kw_run: AtRun,
        entry: CompactId,
        args: TestArgGroup,
        witnesses: WitnessGroup,
        kw_contract: AtContract,
        contract: CompactProgram,
    },
}

#[k::constructors(sort = TestArgGroup, result = k::KResult)]
#[rustfmt::skip]
pub enum TestArgGroupSyntax {
    #[k::syntax("( )")]
    EmptyTestArgs(),
    #[k::syntax("( {elems} )")]
    TestArgs { elems: TestValElems },
}

#[k::constructors(sort = WitnessGroup, result = k::KResult)]
#[rustfmt::skip]
pub enum WitnessGroupSyntax {
    #[k::syntax("{kw} [ ]")]
    EmptyWits { kw: AtWitnesses },
    #[k::syntax("{kw} [ {elems} ]")]
    Wits { kw: AtWitnesses, elems: WitnessEventElems },
}

#[k::constructors(sort = TestField, result = k::KResult)]
#[rustfmt::skip]
pub enum TestFieldSyntax {
    #[k::syntax("{name} : {val}")]
    TfBind { name: CompactId, val: TestVal },
}

#[k::constructors(sort = TestFieldElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum TestFieldElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: TestField, tail: TestFieldElems },
}

#[k::constructors(sort = TestVal, result = k::KResult)]
#[rustfmt::skip]
pub enum TestValSyntax {
    #[k::syntax("{n}")]
    TvNat { n: CompactNat },
    #[k::syntax("- {n}")]
    TvNegNat { n: CompactNat },
    #[k::syntax("{kw} [ ]")]
    TvEmptyBytes { kw: AtBytes },
    #[k::syntax("{kw} [ {bytes} ]")]
    TvBytes { kw: AtBytes, bytes: TestByteElems },
    #[k::syntax("{s}")]
    TvStr { s: CompactStr },
    #[k::syntax("[ ]")]
    TvEmptyTuple(),
    #[k::syntax("[ {elems} ]")]
    TvTuple { elems: TestValElems },
    #[k::syntax("{enum_name} . {variant}")]
    TvEnum { enum_name: CompactId, variant: CompactId },
    #[k::syntax("{name} {{ }}")]
    TvStructEmpty { name: CompactId },
    #[k::syntax("{name} {{ {fields} }}")]
    TvStruct { name: CompactId, fields: TestFieldElems },
}

#[k::constructors(sort = TestValElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum TestValElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: TestVal, tail: TestValElems },
}

#[k::constructors(sort = TestByteElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum TestByteElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: CompactNat, tail: TestByteElems },
}

#[k::constructors(sort = WitnessEventSyntaxSort, result = k::KResult)]
#[rustfmt::skip]
pub enum WitnessEventSyntax {
    #[k::syntax("{name} = {val}")]
    WitnessBind { name: CompactId, val: TestVal },
}

#[k::constructors(sort = WitnessEventElems, result = k::KResult)]
#[k::precedence(right (Cons))]
#[rustfmt::skip]
pub enum WitnessEventElemsSyntax {
    #[k::syntax("{head} , {tail}")]
    Cons { head: WitnessEventSyntaxSort, tail: WitnessEventElems },
}
