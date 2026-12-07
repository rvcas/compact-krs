//! Execution test envelope syntax (`.compact-test`).

use k::KResult;
use k::builtin::Bool;

use crate::lexical::{CompactId, CompactNat, CompactStr};
use crate::syntax::decls::CompactProgram;

k::sorts! {
    CompactTest: KResult;

    TestValElems: KResult;
    TestVal: TestValElems;
    impl TestVal for Bool;
    TestArgGroup: KResult;

    TestByteElems: KResult;
    impl TestByteElems for CompactNat;

    WitnessEventElems: KResult;
    WitnessEventSyntaxSort: WitnessEventElems;
    WitnessGroup: KResult;
}

#[k::constructors(sort = CompactTest, result = k::KResult)]
#[rustfmt::skip]
pub enum CompactTestSyntax {
    #[k::syntax("@run {entry} {args} @contract {contract}")]
    RunNoWitness { entry: CompactId, args: TestArgGroup, contract: CompactProgram },
    #[k::syntax("@run {entry} {args} {witnesses} @contract {contract}")]
    RunWithWitness {
        entry: CompactId,
        args: TestArgGroup,
        witnesses: WitnessGroup,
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
    #[k::syntax("@witnesses [ ]")]
    EmptyWits(),
    #[k::syntax("@witnesses [ {elems} ]")]
    Wits { elems: WitnessEventElems },
}

#[k::constructors(sort = TestVal, result = k::KResult)]
#[rustfmt::skip]
pub enum TestValSyntax {
    #[k::syntax("{n}")]
    TvNat { n: CompactNat },
    #[k::syntax("- {n}")]
    TvNegNat { n: CompactNat },
    #[k::syntax("@bytes [ ]")]
    TvEmptyBytes(),
    #[k::syntax("@bytes [ {bytes} ]")]
    TvBytes { bytes: TestByteElems },
    #[k::syntax("{s}")]
    TvStr { s: CompactStr },
    #[k::syntax("[ ]")]
    TvEmptyTuple(),
    #[k::syntax("[ {elems} ]")]
    TvTuple { elems: TestValElems },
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
