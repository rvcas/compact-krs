//! `CompactMachine` configuration and top-level rewrite pipeline (M2.2):
//! 1. Load `.compact` (`#checkOnly`) or `.compact-test` (`#runExec`).
//! 2. Collect declarations, expand modules/imports, validate `pragma` (`CollectProgram`).
//! 3. Typecheck constructor and all circuits (`TypeCheckAll`).
//! 4. Reject recursive circuits (`CheckNoRecursion`).
//! 5. Enforce `pure` (`CheckPurityAll`).
//! 6. Enforce Witness Protection Pass (`CheckWppAll`).
//! 7. If `.compact-test`, execute entry circuit (`ExecEntry`) and record `<result>`.

pub mod check;
pub mod decls_env;
pub mod exec;
pub mod ledger_ops;
pub mod type_res;
pub mod values;
pub mod wpp;

use k::Term;
#[cfg(not(compact_mode = "core"))]
use k::builtin::KSequence;
use k::builtin::string::String;

use crate::CompactDocument;
#[cfg(not(compact_mode = "core"))]
use crate::semantics::check::{CheckNoRecursion, CheckPurityAll, TypeCheckAll};
#[cfg(not(compact_mode = "core"))]
use crate::semantics::decls_env::{
    CollectProgram, DeclTable, DeclTableOrErr, DeclTableOrErrCtor, EmptyDeclTable,
};
#[cfg(not(compact_mode = "core"))]
use crate::semantics::exec::{ExecEntry, ExecEntryNoWits};
#[cfg(not(compact_mode = "core"))]
use crate::semantics::values::{CVal, CValCtor, ErrOrOk, ErrOrOkCtor, ValOrErr, ValOrErrCtor};
use crate::semantics::values::IdToStr;
#[cfg(not(compact_mode = "core"))]
use crate::semantics::wpp::CheckWppAll;
use crate::syntax::decls::{CompactProgram, CompactProgramSyntax};
use crate::syntax::envelope::{CompactTestSyntax, TestArgGroup, WitnessGroup};

k::sorts! {
    Status: k::KResult;
    RunMode: k::KResult;
    LoadedDoc: k::KResult;
}

#[cfg(not(compact_mode = "core"))]
k::sorts! {
    PhaseStep: k::KItem;
}

#[k::constructors(sort = Status, result = k::KResult, internal)]
pub enum StatusCtor {
    #[k::syntax("#running")]
    Running(),
    #[k::syntax("#done")]
    Done(),
    #[k::syntax("#refused({msg})")]
    Refused { msg: String },
}

#[k::constructors(sort = RunMode, result = k::KResult, internal)]
pub enum RunModeCtor {
    #[k::syntax("#checkOnly")]
    CheckOnly(),
    #[k::syntax("#runExecNoWits({entry}, {args})")]
    RunExecNoWits { entry: String, args: TestArgGroup },
    #[k::syntax("#runExec({entry}, {args}, {wits})")]
    RunExec { entry: String, args: TestArgGroup, wits: WitnessGroup },
}

#[k::constructors(sort = LoadedDoc, result = k::KResult, internal)]
pub enum LoadedDocCtor {
    #[k::syntax("#loaded({mode}, {prog})")]
    Loaded { mode: RunMode, prog: CompactProgram },
}

#[cfg(not(compact_mode = "core"))]
#[k::constructors(sort = PhaseStep, result = k::KResult, internal)]
pub enum PhaseStepCtor {
    #[k::syntax("#stepLoad({doc})")]
    StepLoad { doc: LoadedDoc },
    #[k::syntax("#stepCollect({prog})")]
    StepCollect { prog: CompactProgram },
    #[k::syntax("#stepCollectRes({res})")]
    StepCollectRes { res: DeclTableOrErr },
    #[k::syntax("#stepTypeCheck")]
    StepTypeCheck(),
    #[k::syntax("#stepTypeCheckRes({res})")]
    StepTypeCheckRes { res: ErrOrOk },
    #[k::syntax("#stepRec")]
    StepRec(),
    #[k::syntax("#stepRecRes({res})")]
    StepRecRes { res: ErrOrOk },
    #[k::syntax("#stepPurity")]
    StepPurity(),
    #[k::syntax("#stepPurityRes({res})")]
    StepPurityRes { res: ErrOrOk },
    #[k::syntax("#stepWpp")]
    StepWpp(),
    #[k::syntax("#stepWppRes({res})")]
    StepWppRes { res: ErrOrOk },
    #[k::syntax("#stepExec")]
    StepExec(),
    #[k::syntax("#stepExecRes({res})")]
    StepExecRes { res: ValOrErr },
}

#[k::function(total, internal)]
pub fn LoadDocument(doc: Term<CompactDocument>) -> Term<LoadedDoc>;

k::equations! {
    for LoadDocument;
    use CompactTestSyntax::*;
    use CompactProgramSyntax::*;
    use LoadedDocCtor::*;
    use RunModeCtor::*;

    ld_test_nw: RunNoWitness(_, entry, args, _, contract) =>
        Loaded(RunExecNoWits(IdToStr(entry), args), contract);
    ld_test_w: RunWithWitness(_, entry, args, witnesses, _, contract) =>
        Loaded(RunExec(IdToStr(entry), args, witnesses), contract);
    ld_prog: Program(ds) => Loaded(CheckOnly(), Program(ds));
}

#[cfg(not(compact_mode = "core"))]
#[k::configuration]
pub struct CompactMachine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub mode: RunMode,
    #[k::cell]
    pub decls: DeclTable,
    #[k::cell]
    pub result: CVal,
    #[k::cell]
    pub status: Status,
}

#[cfg(not(compact_mode = "core"))]
impl CompactMachine {
    #[k::init]
    pub fn init(pgm: CompactDocument) -> Self {
        Self {
            k: k::k![PhaseStepCtor::StepLoad(LoadDocument(pgm))],
            mode: RunModeCtor::CheckOnly(),
            decls: EmptyDeclTable(),
            result: CValCtor::VNone(),
            status: StatusCtor::Running(),
        }
    }
}

#[cfg(not(compact_mode = "core"))]
#[k::end(finished)]
pub fn finished(
    k::cells! {
        status: k::configuration::Cell(StatusCtor::Done()),
        ..
    }: CompactMachine,
) {
}

#[cfg(not(compact_mode = "core"))]
#[k::end(refused)]
pub fn refused(
    msg: String,
    k::cells! {
        status: k::configuration::Cell(StatusCtor::Refused(msg)),
        ..
    }: CompactMachine,
) -> Term<String> {
    msg
}

#[cfg(not(compact_mode = "core"))]
k::rules! {
    for CompactMachine;
    use DeclTableOrErrCtor::*;
    use ErrOrOkCtor::*;
    use LoadedDocCtor::*;
    use PhaseStepCtor::*;
    use RunModeCtor::*;
    use StatusCtor::*;
    use ValOrErrCtor::*;

    step_load: {
        k: [StepLoad(Loaded(m, prog)), ..],
        mode: _,
        status: Running(),
    } => {
        k: [StepCollect(prog), ..],
        mode: m,
        status: Running(),
    };

    step_collect: {
        k: [StepCollect(prog), ..],
        status: Running(),
    } => {
        k: [StepCollectRes(CollectProgram(prog)), ..],
        status: Running(),
    };

    step_collect_ok: {
        k: [StepCollectRes(OkDecls(tbl)), ..],
        decls: _,
        status: Running(),
    } => {
        k: [StepTypeCheck(), ..],
        decls: tbl,
        status: Running(),
    };

    step_collect_err: {
        k: [StepCollectRes(ErrDecls(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    step_typecheck: {
        k: [StepTypeCheck(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [StepTypeCheckRes(TypeCheckAll(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    step_typecheck_ok: {
        k: [StepTypeCheckRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [StepRec(), ..],
        status: Running(),
    };

    step_typecheck_err: {
        k: [StepTypeCheckRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    step_rec: {
        k: [StepRec(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [StepRecRes(CheckNoRecursion(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    step_rec_ok: {
        k: [StepRecRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [StepPurity(), ..],
        status: Running(),
    };

    step_rec_err: {
        k: [StepRecRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    step_purity: {
        k: [StepPurity(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [StepPurityRes(CheckPurityAll(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    step_purity_ok: {
        k: [StepPurityRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [StepWpp(), ..],
        status: Running(),
    };

    step_purity_err: {
        k: [StepPurityRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    step_wpp: {
        k: [StepWpp(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [StepWppRes(CheckWppAll(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    step_wpp_ok: {
        k: [StepWppRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [StepExec(), ..],
        status: Running(),
    };

    step_wpp_err: {
        k: [StepWppRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    step_exec_check_only: {
        k: [StepExec(), ..],
        mode: CheckOnly(),
        status: Running(),
    } => {
        k: [..],
        mode: CheckOnly(),
        status: Done(),
    };

    step_exec_run_nw: {
        k: [StepExec(), ..],
        mode: RunExecNoWits(entry, args),
        decls: tbl,
        status: Running(),
    } => {
        k: [StepExecRes(ExecEntryNoWits(entry, args, tbl)), ..],
        mode: RunExecNoWits(entry, args),
        decls: tbl,
        status: Running(),
    };

    step_exec_run: {
        k: [StepExec(), ..],
        mode: RunExec(entry, args, wits),
        decls: tbl,
        status: Running(),
    } => {
        k: [StepExecRes(ExecEntry(entry, args, wits, tbl)), ..],
        mode: RunExec(entry, args, wits),
        decls: tbl,
        status: Running(),
    };

    step_exec_ok: {
        k: [StepExecRes(OkVal(v)), ..],
        result: _,
        status: Running(),
    } => {
        k: [..],
        result: v,
        status: Done(),
    };

    step_exec_err: {
        k: [StepExecRes(ErrVal(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };
}
