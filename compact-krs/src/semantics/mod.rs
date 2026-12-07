//! `CompactMachine` configuration and top-level rewrite pipeline:
//! 1. Load `.compact` (`#checkOnly`) or `.compact-test` (`#runExec`).
//! 2. Collect declarations & validate `pragma` / `import` (`CollectProgram`).
//! 3. Typecheck all circuits (`TypeCheckAll`).
//! 4. Reject recursive circuits & enforce `pure` (`CheckRecursionAndPurity`).
//! 5. Enforce Witness Protection Pass (`CheckWppAll`).
//! 6. If `.compact-test`, execute entry circuit (`ExecEntry`) and record `<result>`.

pub mod check;
pub mod exec;
pub mod values;
pub mod wpp;

use k::Term;
use k::builtin::KSequence;
use k::builtin::string::String;

use crate::CompactDocument;
use crate::semantics::check::{
    CheckNoRecursion, CheckPurityAll, CircuitEnvCtor, CollectProgram, DeclTable, DeclTableCtor,
    DeclTableOrErr, DeclTableOrErrCtor, LedgerEnvCtor, TypeCheckAll, WitnessEnvCtor,
};
use crate::semantics::exec::ExecEntry;
use crate::semantics::values::{
    CVal, CValCtor, ErrOrOk, ErrOrOkCtor, IdToStr, ValOrErr, ValOrErrCtor,
};
use crate::semantics::wpp::CheckWppAll;
use crate::syntax::decls::{CompactDeclSyntax, CompactProgram, DeclSeqSyntax};
use crate::syntax::envelope::{CompactTestSyntax, TestArgGroup, WitnessGroup, WitnessGroupSyntax};

k::sorts! {
    Status: k::KResult;
    RunMode: k::KResult;
    PhaseStep: k::KItem;
    LoadedDoc: k::KResult;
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
    #[k::syntax("#runExec({entry}, {args}, {wits})")]
    RunExec { entry: String, args: TestArgGroup, wits: WitnessGroup },
}

#[k::constructors(sort = LoadedDoc, result = k::KResult, internal)]
pub enum LoadedDocCtor {
    #[k::syntax("#loaded({mode}, {prog})")]
    Loaded { mode: RunMode, prog: CompactProgram },
}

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
    use DeclSeqSyntax::*;
    use CompactDeclSyntax::*;
    use LoadedDocCtor::*;
    use RunModeCtor::*;
    use WitnessGroupSyntax::*;

    ld_test_nw: RunNoWitness(entry, args, contract) =>
        Loaded(RunExec(IdToStr(entry), args, EmptyWits()), contract);
    ld_test_w: RunWithWitness(entry, args, witnesses, contract) =>
        Loaded(RunExec(IdToStr(entry), args, witnesses), contract);
    ld_prog_cons: Cons(h, t) => Loaded(CheckOnly(), Cons(h, t));
    ld_prog_pragma: PragmaDecl(n, v) => Loaded(CheckOnly(), PragmaDecl(n, v));
    ld_prog_import: ImportDecl(n) => Loaded(CheckOnly(), ImportDecl(n));
    ld_prog_led: LedgerDecl(n, ty) => Loaded(CheckOnly(), LedgerDecl(n, ty));
    ld_prog_eled: ExportLedgerDecl(n, ty) => Loaded(CheckOnly(), ExportLedgerDecl(n, ty));
    ld_prog_wit: WitnessDecl(n, ps, r) => Loaded(CheckOnly(), WitnessDecl(n, ps, r));
    ld_prog_ewit: ExportWitnessDecl(n, ps, r) => Loaded(CheckOnly(), ExportWitnessDecl(n, ps, r));
    ld_prog_cir: CircuitDecl(n, ps, r, b) => Loaded(CheckOnly(), CircuitDecl(n, ps, r, b));
    ld_prog_pcir: PureCircuitDecl(n, ps, r, b) => Loaded(CheckOnly(), PureCircuitDecl(n, ps, r, b));
    ld_prog_ecir: ExportCircuitDecl(n, ps, r, b) => Loaded(CheckOnly(), ExportCircuitDecl(n, ps, r, b));
    ld_prog_epcir: ExportPureCircuitDecl(n, ps, r, b) => Loaded(CheckOnly(), ExportPureCircuitDecl(n, ps, r, b));
}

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

impl CompactMachine {
    #[k::init]
    pub fn init(pgm: CompactDocument) -> Self {
        Self {
            k: k::k![PhaseStepCtor::StepLoad(LoadDocument(pgm))],
            mode: RunModeCtor::CheckOnly(),
            decls: DeclTableCtor::Decls(
                LedgerEnvCtor::LedNil(),
                WitnessEnvCtor::WitNil(),
                CircuitEnvCtor::CirNil(),
            ),
            result: CValCtor::VNone(),
            status: StatusCtor::Running(),
        }
    }
}

#[k::end(finished)]
pub fn finished(
    k::cells! {
        status: k::configuration::Cell(StatusCtor::Done()),
        ..
    }: CompactMachine,
) {
}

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
