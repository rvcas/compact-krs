//! End-to-end Compact → ZKIR v3.1 lowering and cross-layer semantic equivalence
//! specification (`COMPACT-ZKIR`), composing `compact-krs:core` and `zkir-krs:ir`.
//!
//! Pipeline for `CompactZkirMachine`:
//! 1. Static checks reused from `compact-krs:core` (`CollectProgram`, `TypeCheckAll`,
//!    `CheckNoRecursion`, `CheckPurityAll`, `CheckWppAll`).
//! 2. On `.compact-test`:
//!    - Executes Compact direct operational semantics (`ExecEntry`).
//!    - Lowers the entry circuit to ZKIR v3.1 (`ZIrCircuit`), serializes canonical ZKIR
//!      JSON into `<zkir>`, evaluates the lowered circuit over BLS12-381 `Fr` via
//!      `zkir-krs:ir::EvalZIrCircuit`, and decodes the output wires back to `CVal`.
//!    - Checks cross-layer semantic equivalence (`ValEq(compact_val, zkir_val)`) inside K.

pub mod lower;
pub mod lower_ops;
pub mod wire;

use k::Term;
use k::builtin::KSequence;
use k::builtin::string::String;

use compact_krs::CompactDocument;
use compact_krs::semantics::check::{CheckNoRecursion, CheckPurityAll, TypeCheckAll};
use compact_krs::semantics::decls_env::{
    CollectProgram, DeclTable, DeclTableOrErr, DeclTableOrErrCtor, EmptyDeclTable,
};
use compact_krs::semantics::exec::{ExecEntry, ExecEntryNoWits};
use compact_krs::semantics::values::{
    CVal, CValCtor, ErrOrOk, ErrOrOkCtor, ValEq, ValOrErr, ValOrErrCtor,
};
use compact_krs::semantics::wpp::CheckWppAll;
use compact_krs::semantics::{
    LoadDocument, LoadedDoc, LoadedDocCtor, RunMode, RunModeCtor, Status, StatusCtor,
};
use compact_krs::syntax::decls::CompactProgram;

use crate::lower::{LowerAndEvalEntry, LowerAndEvalEntryNoWits, LowerEvalRes, LowerEvalResCtor};

k::sorts! {
    CzPhaseStep: k::KItem;
    CrossLayerVerdict: k::KResult;
}

#[k::constructors(sort = CzPhaseStep, result = k::KResult, internal)]
pub enum CzPhaseStepCtor {
    #[k::syntax("#czLoad ( {doc} )")]
    CzLoad { doc: LoadedDoc },
    #[k::syntax("#czCollect ( {prog} )")]
    CzCollect { prog: CompactProgram },
    #[k::syntax("#czCollectRes ( {res} )")]
    CzCollectRes { res: DeclTableOrErr },
    #[k::syntax("#czTypeCheck")]
    CzTypeCheck(),
    #[k::syntax("#czTypeCheckRes ( {res} )")]
    CzTypeCheckRes { res: ErrOrOk },
    #[k::syntax("#czRec")]
    CzRec(),
    #[k::syntax("#czRecRes ( {res} )")]
    CzRecRes { res: ErrOrOk },
    #[k::syntax("#czPurity")]
    CzPurity(),
    #[k::syntax("#czPurityRes ( {res} )")]
    CzPurityRes { res: ErrOrOk },
    #[k::syntax("#czWpp")]
    CzWpp(),
    #[k::syntax("#czWppRes ( {res} )")]
    CzWppRes { res: ErrOrOk },
    #[k::syntax("#czRun")]
    CzRun(),
    #[k::syntax("#czFinish ( {verdict} )")]
    CzFinish { verdict: CrossLayerVerdict },
}

#[k::constructors(sort = CrossLayerVerdict, result = k::KResult, internal)]
pub enum CrossLayerVerdictCtor {
    #[k::syntax("#clOk ( {val} , {zkir_json} )")]
    ClOk { val: CVal, zkir_json: String },
    #[k::syntax("#clRefused ( {msg} , {zkir_json} )")]
    ClRefused { msg: String, zkir_json: String },
}

/// Compare Compact direct operational semantics against lowered ZKIR operational semantics.
///
/// - Both succeed and `ValEq(vc, vz)` -> `#clOk(vz, json)`
/// - Both succeed but `!ValEq(vc, vz)` -> `#clRefused("cross-layer semantic mismatch", json)`
/// - ZKIR refuses -> `#clRefused(mz, json)`
/// - Compact refuses but ZKIR erroneously accepts -> `#clOk(vz, json)` (surfaces as an
///   oracle/mutation discrepancy on refused test cases!)
#[k::function(total, internal)]
pub fn CheckCrossLayerEquiv(
    compact_res: Term<ValOrErr>,
    lower_res: Term<LowerEvalRes>,
) -> Term<CrossLayerVerdict>;

k::equations! {
    for CheckCrossLayerEquiv;
    use ValOrErrCtor::*;
    use LowerEvalResCtor::*;
    use CrossLayerVerdictCtor::*;

    ccle_both_ok: (OkVal(vc), LeOk(vz, json)) => CheckCrossLayerValEq(vc, vz, json);
    ccle_zkir_err: (_, LeErr(mz, json)) => ClRefused(mz, json);
    ccle_compact_err_zkir_ok: (ErrVal(_), LeOk(vz, json)) => ClOk(vz, json);
}

#[k::function(total, internal)]
pub fn CheckCrossLayerValEq(
    vc: Term<CVal>,
    vz: Term<CVal>,
    json: Term<String>,
) -> Term<CrossLayerVerdict> {
    if ValEq(vc, vz) {
        CrossLayerVerdictCtor::ClOk(vz, json)
    } else {
        CrossLayerVerdictCtor::ClRefused("cross-layer semantic mismatch", json)
    }
}

#[k::configuration]
pub struct CompactZkirMachine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub mode: RunMode,
    #[k::cell]
    pub decls: DeclTable,
    #[k::cell]
    pub result: CVal,
    #[k::cell]
    pub zkir: String,
    #[k::cell]
    pub status: Status,
}

impl CompactZkirMachine {
    #[k::init]
    pub fn init(pgm: CompactDocument) -> Self {
        Self {
            k: k::k![CzPhaseStepCtor::CzLoad(LoadDocument(pgm))],
            mode: RunModeCtor::CheckOnly(),
            decls: EmptyDeclTable(),
            result: CValCtor::VNone(),
            zkir: "",
            status: StatusCtor::Running(),
        }
    }
}

#[k::end(finished)]
pub fn finished(
    k::cells! {
        status: k::configuration::Cell(StatusCtor::Done()),
        ..
    }: CompactZkirMachine,
) {
}

#[k::end(refused)]
pub fn refused(
    msg: String,
    k::cells! {
        status: k::configuration::Cell(StatusCtor::Refused(msg)),
        ..
    }: CompactZkirMachine,
) -> Term<String> {
    msg
}

k::rules! {
    for CompactZkirMachine;
    use CrossLayerVerdictCtor::*;
    use CzPhaseStepCtor::*;
    use DeclTableOrErrCtor::*;
    use ErrOrOkCtor::*;
    use LoadedDocCtor::*;
    use RunModeCtor::*;
    use StatusCtor::*;

    cz_step_load: {
        k: [CzLoad(Loaded(m, prog)), ..],
        mode: _,
        status: Running(),
    } => {
        k: [CzCollect(prog), ..],
        mode: m,
        status: Running(),
    };

    cz_step_collect: {
        k: [CzCollect(prog), ..],
        status: Running(),
    } => {
        k: [CzCollectRes(CollectProgram(prog)), ..],
        status: Running(),
    };

    cz_step_collect_ok: {
        k: [CzCollectRes(OkDecls(tbl)), ..],
        decls: _,
        status: Running(),
    } => {
        k: [CzTypeCheck(), ..],
        decls: tbl,
        status: Running(),
    };

    cz_step_collect_err: {
        k: [CzCollectRes(ErrDecls(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    cz_step_typecheck: {
        k: [CzTypeCheck(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [CzTypeCheckRes(TypeCheckAll(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    cz_step_typecheck_ok: {
        k: [CzTypeCheckRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [CzRec(), ..],
        status: Running(),
    };

    cz_step_typecheck_err: {
        k: [CzTypeCheckRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    cz_step_rec: {
        k: [CzRec(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [CzRecRes(CheckNoRecursion(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    cz_step_rec_ok: {
        k: [CzRecRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [CzPurity(), ..],
        status: Running(),
    };

    cz_step_rec_err: {
        k: [CzRecRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    cz_step_purity: {
        k: [CzPurity(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [CzPurityRes(CheckPurityAll(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    cz_step_purity_ok: {
        k: [CzPurityRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [CzWpp(), ..],
        status: Running(),
    };

    cz_step_purity_err: {
        k: [CzPurityRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    cz_step_wpp: {
        k: [CzWpp(), ..],
        decls: tbl,
        status: Running(),
    } => {
        k: [CzWppRes(CheckWppAll(tbl)), ..],
        decls: tbl,
        status: Running(),
    };

    cz_step_wpp_ok: {
        k: [CzWppRes(OkUnit()), ..],
        status: Running(),
    } => {
        k: [CzRun(), ..],
        status: Running(),
    };

    cz_step_wpp_err: {
        k: [CzWppRes(ErrMsg(msg)), ..],
        status: Running(),
    } => {
        k: [..],
        status: Refused(msg),
    };

    cz_step_check_only: {
        k: [CzRun(), ..],
        mode: CheckOnly(),
        status: Running(),
    } => {
        k: [..],
        mode: CheckOnly(),
        status: Done(),
    };

    cz_step_run_nw: {
        k: [CzRun(), ..],
        mode: RunExecNoWits(entry, args),
        decls: tbl,
        status: Running(),
    } => {
        k: [
            CzFinish(CheckCrossLayerEquiv(
                ExecEntryNoWits(entry, args, tbl),
                LowerAndEvalEntryNoWits(entry, args, tbl),
            )),
            ..
        ],
        mode: RunExecNoWits(entry, args),
        decls: tbl,
        status: Running(),
    };

    cz_step_run: {
        k: [CzRun(), ..],
        mode: RunExec(entry, args, wits),
        decls: tbl,
        status: Running(),
    } => {
        k: [
            CzFinish(CheckCrossLayerEquiv(
                ExecEntry(entry, args, wits, tbl),
                LowerAndEvalEntry(entry, args, wits, tbl),
            )),
            ..
        ],
        mode: RunExec(entry, args, wits),
        decls: tbl,
        status: Running(),
    };

    cz_step_finish_ok: {
        k: [CzFinish(ClOk(v, json)), ..],
        result: _,
        zkir: _,
        status: Running(),
    } => {
        k: [..],
        result: v,
        zkir: json,
        status: Done(),
    };

    cz_step_finish_refused: {
        k: [CzFinish(ClRefused(msg, json)), ..],
        zkir: _,
        status: Running(),
    } => {
        k: [..],
        zkir: json,
        status: Refused(msg),
    };
}

#[cfg(test)]
mod tests {
    #[test]
    fn host_descriptors_register_without_error() {
        let count = k::host_descriptors().count();
        assert!(count > 0, "expected registered KRS descriptors");
    }
}
