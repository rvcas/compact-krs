//! Operational execution semantics for `zkir-krs`:
//!
//! - [`field`]: BLS12-381 `Fr` field arithmetic and little-endian hex immediate decoding.
//! - [`eval`]: elaboration of `ZkirCircuit` / `ZkirTest`, execution of all M1.1 ZKIR
//!   instructions, transcript validation, and `#[k::end]` completion/refusal.

pub mod bytes;
pub mod curves;
pub mod eval;
pub mod field;
pub mod hashes;
pub mod poseidon;

use k::Term;
use k::builtin::{Bool, Int, KSequence, Map, int, map, string};

use crate::ZkirDocument;
use crate::lexical::{
    TyBool, TyByte, TyBytes, TyCurve25519Base, TyCurve25519Point, TyCurve25519Scalar,
    TyJubjubPoint, TyJubjubScalar, TyNative, TySecp256k1Base, TySecp256k1Point, TySecp256k1Scalar,
    TySecp256r1Base, TySecp256r1Point, TySecp256r1Scalar,
};
use crate::syntax::{
    HexImmElems, HexImmElemsSeq, HexImmList, HexImmListSyntax, Operand, OperandElems,
    OperandElemsSeq, OperandList, OperandListSyntax, TypedInputElems, TypedInputElemsSeq,
    TypedInputList, TypedInputListSyntax, TypedInputSyntax, VarElems, VarElemsSeq, VarList,
    VarListSyntax, ZkirInstr, ZkirInstrElems, ZkirInstrElemsSeq, ZkirInstrList,
    ZkirInstrListSyntax, ZkirType, ZkirTypeElems, ZkirTypeElemsSeq, ZkirTypeList,
    ZkirTypeListSyntax,
};
use crate::semantics::bytes::{EncodeVal, IntListLen};
use crate::semantics::field::{DecodeBytesTypeLen, DecodeHexImm, DecodeVar, MAX_BYTES_LEN};

// ---------------------------------------------------------------------------
// Internal runtime sorts
// ---------------------------------------------------------------------------

k::sorts! {
    // Runtime typed ZKIR value (`Native(Fr)` or `Bool`).
    ZkirVal: k::KResult;
    // Runtime ZKIR type tag (`Native` or `Bool`).
    RtType: k::KResult;
    // Ordered list of runtime ZKIR values (used for `<outputs>`).
    ValList: k::KResult;
    // Ordered list of canonical `Fr` integers (used for `<pis>` and transcript queues).
    IntList: k::KResult;
    // Single `pi_skips` entry (`None` = active Impact, `Some(n)` = skipped Impact of `n` inputs).
    SkipItem: k::KResult;
    // Ordered list of `pi_skips` entries (used for `<piskips>`).
    SkipList: k::KResult;
    // Ordered list of runtime types (circuit declared output types).
    RtTypeList: k::KResult;
    // Single declared circuit input `(name, type)`.
    InputDecl: k::KResult;
    // Ordered list of declared circuit inputs.
    InputDeclList: k::KResult;
    // Ordered list of instructions to execute.
    InstrQueue: k::KResult;
    // Ordered list of operands.
    OpQueue: k::KResult;
    // Ordered list of variable name strings.
    StrList: k::KResult;
    // Top-level execution status (`Running`, `Done`, `Refused(msg)`).
    ExecStatus: k::KResult;
    // Internal control steps pushed onto `<k>`.
    ExecControl: k::KItem;
    // Optional decoded `ZkirVal` result (either `#okVal(v)` or `#errVal(msg)`).
    ValOrErr: k::KResult;
    // Optional decoded `IntList` result (either `#okInts(xs)` or `#errInts(msg)`).
    IntsOrErr: k::KResult;
    // Optional communications commitment `(comm, rand)` from `ProofPreimage`.
    OptComm: k::KResult;
}

// ---------------------------------------------------------------------------
// Runtime value, type, list, and status constructors
// ---------------------------------------------------------------------------

#[k::constructors(sort = ZkirVal, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ZkirValCtor {
    #[k::syntax("#vNative({v})")] VNative { v: Int },
    #[k::syntax("#vBool({v})")] VBool { v: Bool },
    #[k::syntax("#vByte({v})")] VByte { v: Int },
    #[k::syntax("#vBytes({bs})")] VBytes { bs: IntList },
    #[k::syntax("#vField({ty}, {v})")] VField { ty: RtType, v: Int },
    #[k::syntax("#vPointAffine({ty}, {x}, {y})")] VPointAffine { ty: RtType, x: Int, y: Int },
    #[k::syntax("#vPointInf({ty})")] VPointInf { ty: RtType },
}

#[k::constructors(sort = RtType, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum RtTypeCtor {
    #[k::syntax("#tNative")] TNative(),
    #[k::syntax("#tBool")] TBool(),
    #[k::syntax("#tByte")] TByte(),
    #[k::syntax("#tBytes({len})")] TBytes { len: Int },
    #[k::syntax("#tJubjubPoint")] TJubjubPoint(),
    #[k::syntax("#tJubjubScalar")] TJubjubScalar(),
    #[k::syntax("#tSecp256k1Point")] TSecp256k1Point(),
    #[k::syntax("#tSecp256k1Base")] TSecp256k1Base(),
    #[k::syntax("#tSecp256k1Scalar")] TSecp256k1Scalar(),
    #[k::syntax("#tSecp256r1Point")] TSecp256r1Point(),
    #[k::syntax("#tSecp256r1Base")] TSecp256r1Base(),
    #[k::syntax("#tSecp256r1Scalar")] TSecp256r1Scalar(),
    #[k::syntax("#tCurve25519Point")] TCurve25519Point(),
    #[k::syntax("#tCurve25519Base")] TCurve25519Base(),
    #[k::syntax("#tCurve25519Scalar")] TCurve25519Scalar(),
}

#[k::constructors(sort = ValList, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum ValListCtor {
    #[k::syntax(".ValList")] Nil(),
    #[k::syntax("#vcons({head}, {tail})")] Cons { head: ZkirVal, tail: ValList },
}

#[k::constructors(sort = IntList, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum IntListCtor {
    #[k::syntax(".IntList")] Nil(),
    #[k::syntax("#icons({head}, {tail})")] Cons { head: Int, tail: IntList },
}

#[k::constructors(sort = SkipItem, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum SkipItemCtor {
    #[k::syntax("#skipNone")] SkipNone(),
    #[k::syntax("#skipSome({count})")] SkipSome { count: Int },
}

#[k::constructors(sort = SkipList, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum SkipListCtor {
    #[k::syntax(".SkipList")] Nil(),
    #[k::syntax("#scons({head}, {tail})")] Cons { head: SkipItem, tail: SkipList },
}

#[k::constructors(sort = RtTypeList, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum RtTypeListCtor {
    #[k::syntax(".RtTypeList")] Nil(),
    #[k::syntax("#tcons({head}, {tail})")] Cons { head: RtType, tail: RtTypeList },
}

#[k::constructors(sort = InputDecl, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum InputDeclCtor {
    #[k::syntax("#inputDecl({name}, {ty})")] Decl { name: string::String, ty: RtType },
}

#[k::constructors(sort = InputDeclList, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum InputDeclListCtor {
    #[k::syntax(".InputDeclList")] Nil(),
    #[k::syntax("#dcons({head}, {tail})")] Cons { head: InputDecl, tail: InputDeclList },
}

#[k::constructors(sort = InstrQueue, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum InstrQueueCtor {
    #[k::syntax(".InstrQueue")] Nil(),
    #[k::syntax("#qcons({head}, {tail})")] Cons { head: ZkirInstr, tail: InstrQueue },
}

#[k::constructors(sort = OpQueue, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum OpQueueCtor {
    #[k::syntax(".OpQueue")] Nil(),
    #[k::syntax("#ocons({head}, {tail})")] Cons { head: Operand, tail: OpQueue },
}

#[k::constructors(sort = StrList, result = k::KResult, internal)]
#[k::precedence((Nil, Cons))]
#[rustfmt::skip]
pub enum StrListCtor {
    #[k::syntax(".StrList")] Nil(),
    #[k::syntax("#strcons({head}, {tail})")] Cons { head: string::String, tail: StrList },
}

#[k::constructors(sort = ExecStatus, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ExecStatusCtor {
    #[k::syntax("#running")] Running(),
    #[k::syntax("#done")] Done(),
    #[k::syntax("#refused({msg})")] Refused { msg: string::String },
}

#[k::constructors(sort = ValOrErr, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ValOrErrCtor {
    #[k::syntax("#okVal({val})")] OkVal { val: ZkirVal },
    #[k::syntax("#errVal({msg})")] ErrVal { msg: string::String },
}

#[k::constructors(sort = IntsOrErr, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum IntsOrErrCtor {
    #[k::syntax("#okInts({vals})")] OkInts { vals: IntList },
    #[k::syntax("#errInts({msg})")] ErrInts { msg: string::String },
}

#[k::constructors(sort = OptComm, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum OptCommCtor {
    #[k::syntax("#noComm")] NoComm(),
    #[k::syntax("#someComm({comm}, {rand})")] SomeComm { comm: Int, rand: Int },
}

#[k::constructors(sort = ExecControl, result = k::KResult, internal)]
#[rustfmt::skip]
pub enum ExecControlCtor {
    /// Load top-level circuit fields (with `syntax_only = true` for bare `.zkir`).
    #[k::syntax("#loadCircuitFields({fields}, {syntax_only})")]
    LoadCircuitFields {
        fields: crate::syntax::CircuitFields,
        syntax_only: Bool,
    },
    /// Validate that all required circuit fields were supplied.
    #[k::syntax("#checkCircuitFields({syntax_only})")]
    CheckCircuitFields { syntax_only: Bool },
    /// Load `ProofPreimage` fields into transcript/input cells.
    #[k::syntax("#loadPreimage({preimage})")]
    LoadPreimage { preimage: crate::syntax::ZkirPreimage },
    #[k::syntax("#loadPreimageFields({fields})")]
    LoadPreimageFields { fields: crate::syntax::PreimageFields },
    /// Decode declared circuit inputs from `<rawinputs>` into `<mem>`.
    #[k::syntax("#bindInputs({decls})")]
    BindInputs { decls: InputDeclList },
    /// Execute the queued instructions sequentially.
    #[k::syntax("#runInstrs({instrs})")]
    RunInstrs { instrs: InstrQueue },
    /// Execute a single ZKIR instruction.
    #[k::syntax("#execInstr({instr})")]
    ExecInstr { instr: ZkirInstr },
    /// Execute `Impact` active input list (`guard == 1`).
    #[k::syntax("#execImpactActive({ops})")]
    ExecImpactActive { ops: OpQueue },
    /// Execute `Output` operand list against declared `<outtypes>`.
    #[k::syntax("#execOutputVals({ops}, {tys})")]
    ExecOutputVals { ops: OpQueue, tys: RtTypeList },
    /// Finalize execution: check all transcripts consumed and mark `#done`.
    #[k::syntax("#finishExec")]
    FinishExec(),
    /// Transition machine into `#refused(msg)` state and clear `<k>`.
    #[k::syntax("#fail({msg})")]
    Fail { msg: string::String },
}

// ---------------------------------------------------------------------------
// Machine configuration & end predicates
// ---------------------------------------------------------------------------

/// Operational execution configuration for ZKIR v3.0–3.2.
#[k::configuration]
pub struct ZkirMachine {
    #[k::cell]
    pub k: KSequence,
    /// Circuit variable memory (`"%v_0" |-> ZkirVal`).
    #[k::cell]
    pub mem: Map<string::String, ZkirVal>,
    /// Declared circuit inputs.
    #[k::cell]
    pub indecls: InputDeclList,
    /// Declared circuit output types.
    #[k::cell]
    pub outtypes: RtTypeList,
    /// Queued circuit instructions.
    #[k::cell]
    pub instrs: InstrQueue,
    /// `do_communications_commitment` flag.
    #[k::cell]
    pub docomm: Bool,
    /// Bitmask tracking seen required circuit fields (bits 0..4: ver, in, out, comm, instrs).
    #[k::cell]
    pub seenfields: Int,
    /// Remaining raw `ProofPreimage.inputs` field elements.
    #[k::cell]
    pub rawinputs: IntList,
    /// Original raw `ProofPreimage.inputs` preserved for communications commitment.
    #[k::cell]
    pub allrawinputs: IntList,
    /// Optional `ProofPreimage.communications_commitment` pair `(comm, rand)`.
    #[k::cell]
    pub commcomm: OptComm,
    /// `ProofPreimage.binding_input` field element.
    #[k::cell]
    pub binding: Int,
    /// Remaining `ProofPreimage.private_transcript` field elements.
    #[k::cell]
    pub privtx: IntList,
    /// Remaining `ProofPreimage.public_transcript_inputs` field elements.
    #[k::cell]
    pub pubtxin: IntList,
    /// Remaining `ProofPreimage.public_transcript_outputs` field elements.
    #[k::cell]
    pub pubtxout: IntList,
    /// Accumulated public input vector (`pis`).
    #[k::cell]
    pub pis: IntList,
    /// Accumulated `pi_skips` vector.
    #[k::cell]
    pub piskips: SkipList,
    /// Accumulated typed `Output` values.
    #[k::cell]
    pub outputs: ValList,
    /// Execution status (`#running`, `#done`, `#refused(msg)`).
    #[k::cell]
    pub status: ExecStatus,
}

impl ZkirMachine {
    #[k::init]
    pub fn init(pgm: ZkirDocument) -> Self {
        Self {
            k: k::k![pgm],
            mem: map::empty(),
            indecls: InputDeclListCtor::Nil(),
            outtypes: RtTypeListCtor::Nil(),
            instrs: InstrQueueCtor::Nil(),
            docomm: false,
            seenfields: 0,
            rawinputs: IntListCtor::Nil(),
            allrawinputs: IntListCtor::Nil(),
            commcomm: OptCommCtor::NoComm(),
            binding: 0,
            privtx: IntListCtor::Nil(),
            pubtxin: IntListCtor::Nil(),
            pubtxout: IntListCtor::Nil(),
            pis: IntListCtor::Nil(),
            piskips: SkipListCtor::Nil(),
            outputs: ValListCtor::Nil(),
            status: ExecStatusCtor::Running(),
        }
    }
}

/// Normal completion: status is `#done`.
#[k::end(finished)]
pub fn finished(
    k::cells! {
        status: k::configuration::Cell(ExecStatusCtor::Done()),
        ..
    }: ZkirMachine,
) {
}

/// Refused execution (constraint failure, type error, malformed field element, etc.).
#[k::end(refused)]
pub fn refused(
    msg: string::String,
    k::cells! {
        status: k::configuration::Cell(ExecStatusCtor::Refused(msg)),
        ..
    }: ZkirMachine,
) -> Term<string::String> {
    msg
}

// ---------------------------------------------------------------------------
// List and AST conversion helpers
// ---------------------------------------------------------------------------

#[k::function(total, internal)]
pub fn AppendIntList(a: Term<IntList>, b: Term<IntList>) -> Term<IntList>;

k::equations! {
    for AppendIntList;
    use IntListCtor::*;

    append_il_nil:  (Nil(), b) => b;
    append_il_cons: (Cons(h, t), b) => Cons(h, AppendIntList(t, b));
}

#[k::function(total, internal)]
pub fn RepeatZeros(n: Term<Int>) -> Term<IntList>;

k::equations! {
    for RepeatZeros;
    use IntListCtor::*;

    #[k::requires(n <= 0)]
    repeat_zeros_zero: n => Nil();

    #[k::requires(n > 0)]
    repeat_zeros_step: n => Cons(0, RepeatZeros(n - 1));
}

#[k::function(total, internal)]
pub fn AppendSkipList(a: Term<SkipList>, b: Term<SkipList>) -> Term<SkipList>;

k::equations! {
    for AppendSkipList;
    use SkipListCtor::*;

    append_sl_nil:  (Nil(), b) => b;
    append_sl_cons: (Cons(h, t), b) => Cons(h, AppendSkipList(t, b));
}

#[k::function(total, internal)]
pub fn AppendValList(a: Term<ValList>, b: Term<ValList>) -> Term<ValList>;

k::equations! {
    for AppendValList;
    use ValListCtor::*;

    append_vl_nil:  (Nil(), b) => b;
    append_vl_cons: (Cons(h, t), b) => Cons(h, AppendValList(t, b));
}

#[k::function(total, internal)]
pub fn EncodeValList(vs: Term<ValList>) -> Term<IntList>;

k::equations! {
    for EncodeValList;
    use ValListCtor::*;

    enc_vl_nil:  Nil() => IntListCtor::Nil();
    enc_vl_cons: Cons(h, t) => AppendIntList(EncodeVal(h), EncodeValList(t));
}

#[k::function(total, internal)]
pub fn OpQueueLen(ops: Term<OpQueue>) -> Term<Int>;

k::equations! {
    for OpQueueLen;
    use OpQueueCtor::*;

    oq_len_nil:  Nil() => 0;
    oq_len_cons: Cons(_, t) => 1 + OpQueueLen(t);
}

#[k::function(total, internal)]
pub fn RtTypeOfVal(v: Term<ZkirVal>) -> Term<RtType>;

k::equations! {
    for RtTypeOfVal;
    use ZkirValCtor::*;
    use RtTypeCtor::*;

    rtty_native: VNative(_) => TNative();
    rtty_bool:   VBool(_) => TBool();
    rtty_byte:   VByte(_) => TByte();
    rtty_bytes:  VBytes(bs) => TBytes(IntListLen(bs));
    rtty_field:  VField(ty, _) => ty;
    rtty_pt_aff: VPointAffine(ty, _, _) => ty;
    rtty_pt_inf: VPointInf(ty) => ty;
}

#[k::function(total, internal)]
pub fn DefaultValForType(t: Term<RtType>) -> Term<ZkirVal>;

k::equations! {
    for DefaultValForType;
    use RtTypeCtor::*;
    use ZkirValCtor::*;

    default_native:   TNative() => VNative(0);
    default_bool:     TBool() => VBool(false);
    default_byte:     TByte() => VByte(0);
    default_bytes:    TBytes(n) => VBytes(RepeatZeros(n));
    default_jj_pt:    TJubjubPoint() => VPointAffine(TJubjubPoint(), 0, 1);
    default_jj_s:     TJubjubScalar() => VField(TJubjubScalar(), 0);
    default_k256_pt:  TSecp256k1Point() => VPointInf(TSecp256k1Point());
    default_k256_b:   TSecp256k1Base() => VField(TSecp256k1Base(), 0);
    default_k256_s:   TSecp256k1Scalar() => VField(TSecp256k1Scalar(), 0);
    default_p256_pt:  TSecp256r1Point() => VPointInf(TSecp256r1Point());
    default_p256_b:   TSecp256r1Base() => VField(TSecp256r1Base(), 0);
    default_p256_s:   TSecp256r1Scalar() => VField(TSecp256r1Scalar(), 0);
    default_25519_pt: TCurve25519Point() => VPointAffine(TCurve25519Point(), 0, 1);
    default_25519_b:  TCurve25519Base() => VField(TCurve25519Base(), 0);
    default_25519_s:  TCurve25519Scalar() => VField(TCurve25519Scalar(), 0);
}

#[k::function(total, internal)]
pub fn IsTypeValid(t: Term<RtType>) -> Term<Bool>;

k::equations! {
    for IsTypeValid;
    use RtTypeCtor::*;

    valid_ty_bytes: TBytes(n) => n >= 1 && n <= MAX_BYTES_LEN;

    #[k::equation(owise)]
    valid_ty_other: _ => true;
}

#[k::function(total, internal)]
pub fn AllInputTypesValid(ds: Term<InputDeclList>) -> Term<Bool>;

k::equations! {
    for AllInputTypesValid;
    use InputDeclListCtor::*;
    use InputDeclCtor::*;

    valid_ins_nil:  Nil() => true;
    valid_ins_cons: Cons(Decl(_, ty), rest) => IsTypeValid(ty) && AllInputTypesValid(rest);
}

#[k::function(total, internal)]
pub fn AllOutputTypesValid(ts: Term<RtTypeList>) -> Term<Bool>;

k::equations! {
    for AllOutputTypesValid;
    use RtTypeListCtor::*;

    valid_outs_nil:  Nil() => true;
    valid_outs_cons: Cons(ty, rest) => IsTypeValid(ty) && AllOutputTypesValid(rest);
}

#[k::function(total, assumed = "ZkirType covers all 15 ZKIR v3 type tokens", internal)]
pub fn LowerType(t: Term<ZkirType>) -> Term<RtType>;

k::equations! {
    for LowerType;
    use RtTypeCtor::*;

    #[k::requires(k::is!(TyNative, t))]
    lower_ty_native: t => TNative();

    #[k::requires(k::is!(TyBool, t))]
    lower_ty_bool: t => TBool();

    #[k::requires(k::is!(TyByte, t))]
    lower_ty_byte: t => TByte();

    #[k::requires(k::is!(TyBytes, t))]
    lower_ty_bytes: t => TBytes(DecodeBytesTypeLen(t));

    #[k::requires(k::is!(TyJubjubPoint, t))]
    lower_ty_jj_pt: t => TJubjubPoint();

    #[k::requires(k::is!(TyJubjubScalar, t))]
    lower_ty_jj_s: t => TJubjubScalar();

    #[k::requires(k::is!(TySecp256k1Point, t))]
    lower_ty_k256_pt: t => TSecp256k1Point();

    #[k::requires(k::is!(TySecp256k1Base, t))]
    lower_ty_k256_b: t => TSecp256k1Base();

    #[k::requires(k::is!(TySecp256k1Scalar, t))]
    lower_ty_k256_s: t => TSecp256k1Scalar();

    #[k::requires(k::is!(TySecp256r1Point, t))]
    lower_ty_p256_pt: t => TSecp256r1Point();

    #[k::requires(k::is!(TySecp256r1Base, t))]
    lower_ty_p256_b: t => TSecp256r1Base();

    #[k::requires(k::is!(TySecp256r1Scalar, t))]
    lower_ty_p256_s: t => TSecp256r1Scalar();

    #[k::requires(k::is!(TyCurve25519Point, t))]
    lower_ty_25519_pt: t => TCurve25519Point();

    #[k::requires(k::is!(TyCurve25519Base, t))]
    lower_ty_25519_b: t => TCurve25519Base();

    #[k::requires(k::is!(TyCurve25519Scalar, t))]
    lower_ty_25519_s: t => TCurve25519Scalar();
}

#[k::function(total, internal)]
pub fn LowerTypeList(ts: Term<ZkirTypeList>) -> Term<RtTypeList>;

k::equations! {
    for LowerTypeList;
    use ZkirTypeListSyntax::*;

    lower_tl_empty: Empty() => RtTypeListCtor::Nil();
    lower_tl_ne:    NonEmpty(es) => LowerTypeElems(es);
}

#[k::function(total, assumed = "ZkirTypeElems is ZkirType or Cons", internal)]
pub fn LowerTypeElems(es: Term<ZkirTypeElems>) -> Term<RtTypeList>;

k::equations! {
    for LowerTypeElems;

    lower_te_cons: ZkirTypeElemsSeq::Cons(h, t) => RtTypeListCtor::Cons(LowerType(h), LowerTypeElems(t));
    #[k::requires(k::is!(ZkirType, one))]
    lower_te_one:  one => RtTypeListCtor::Cons(LowerType(one), RtTypeListCtor::Nil());
}

#[k::function(total, internal)]
pub fn LowerInputList(ins: Term<TypedInputList>) -> Term<InputDeclList>;

k::equations! {
    for LowerInputList;
    use TypedInputListSyntax::*;

    lower_il_empty: Empty() => InputDeclListCtor::Nil();
    lower_il_ne:    NonEmpty(es) => LowerInputElems(es);
}

#[k::function(total, internal)]
pub fn LowerInputElems(es: Term<TypedInputElems>) -> Term<InputDeclList>;

k::equations! {
    for LowerInputElems;

    lower_ie_cons: TypedInputElemsSeq::Cons(TypedInputSyntax::Input(_, name, _, ty), t) =>
        InputDeclListCtor::Cons(InputDeclCtor::Decl(DecodeVar(name), LowerType(ty)), LowerInputElems(t));
    lower_ie_one: TypedInputSyntax::Input(_, name, _, ty) =>
        InputDeclListCtor::Cons(InputDeclCtor::Decl(DecodeVar(name), LowerType(ty)), InputDeclListCtor::Nil());
}

#[k::function(total, internal)]
pub fn LowerInstrList(ins: Term<ZkirInstrList>) -> Term<InstrQueue>;

k::equations! {
    for LowerInstrList;
    use ZkirInstrListSyntax::*;

    lower_instl_empty: Empty() => InstrQueueCtor::Nil();
    lower_instl_ne:    NonEmpty(es) => LowerInstrElems(es);
}

#[k::function(total, assumed = "ZkirInstrElems is ZkirInstr or Cons", internal)]
pub fn LowerInstrElems(es: Term<ZkirInstrElems>) -> Term<InstrQueue>;

k::equations! {
    for LowerInstrElems;

    lower_inste_cons: ZkirInstrElemsSeq::Cons(h, t) => InstrQueueCtor::Cons(h, LowerInstrElems(t));
    #[k::requires(k::is!(ZkirInstr, one))]
    lower_inste_one:  one => InstrQueueCtor::Cons(one, InstrQueueCtor::Nil());
}

#[k::function(total, internal)]
pub fn LowerOperandList(ops: Term<OperandList>) -> Term<OpQueue>;

k::equations! {
    for LowerOperandList;
    use OperandListSyntax::*;

    lower_opl_empty: Empty() => OpQueueCtor::Nil();
    lower_opl_ne:    NonEmpty(es) => LowerOperandElems(es);
}

#[k::function(total, assumed = "OperandElems is Operand or Cons", internal)]
pub fn LowerOperandElems(es: Term<OperandElems>) -> Term<OpQueue>;

k::equations! {
    for LowerOperandElems;

    lower_ope_cons: OperandElemsSeq::Cons(h, t) => OpQueueCtor::Cons(h, LowerOperandElems(t));
    #[k::requires(k::is!(Operand, one))]
    lower_ope_one:  one => OpQueueCtor::Cons(one, OpQueueCtor::Nil());
}

#[k::function(total, internal)]
pub fn LowerVarList(vs: Term<VarList>) -> Term<StrList>;

k::equations! {
    for LowerVarList;
    use VarListSyntax::*;

    lower_vl_empty: Empty() => StrListCtor::Nil();
    lower_vl_ne:    NonEmpty(es) => LowerVarElems(es);
}

#[k::function(total, assumed = "VarElems is VarStr or Cons", internal)]
pub fn LowerVarElems(es: Term<VarElems>) -> Term<StrList>;

k::equations! {
    for LowerVarElems;

    lower_ve_cons: VarElemsSeq::Cons(h, t) => StrListCtor::Cons(DecodeVar(h), LowerVarElems(t));
    #[k::requires(k::is!(crate::lexical::VarStr, one))]
    lower_ve_one:  one => StrListCtor::Cons(DecodeVar(one), StrListCtor::Nil());
}

#[k::function(total, internal)]
pub fn DecodeHexImmList(hs: Term<HexImmList>) -> Term<IntsOrErr>;

k::equations! {
    for DecodeHexImmList;
    use HexImmListSyntax::*;

    decode_hl_empty: Empty() => IntsOrErrCtor::OkInts(IntListCtor::Nil());
    decode_hl_ne:    NonEmpty(es) => DecodeHexImmElems(es);
}

#[k::function(total, assumed = "HexImmElems is HexImmStr or Cons", internal)]
pub fn DecodeHexImmElems(es: Term<HexImmElems>) -> Term<IntsOrErr>;

k::equations! {
    for DecodeHexImmElems;

    decode_he_cons: HexImmElemsSeq::Cons(h, t) => CombineDecodedHex(DecodeHexImm(h), DecodeHexImmElems(t));
    #[k::requires(k::is!(crate::lexical::HexImmStr, one))]
    decode_he_one:  one => CombineDecodedHex(DecodeHexImm(one), IntsOrErrCtor::OkInts(IntListCtor::Nil()));
}

#[k::function(total, internal)]
pub fn CombineDecodedHex(val: Term<Int>, rest: Term<IntsOrErr>) -> Term<IntsOrErr>;

k::equations! {
    for CombineDecodedHex;
    use IntsOrErrCtor::*;

    #[k::requires(val < 0)]
    comb_hex_bad:  (val, _) => ErrInts("out of range for field element");

    #[k::requires(val >= 0)]
    comb_hex_ok:   (val, OkInts(xs)) => OkInts(IntListCtor::Cons(val, xs));

    #[k::requires(val >= 0)]
    comb_hex_err:  (val, ErrInts(msg)) => ErrInts(msg);
}

/// Check bit `bit_idx` in an integer bitmask (`(mask / 2^bit_idx) mod 2 != 0`).
#[k::function(total, assumed = "bit_val is always a positive power of two", internal)]
pub fn HasBit(mask: Term<Int>, bit_val: Term<Int>) -> Term<Bool> {
    int::rem_euclid(int::div_euclid(mask, bit_val), 2) != 0
}
