//! Generic environments, type declaration environments, standard library type constructors,
//! and fuel-bounded type resolution (`ResolveType`, `BindGenericArgs`) for M2.2.

use k::builtin::string::String;
use k::builtin::{Bool, Int};
use k::{KResult, Term};

use crate::semantics::values::{
    AllValueTypes, CFieldTyList, CFieldTyListCtor, CNameList, CNameListCtor, CType, CTypeCtor,
    CTypeList, CTypeListCtor, FieldTyHasName, FieldTyListOrErr, FieldTyListOrErrCtor, IdToStr,
    IntOrErr, IntOrErrCtor, IsValueType, MaxUintVal, NameInList, ParseNat, ParseStrUnquoted, Pow2,
    TypeListOrErr, TypeListOrErrCtor, TypeOrErr, TypeOrErrCtor,
};
use crate::syntax::decls::{
    EnumVariantElems, StructBody, StructFieldCommaList, StructFieldDecl, StructFieldSemiList,
};
use crate::syntax::types::{
    CompactType, CompactTypeElems, GenericArg, GenericArgElems, GenericArgList, GenericParam,
    GenericParamElems, GenericParamList, TSize,
};

k::sorts! {
    GParamList: KResult;
    GParamListOrErr: KResult;
    GenericEnv: KResult;
    GenericEnvOrErr: KResult;
    OptInt: KResult;
    OptCType: KResult;

    TypeDeclEnv: KResult;
    OptTypeDecl: KResult;
}

#[k::constructors(sort = GParamList, result = k::KResult, internal)]
pub enum GParamListCtor {
    #[k::syntax("#gpNil")]
    GpNil(),
    #[k::syntax("#gpNat ( {name} , {tail} )")]
    GpNat { name: String, tail: GParamList },
    #[k::syntax("#gpTy ( {name} , {tail} )")]
    GpTy { name: String, tail: GParamList },
}

#[k::constructors(sort = GParamListOrErr, result = k::KResult, internal)]
pub enum GParamListOrErrCtor {
    #[k::syntax("#okGp ( {gps} )")]
    OkGp { gps: GParamList },
    #[k::syntax("#errGp ( {msg} )")]
    ErrGp { msg: String },
}

#[k::constructors(sort = GenericEnv, result = k::KResult, internal)]
pub enum GenericEnvCtor {
    #[k::syntax("#genvNil")]
    GEnvNil(),
    #[k::syntax("#genvNat ( {name} , {val} , {tail} )")]
    GEnvNat { name: String, val: Int, tail: GenericEnv },
    #[k::syntax("#genvTy ( {name} , {ty} , {tail} )")]
    GEnvTy { name: String, ty: CType, tail: GenericEnv },
}

#[k::constructors(sort = GenericEnvOrErr, result = k::KResult, internal)]
pub enum GenericEnvOrErrCtor {
    #[k::syntax("#okGEnv ( {env} )")]
    OkGEnv { env: GenericEnv },
    #[k::syntax("#errGEnv ( {msg} )")]
    ErrGEnv { msg: String },
}

#[k::constructors(sort = OptInt, result = k::KResult, internal)]
pub enum OptIntCtor {
    #[k::syntax("#noInt")]
    NoInt(),
    #[k::syntax("#someInt ( {val} )")]
    SomeInt { val: Int },
}

#[k::constructors(sort = OptCType, result = k::KResult, internal)]
pub enum OptCTypeCtor {
    #[k::syntax("#noCTy")]
    NoCTy(),
    #[k::syntax("#someCTy ( {ty} )")]
    SomeCTy { ty: CType },
}

#[k::constructors(sort = TypeDeclEnv, result = k::KResult, internal)]
pub enum TypeDeclEnvCtor {
    #[k::syntax("#tdNil")]
    TdNil(),
    #[k::syntax("#tdStruct ( {name} , {canon} , {exported} , {gparams} , {body} , {cap_genv} , {tail} )")]
    TdStruct {
        name: String,
        canon: String,
        exported: Bool,
        gparams: GParamList,
        body: StructBody,
        cap_genv: GenericEnv,
        tail: TypeDeclEnv,
    },
    #[k::syntax("#tdEnum ( {name} , {canon} , {exported} , {variants} , {tail} )")]
    TdEnum {
        name: String,
        canon: String,
        exported: Bool,
        variants: CNameList,
        tail: TypeDeclEnv,
    },
    #[k::syntax("#tdAlias ( {name} , {exported} , {gparams} , {rhs} , {cap_genv} , {tail} )")]
    TdAlias {
        name: String,
        exported: Bool,
        gparams: GParamList,
        rhs: CompactType,
        cap_genv: GenericEnv,
        tail: TypeDeclEnv,
    },
    #[k::syntax("#tdNewType ( {name} , {canon} , {exported} , {gparams} , {rhs} , {cap_genv} , {tail} )")]
    TdNewType {
        name: String,
        canon: String,
        exported: Bool,
        gparams: GParamList,
        rhs: CompactType,
        cap_genv: GenericEnv,
        tail: TypeDeclEnv,
    },
}

#[k::constructors(sort = OptTypeDecl, result = k::KResult, internal)]
pub enum OptTypeDeclCtor {
    #[k::syntax("#noTd")]
    NoTd(),
    #[k::syntax("#someStructTd ( {name} , {exported} , {gparams} , {body} , {cap_genv} )")]
    SomeStructTd {
        name: String,
        exported: Bool,
        gparams: GParamList,
        body: StructBody,
        cap_genv: GenericEnv,
    },
    #[k::syntax("#someEnumTd ( {name} , {exported} , {variants} )")]
    SomeEnumTd {
        name: String,
        exported: Bool,
        variants: CNameList,
    },
    #[k::syntax("#someAliasTd ( {name} , {exported} , {gparams} , {rhs} , {cap_genv} )")]
    SomeAliasTd {
        name: String,
        exported: Bool,
        gparams: GParamList,
        rhs: CompactType,
        cap_genv: GenericEnv,
    },
    #[k::syntax("#someNewTypeTd ( {name} , {exported} , {gparams} , {rhs} , {cap_genv} )")]
    SomeNewTypeTd {
        name: String,
        exported: Bool,
        gparams: GParamList,
        rhs: CompactType,
        cap_genv: GenericEnv,
    },
}

// ============================================================================
// Standard library types (active when `import CompactStandardLibrary;` is used)
// ============================================================================

#[k::function(total, internal)]
pub fn StdlibMaybeType(inner: Term<CType>) -> Term<CType> {
    CTypeCtor::TStruct(
        "Maybe",
        CFieldTyListCtor::FtCons(
            "is_some",
            CTypeCtor::TBool(),
            CFieldTyListCtor::FtCons("value", inner, CFieldTyListCtor::FtNil()),
        ),
    )
}

#[k::function(total, internal)]
pub fn StdlibEitherType(left: Term<CType>, right: Term<CType>) -> Term<CType> {
    CTypeCtor::TStruct(
        "Either",
        CFieldTyListCtor::FtCons(
            "is_left",
            CTypeCtor::TBool(),
            CFieldTyListCtor::FtCons(
                "left",
                left,
                CFieldTyListCtor::FtCons("right", right, CFieldTyListCtor::FtNil()),
            ),
        ),
    )
}

#[k::function(total, internal)]
pub fn StdlibMerkleDigestType() -> Term<CType> {
    CTypeCtor::TStruct(
        "MerkleTreeDigest",
        CFieldTyListCtor::FtCons("field", CTypeCtor::TField(), CFieldTyListCtor::FtNil()),
    )
}

#[k::function(total, internal)]
pub fn StdlibMerklePathEntryType() -> Term<CType> {
    CTypeCtor::TStruct(
        "MerkleTreePathEntry",
        CFieldTyListCtor::FtCons(
            "sibling",
            StdlibMerkleDigestType(),
            CFieldTyListCtor::FtCons("goes_left", CTypeCtor::TBool(), CFieldTyListCtor::FtNil()),
        ),
    )
}

#[k::function(total, internal)]
pub fn StdlibMerklePathType(depth: Term<Int>, leaf: Term<CType>) -> Term<CType> {
    CTypeCtor::TStruct(
        "MerkleTreePath",
        CFieldTyListCtor::FtCons(
            "leaf",
            leaf,
            CFieldTyListCtor::FtCons(
                "path",
                CTypeCtor::TVector(depth, StdlibMerklePathEntryType()),
                CFieldTyListCtor::FtNil(),
            ),
        ),
    )
}

#[k::function(total, internal)]
pub fn StdlibContractAddressType() -> Term<CType> {
    CTypeCtor::TStruct(
        "ContractAddress",
        CFieldTyListCtor::FtCons("bytes", CTypeCtor::TBytes(32), CFieldTyListCtor::FtNil()),
    )
}

#[k::function(total, internal)]
pub fn StdlibUserAddressType() -> Term<CType> {
    CTypeCtor::TStruct(
        "UserAddress",
        CFieldTyListCtor::FtCons("bytes", CTypeCtor::TBytes(32), CFieldTyListCtor::FtNil()),
    )
}

#[k::function(total, internal)]
pub fn StdlibZswapCoinPublicKeyType() -> Term<CType> {
    CTypeCtor::TStruct(
        "ZswapCoinPublicKey",
        CFieldTyListCtor::FtCons("bytes", CTypeCtor::TBytes(32), CFieldTyListCtor::FtNil()),
    )
}

#[k::function(total, internal)]
pub fn StdlibPublicAddressType() -> Term<CType> {
    StdlibEitherType(StdlibContractAddressType(), StdlibUserAddressType())
}

#[k::function(total, internal)]
pub fn StdlibTokenType() -> Term<CType> {
    StdlibEitherType(CTypeCtor::TBytes(32), CTypeCtor::TBytes(32))
}

#[k::function(total, internal)]
pub fn StdlibShieldedCoinType() -> Term<CType> {
    CTypeCtor::TStruct(
        "ShieldedCoinInfo",
        CFieldTyListCtor::FtCons(
            "nonce",
            CTypeCtor::TBytes(32),
            CFieldTyListCtor::FtCons(
                "color",
                CTypeCtor::TBytes(32),
                CFieldTyListCtor::FtCons(
                    "value",
                    CTypeCtor::TUint(Pow2(128) - 1),
                    CFieldTyListCtor::FtNil(),
                ),
            ),
        ),
    )
}

#[k::function(total, internal)]
pub fn StdlibQualifiedCoinType() -> Term<CType> {
    CTypeCtor::TStruct(
        "QualifiedShieldedCoinInfo",
        CFieldTyListCtor::FtCons(
            "nonce",
            CTypeCtor::TBytes(32),
            CFieldTyListCtor::FtCons(
                "color",
                CTypeCtor::TBytes(32),
                CFieldTyListCtor::FtCons(
                    "value",
                    CTypeCtor::TUint(Pow2(128) - 1),
                    CFieldTyListCtor::FtCons(
                        "mt_index",
                        CTypeCtor::TUint(Pow2(64) - 1),
                        CFieldTyListCtor::FtNil(),
                    ),
                ),
            ),
        ),
    )
}

// ============================================================================
// Generic parameter conversion & GenericEnv lookups
// ============================================================================

#[k::function(total, internal)]
pub fn GParamHasName(name: Term<String>, gps: Term<GParamList>) -> Term<Bool>;

k::equations! {
    for GParamHasName;
    use GParamListCtor::*;
    gphn_nil: (_, GpNil()) => false;
    gphn_nat: (n, GpNat(k, t)) => GParamHasNameStep(n, k, t);
    gphn_ty: (n, GpTy(k, t)) => GParamHasNameStep(n, k, t);
}

#[k::function(total, internal)]
pub fn GParamHasNameStep(n: Term<String>, k: Term<String>, t: Term<GParamList>) -> Term<Bool> {
    if n.eq::<String>(k) {
        true
    } else {
        GParamHasName(n, t)
    }
}

#[k::function(total, internal)]
pub fn GParamIsEmpty(gps: Term<GParamList>) -> Term<Bool>;

k::equations! {
    for GParamIsEmpty;
    use GParamListCtor::*;
    gpie_nil: GpNil() => true;
    #[k::equation(owise)]
    gpie_other: _ => false;
}

#[k::function(total, internal)]
pub fn ConvertGParamList(gpl: Term<GenericParamList>) -> Term<GParamListOrErr>;

k::equations! {
    for ConvertGParamList;
    use crate::syntax::types::GenericParamListSyntax::*;
    cgpl_go: GParams(es) => ConvertGParamElems(es);
}

#[k::function(total, internal)]
pub fn ConvertGParamElems(es: Term<GenericParamElems>) -> Term<GParamListOrErr>;

k::equations! {
    for ConvertGParamElems;
    use crate::syntax::types::GenericParamElemsSyntax::*;
    use GParamListCtor::*;
    use GParamListOrErrCtor::*;
    cgpe_cons: Cons(h, t) => ConsGParam(h, ConvertGParamElems(t));
    #[k::equation(owise)]
    cgpe_single: p => ConsGParam(p, OkGp(GpNil()));
}

#[k::function(total, internal)]
pub fn ConsGParam(p: Term<GenericParam>, rest: Term<GParamListOrErr>) -> Term<GParamListOrErr>;

k::equations! {
    for ConsGParam;
    use crate::syntax::types::GenericParamSyntax::*;
    use GParamListOrErrCtor::*;
    cgp_err: (_, ErrGp(msg)) => ErrGp(msg);
    cgp_nat: (GpNat(id), OkGp(tail)) => ConsGParamNatCheck(IdToStr(id), tail);
    cgp_ty: (GpType(id), OkGp(tail)) => ConsGParamTyCheck(IdToStr(id), tail);
}

#[k::function(total, internal)]
pub fn ConsGParamNatCheck(name: Term<String>, tail: Term<GParamList>) -> Term<GParamListOrErr> {
    if GParamHasName(name, tail) {
        GParamListOrErrCtor::ErrGp("duplicate generic parameter name")
    } else {
        GParamListOrErrCtor::OkGp(GParamListCtor::GpNat(name, tail))
    }
}

#[k::function(total, internal)]
pub fn ConsGParamTyCheck(name: Term<String>, tail: Term<GParamList>) -> Term<GParamListOrErr> {
    if GParamHasName(name, tail) {
        GParamListOrErrCtor::ErrGp("duplicate generic parameter name")
    } else {
        GParamListOrErrCtor::OkGp(GParamListCtor::GpTy(name, tail))
    }
}

#[k::function(total, internal)]
pub fn LookupGEnvNat(name: Term<String>, env: Term<GenericEnv>) -> Term<OptInt>;

k::equations! {
    for LookupGEnvNat;
    use GenericEnvCtor::*;
    use OptIntCtor::*;
    lgn_nil: (_, GEnvNil()) => NoInt();
    lgn_nat: (n, GEnvNat(k, v, t)) => LookupGEnvNatStep(n, k, v, t);
    lgn_ty: (n, GEnvTy(_, _, t)) => LookupGEnvNat(n, t);
}

#[k::function(total, internal)]
pub fn LookupGEnvNatStep(
    n: Term<String>,
    k: Term<String>,
    v: Term<Int>,
    t: Term<GenericEnv>,
) -> Term<OptInt> {
    if n.eq::<String>(k) {
        OptIntCtor::SomeInt(v)
    } else {
        LookupGEnvNat(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupGEnvTy(name: Term<String>, env: Term<GenericEnv>) -> Term<OptCType>;

k::equations! {
    for LookupGEnvTy;
    use GenericEnvCtor::*;
    use OptCTypeCtor::*;
    lgt_nil: (_, GEnvNil()) => NoCTy();
    lgt_nat: (n, GEnvNat(_, _, t)) => LookupGEnvTy(n, t);
    lgt_ty: (n, GEnvTy(k, ty, t)) => LookupGEnvTyStep(n, k, ty, t);
}

#[k::function(total, internal)]
pub fn LookupGEnvTyStep(
    n: Term<String>,
    k: Term<String>,
    ty: Term<CType>,
    t: Term<GenericEnv>,
) -> Term<OptCType> {
    if n.eq::<String>(k) {
        OptCTypeCtor::SomeCTy(ty)
    } else {
        LookupGEnvTy(n, t)
    }
}

// ============================================================================
// TypeDeclEnv lookup & helpers
// ============================================================================

#[k::function(total, internal)]
pub fn LookupTypeDecl(name: Term<String>, env: Term<TypeDeclEnv>) -> Term<OptTypeDecl>;

k::equations! {
    for LookupTypeDecl;
    use TypeDeclEnvCtor::*;
    use OptTypeDeclCtor::*;
    ltd_nil: (_, TdNil()) => NoTd();
    ltd_struct: (n, TdStruct(k, canon, e, gps, b, cg, t)) =>
        LookupTdStructStep(n, k, canon, e, gps, b, cg, t);
    ltd_enum: (n, TdEnum(k, canon, e, vs, t)) => LookupTdEnumStep(n, k, canon, e, vs, t);
    ltd_alias: (n, TdAlias(k, e, gps, rhs, cg, t)) => LookupTdAliasStep(n, k, e, gps, rhs, cg, t);
    ltd_newtype: (n, TdNewType(k, canon, e, gps, rhs, cg, t)) =>
        LookupTdNewTypeStep(n, k, canon, e, gps, rhs, cg, t);
}

#[k::function(total, internal)]
pub fn LookupTdStructStep(
    n: Term<String>,
    k: Term<String>,
    canon: Term<String>,
    e: Term<Bool>,
    gps: Term<GParamList>,
    b: Term<StructBody>,
    cg: Term<GenericEnv>,
    t: Term<TypeDeclEnv>,
) -> Term<OptTypeDecl> {
    if n.eq::<String>(k) {
        OptTypeDeclCtor::SomeStructTd(canon, e, gps, b, cg)
    } else {
        LookupTypeDecl(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupTdEnumStep(
    n: Term<String>,
    k: Term<String>,
    canon: Term<String>,
    e: Term<Bool>,
    vs: Term<CNameList>,
    t: Term<TypeDeclEnv>,
) -> Term<OptTypeDecl> {
    if n.eq::<String>(k) {
        OptTypeDeclCtor::SomeEnumTd(canon, e, vs)
    } else {
        LookupTypeDecl(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupTdAliasStep(
    n: Term<String>,
    k: Term<String>,
    e: Term<Bool>,
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    t: Term<TypeDeclEnv>,
) -> Term<OptTypeDecl> {
    if n.eq::<String>(k) {
        OptTypeDeclCtor::SomeAliasTd(k, e, gps, rhs, cg)
    } else {
        LookupTypeDecl(n, t)
    }
}

#[k::function(total, internal)]
pub fn LookupTdNewTypeStep(
    n: Term<String>,
    k: Term<String>,
    canon: Term<String>,
    e: Term<Bool>,
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    t: Term<TypeDeclEnv>,
) -> Term<OptTypeDecl> {
    if n.eq::<String>(k) {
        OptTypeDeclCtor::SomeNewTypeTd(canon, e, gps, rhs, cg)
    } else {
        LookupTypeDecl(n, t)
    }
}

#[k::function(total, internal)]
pub fn IsOptTypeDeclSome(o: Term<OptTypeDecl>) -> Term<Bool>;

k::equations! {
    for IsOptTypeDeclSome;
    use OptTypeDeclCtor::*;
    iotds_no: NoTd() => false;
    #[k::equation(owise)]
    iotds_yes: _ => true;
}

#[k::function(total, internal)]
pub fn ConvertEnumVariants(es: Term<EnumVariantElems>) -> Term<CNameList>;

k::equations! {
    for ConvertEnumVariants;
    use crate::syntax::decls::EnumVariantElemsSyntax::*;
    use CNameListCtor::*;
    cev_single: EvSingle(id) => NmCons(IdToStr(id), NmNil());
    cev_trail: EvTrailing(id) => NmCons(IdToStr(id), NmNil());
    cev_cons: EvCons(id, t) => NmCons(IdToStr(id), ConvertEnumVariants(t));
}

// ============================================================================
// TSize & GenericArg resolution
// ============================================================================

#[k::function(total, internal)]
pub fn ResolveTSize(sz: Term<TSize>, genv: Term<GenericEnv>) -> Term<IntOrErr>;

k::equations! {
    for ResolveTSize;
    use crate::syntax::types::TSizeSyntax::*;
    use IntOrErrCtor::*;
    rts_nat: (SzNat(n), _) => OkInt(ParseNat(n));
    rts_id: (SzId(id), genv) => ResolveTSizeLookup(LookupGEnvNat(IdToStr(id), genv));
}

#[k::function(total, internal)]
pub fn ResolveTSizeLookup(res: Term<OptInt>) -> Term<IntOrErr>;

k::equations! {
    for ResolveTSizeLookup;
    use OptIntCtor::*;
    use IntOrErrCtor::*;
    rtsl_none: NoInt() => ErrInt("unknown generic size parameter");
    rtsl_some: SomeInt(v) => OkInt(v);
}

#[k::function(total, internal)]
pub fn ResolveGenericArgAsNat(arg: Term<GenericArg>, genv: Term<GenericEnv>) -> Term<IntOrErr>;

k::equations! {
    for ResolveGenericArgAsNat;
    use crate::syntax::types::GenericArgSyntax::*;
    use crate::syntax::types::CompactTypeSyntax::*;
    use IntOrErrCtor::*;
    rgan_nat: (GaNat(n), _) => OkInt(ParseNat(n));
    rgan_id: (GaType(TyNamed(id)), genv) => ResolveTSizeLookup(LookupGEnvNat(IdToStr(id), genv));
    #[k::equation(owise)]
    rgan_err: (_, _) => ErrInt("expected numeric size generic argument");
}

#[k::function(total, internal)]
pub fn BindGenericArgs(
    gps: Term<GParamList>,
    gargs: Term<GenericArgList>,
    caller_genv: Term<GenericEnv>,
    base_genv: Term<GenericEnv>,
    tdecls: Term<TypeDeclEnv>,
    stdlib_on: Term<Bool>,
    fuel: Term<Int>,
) -> Term<GenericEnvOrErr>;

k::equations! {
    for BindGenericArgs;
    use crate::syntax::types::GenericArgListSyntax::*;
    bga_go: (gps, GArgs(es), cg, bg, td, std, fuel) =>
        BindGenericArgElems(gps, es, cg, bg, td, std, fuel);
}

#[k::function(total, internal)]
pub fn BindGenericArgElems(
    gps: Term<GParamList>,
    es: Term<GenericArgElems>,
    cg: Term<GenericEnv>,
    bg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<GenericEnvOrErr>;

k::equations! {
    for BindGenericArgElems;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use GParamListCtor::*;
    use GenericEnvOrErrCtor::*;

    bgae_nat_cons: (GpNat(pn, pt), Cons(h, rest), cg, bg, td, std, fuel) =>
        BindNatThen(
            pn,
            ResolveGenericArgAsNat(h, cg),
            pt,
            rest,
            cg,
            bg,
            td,
            std,
            fuel,
        );
    bgae_ty_cons: (GpTy(pn, pt), Cons(h, rest), cg, bg, td, std, fuel) =>
        BindTyThen(
            pn,
            ResolveGenericArgAsValueType(h, cg, td, std, fuel),
            pt,
            rest,
            cg,
            bg,
            td,
            std,
            fuel,
        );
    bgae_nil_cons: (GpNil(), Cons(_, _), _, _, _, _, _) =>
        ErrGEnv("too many generic arguments");
    #[k::equation(owise)]
    bgae_single: (gps, arg, cg, bg, td, std, fuel) =>
        BindGenericArgLast(gps, arg, cg, bg, td, std, fuel);
}

#[k::function(total, internal)]
pub fn BindGenericArgLast(
    gps: Term<GParamList>,
    arg: Term<GenericArg>,
    cg: Term<GenericEnv>,
    bg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<GenericEnvOrErr>;

k::equations! {
    for BindGenericArgLast;
    use GParamListCtor::*;
    use GenericEnvOrErrCtor::*;

    bgal_nat: (GpNat(pn, GpNil()), arg, cg, bg, _, _, _) =>
        FinishBindNat(pn, ResolveGenericArgAsNat(arg, cg), bg);
    bgal_ty: (GpTy(pn, GpNil()), arg, cg, bg, td, std, fuel) =>
        FinishBindTy(pn, ResolveGenericArgAsValueType(arg, cg, td, std, fuel), bg);
    #[k::equation(owise)]
    bgal_err: (_, _, _, _, _, _, _) => ErrGEnv("generic argument count mismatch");
}

#[k::function(total, internal)]
pub fn ResolveGenericArgAsValueType(
    arg: Term<GenericArg>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveGenericArgAsValueType;
    use crate::syntax::types::GenericArgSyntax::*;
    use TypeOrErrCtor::*;
    rgavt_nat: (GaNat(_), _, _, _, _) => ErrTy("expected type argument, found numeric size");
    rgavt_ty: (GaType(ty), genv, td, std, fuel) => ResolveValueTypeIn(ty, genv, td, std, fuel);
}

#[k::function(total, internal)]
pub fn BindNatThen(
    pn: Term<String>,
    val: Term<IntOrErr>,
    pt: Term<GParamList>,
    rest: Term<GenericArgElems>,
    cg: Term<GenericEnv>,
    bg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<GenericEnvOrErr>;

k::equations! {
    for BindNatThen;
    use IntOrErrCtor::*;
    use GenericEnvCtor::*;
    use GenericEnvOrErrCtor::*;
    bnt_err: (_, ErrInt(msg), _, _, _, _, _, _, _) => ErrGEnv(msg);
    bnt_ok: (pn, OkInt(v), pt, rest, cg, bg, td, std, fuel) =>
        BindGenericArgElems(pt, rest, cg, GEnvNat(pn, v, bg), td, std, fuel);
}

#[k::function(total, internal)]
pub fn BindTyThen(
    pn: Term<String>,
    ty: Term<TypeOrErr>,
    pt: Term<GParamList>,
    rest: Term<GenericArgElems>,
    cg: Term<GenericEnv>,
    bg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<GenericEnvOrErr>;

k::equations! {
    for BindTyThen;
    use TypeOrErrCtor::*;
    use GenericEnvCtor::*;
    use GenericEnvOrErrCtor::*;
    btt_err: (_, ErrTy(msg), _, _, _, _, _, _, _) => ErrGEnv(msg);
    btt_ok: (pn, OkTy(t), pt, rest, cg, bg, td, std, fuel) =>
        BindGenericArgElems(pt, rest, cg, GEnvTy(pn, t, bg), td, std, fuel);
}

#[k::function(total, internal)]
pub fn FinishBindNat(
    pn: Term<String>,
    val: Term<IntOrErr>,
    bg: Term<GenericEnv>,
) -> Term<GenericEnvOrErr>;

k::equations! {
    for FinishBindNat;
    use IntOrErrCtor::*;
    use GenericEnvCtor::*;
    use GenericEnvOrErrCtor::*;
    fbn_err: (_, ErrInt(msg), _) => ErrGEnv(msg);
    fbn_ok: (pn, OkInt(v), bg) => OkGEnv(GEnvNat(pn, v, bg));
}

#[k::function(total, internal)]
pub fn FinishBindTy(
    pn: Term<String>,
    ty: Term<TypeOrErr>,
    bg: Term<GenericEnv>,
) -> Term<GenericEnvOrErr>;

k::equations! {
    for FinishBindTy;
    use TypeOrErrCtor::*;
    use GenericEnvCtor::*;
    use GenericEnvOrErrCtor::*;
    fbt_err: (_, ErrTy(msg), _) => ErrGEnv(msg);
    fbt_ok: (pn, OkTy(t), bg) => OkGEnv(GEnvTy(pn, t, bg));
}

// ============================================================================
// Type resolution (`CompactType` -> `TypeOrErr`)
// ============================================================================

#[k::function(total, internal)]
pub fn ResolveType(
    ty: Term<CompactType>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<TypeOrErr> {
    ResolveTypeIn(ty, genv, td, std, 32)
}

#[k::function(total, internal)]
pub fn ResolveValueType(
    ty: Term<CompactType>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
) -> Term<TypeOrErr> {
    ResolveValueTypeIn(ty, genv, td, std, 32)
}

#[k::function(total, internal)]
pub fn ResolveValueTypeIn(
    ty: Term<CompactType>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    CheckValueTypeRes(ResolveTypeIn(ty, genv, td, std, fuel))
}

#[k::function(total, internal)]
pub fn CheckValueTypeRes(res: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for CheckValueTypeRes;
    use TypeOrErrCtor::*;
    cvtr_err: ErrTy(msg) => ErrTy(msg);
    cvtr_ok: OkTy(t) => CheckValueTypeOk(t);
}

#[k::function(total, internal)]
pub fn CheckValueTypeOk(t: Term<CType>) -> Term<TypeOrErr> {
    if IsValueType(t) {
        TypeOrErrCtor::OkTy(t)
    } else {
        TypeOrErrCtor::ErrTy("ledger ADT type is not allowed in value position")
    }
}

#[k::function(total, internal)]
pub fn ResolveTypeIn(
    ty: Term<CompactType>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    if fuel <= 0 {
        TypeOrErrCtor::ErrTy("cyclic type definition")
    } else {
        ResolveTypeDispatch(ty, genv, td, std, fuel - 1)
    }
}

#[k::function(total, internal)]
pub fn ResolveTypeDispatch(
    ty: Term<CompactType>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveTypeDispatch;
    use crate::syntax::types::CompactTypeSyntax::*;
    use CTypeCtor::*;
    use TypeOrErrCtor::*;

    rt_field: (TyField(), _, _, _, _) => OkTy(TField());
    rt_bool: (TyBool(), _, _, _, _) => OkTy(TBool());
    rt_uint_bits: (TyUintBits(b), genv, _, _, _) => ResolveUintBitsRes(ResolveTSize(b, genv));
    rt_uint_range: (TyUintRange(lo, hi), genv, _, _, _) =>
        ResolveUintRangeRes(ResolveTSize(lo, genv), ResolveTSize(hi, genv));
    rt_bytes: (TyBytes(len), genv, _, _, _) => ResolveBytesLenRes(ResolveTSize(len, genv));
    rt_opaque: (TyOpaque(s), _, _, _, _) => OkTy(TOpaque(ParseStrUnquoted(s)));
    rt_vec: (TyVector(len, elem), genv, td, std, fuel) =>
        ResolveVectorTypeRes(ResolveTSize(len, genv), ResolveTypeIn(elem, genv, td, std, fuel));
    rt_unit: (TyUnit(), _, _, _, _) => OkTy(TTuple(CTypeListCtor::TyNil()));
    rt_tuple: (TyTuple(elems), genv, td, std, fuel) =>
        WrapTupleType(ResolveTypeElemsIn(elems, genv, td, std, fuel));
    rt_named: (TyNamed(id), genv, td, std, fuel) =>
        ResolveNamedType(IdToStr(id), genv, td, std, fuel);
    rt_app: (TyApp(id, gargs), genv, td, std, fuel) =>
        ResolveAppType(IdToStr(id), gargs, genv, td, std, fuel);
}

#[k::function(total, internal)]
pub fn ResolveUintBitsRes(res: Term<IntOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for ResolveUintBitsRes;
    use IntOrErrCtor::*;
    use TypeOrErrCtor::*;
    rubr_err: ErrInt(msg) => ErrTy(msg);
    rubr_ok: OkInt(bits) => ResolveUintBits(bits);
}

#[k::function(total, internal)]
pub fn ResolveUintBits(bits: Term<Int>) -> Term<TypeOrErr> {
    if bits < 0 || bits > 248 {
        TypeOrErrCtor::ErrTy("Uint bit width exceeds maximum 248")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TUint(Pow2(bits) - 1))
    }
}

#[k::function(total, internal)]
pub fn ResolveUintRangeRes(lo: Term<IntOrErr>, hi: Term<IntOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for ResolveUintRangeRes;
    use IntOrErrCtor::*;
    use TypeOrErrCtor::*;
    rurr_el: (ErrInt(msg), _) => ErrTy(msg);
    rurr_eh: (OkInt(_), ErrInt(msg)) => ErrTy(msg);
    rurr_ok: (OkInt(lo), OkInt(hi)) => ResolveUintRange(lo, hi);
}

#[k::function(total, internal)]
pub fn ResolveUintRange(lo: Term<Int>, hi: Term<Int>) -> Term<TypeOrErr> {
    if lo != 0 {
        TypeOrErrCtor::ErrTy("Uint range lower bound must be 0")
    } else if hi <= 0 {
        TypeOrErrCtor::ErrTy("Uint range upper bound must be at least 1")
    } else if (hi - 1) > MaxUintVal() {
        TypeOrErrCtor::ErrTy("Uint range exceeds maximum 248-bit width")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TUint(hi - 1))
    }
}

#[k::function(total, internal)]
pub fn ResolveBytesLenRes(res: Term<IntOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for ResolveBytesLenRes;
    use IntOrErrCtor::*;
    use TypeOrErrCtor::*;
    rblr_err: ErrInt(msg) => ErrTy(msg);
    rblr_ok: OkInt(len) => ResolveBytesLen(len);
}

#[k::function(total, internal)]
pub fn ResolveBytesLen(len: Term<Int>) -> Term<TypeOrErr> {
    if len < 0 || len > 16777216 {
        TypeOrErrCtor::ErrTy("Bytes length out of range")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TBytes(len))
    }
}

#[k::function(total, internal)]
pub fn ResolveVectorTypeRes(len: Term<IntOrErr>, elem: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for ResolveVectorTypeRes;
    use IntOrErrCtor::*;
    use TypeOrErrCtor::*;
    rvtr_el: (ErrInt(msg), _) => ErrTy(msg);
    rvtr_et: (OkInt(_), ErrTy(msg)) => ErrTy(msg);
    rvtr_ok: (OkInt(len), OkTy(et)) => ResolveVectorTypeOk(len, et);
}

#[k::function(total, internal)]
pub fn ResolveVectorTypeOk(len: Term<Int>, et: Term<CType>) -> Term<TypeOrErr> {
    if len < 0 || len > 16777216 {
        TypeOrErrCtor::ErrTy("Vector length out of range")
    } else if !IsValueType(et) {
        TypeOrErrCtor::ErrTy("Vector element must be a value type")
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TVector(len, et))
    }
}

#[k::function(total, internal)]
pub fn ResolveTypeElemsIn(
    es: Term<CompactTypeElems>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeListOrErr>;

k::equations! {
    for ResolveTypeElemsIn;
    use crate::syntax::types::CompactTypeElemsSyntax::*;
    use CTypeListCtor::*;
    use TypeListOrErrCtor::*;

    rte_cons: (Cons(h, t), genv, td, std, fuel) =>
        ConsTypeOrErr(
            ResolveTypeIn(h, genv, td, std, fuel),
            ResolveTypeElemsIn(t, genv, td, std, fuel),
        );
    #[k::equation(owise)]
    rte_single: (ty, genv, td, std, fuel) =>
        ConsTypeOrErr(ResolveTypeIn(ty, genv, td, std, fuel), OkTyList(TyNil()));
}

#[k::function(total, internal)]
pub fn ConsTypeOrErr(h: Term<TypeOrErr>, t: Term<TypeListOrErr>) -> Term<TypeListOrErr>;

k::equations! {
    for ConsTypeOrErr;
    use TypeOrErrCtor::*;
    use TypeListOrErrCtor::*;
    use CTypeListCtor::*;

    ctoe_err_h: (ErrTy(msg), _) => ErrTyList(msg);
    ctoe_err_t: (OkTy(_), ErrTyList(msg)) => ErrTyList(msg);
    ctoe_ok: (OkTy(ht), OkTyList(tt)) => OkTyList(TyCons(ht, tt));
}

#[k::function(total, internal)]
pub fn WrapTupleType(res: Term<TypeListOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapTupleType;
    use TypeListOrErrCtor::*;
    use TypeOrErrCtor::*;
    wtt_err: ErrTyList(msg) => ErrTy(msg);
    wtt_ok: OkTyList(ts) => WrapTupleTypeOk(ts);
}

#[k::function(total, internal)]
pub fn WrapTupleTypeOk(ts: Term<CTypeList>) -> Term<TypeOrErr> {
    if AllValueTypes(ts) {
        TypeOrErrCtor::OkTy(CTypeCtor::TTuple(ts))
    } else {
        TypeOrErrCtor::ErrTy("Tuple element must be a value type")
    }
}

// ============================================================================
// Named & generic type resolution (builtins, ledger ADTs, stdlib, user decls)
// ============================================================================

#[k::function(total, internal)]
pub fn ResolveNamedType(
    name: Term<String>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    ResolveNamedTypeFromGEnv(name, LookupGEnvTy(name, genv), td, std, fuel)
}

#[k::function(total, internal)]
pub fn ResolveNamedTypeFromGEnv(
    name: Term<String>,
    found: Term<OptCType>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveNamedTypeFromGEnv;
    use OptCTypeCtor::*;
    use TypeOrErrCtor::*;
    rntg_some: (_, SomeCTy(t), _, _, _) => OkTy(t);
    rntg_none: (name, NoCTy(), td, std, fuel) => ResolveNamedTypeBuiltin(name, td, std, fuel);
}

#[k::function(total, internal)]
pub fn ResolveNamedTypeBuiltin(
    name: Term<String>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    if name.eq::<String>("Counter") {
        TypeOrErrCtor::OkTy(CTypeCtor::TCounter())
    } else if std && name.eq::<String>("MerkleTreeDigest") {
        TypeOrErrCtor::OkTy(StdlibMerkleDigestType())
    } else if std && name.eq::<String>("MerkleTreePathEntry") {
        TypeOrErrCtor::OkTy(StdlibMerklePathEntryType())
    } else if std && name.eq::<String>("ContractAddress") {
        TypeOrErrCtor::OkTy(StdlibContractAddressType())
    } else if std && name.eq::<String>("UserAddress") {
        TypeOrErrCtor::OkTy(StdlibUserAddressType())
    } else if std && name.eq::<String>("ZswapCoinPublicKey") {
        TypeOrErrCtor::OkTy(StdlibZswapCoinPublicKeyType())
    } else if std && name.eq::<String>("PublicAddress") {
        TypeOrErrCtor::OkTy(StdlibPublicAddressType())
    } else if std && name.eq::<String>("ShieldedCoinInfo") {
        TypeOrErrCtor::OkTy(StdlibShieldedCoinType())
    } else if std && name.eq::<String>("QualifiedShieldedCoinInfo") {
        TypeOrErrCtor::OkTy(StdlibQualifiedCoinType())
    } else {
        ResolveNamedTypeDecl(LookupTypeDecl(name, td), td, std, fuel)
    }
}

#[k::function(total, internal)]
pub fn ResolveNamedTypeDecl(
    found: Term<OptTypeDecl>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveNamedTypeDecl;
    use OptTypeDeclCtor::*;
    use TypeOrErrCtor::*;
    use CTypeCtor::*;

    rntd_none: (NoTd(), _, _, _) => ErrTy("unknown type");
    rntd_enum: (SomeEnumTd(name, _, vs), _, _, _) => OkTy(TEnum(name, vs));
    rntd_struct: (SomeStructTd(name, _, gps, body, cg), td, std, fuel) =>
        ResolvePlainStructTd(name, gps, body, cg, td, std, fuel);
    rntd_alias: (SomeAliasTd(_, _, gps, rhs, cg), td, std, fuel) =>
        ResolvePlainAliasTd(gps, rhs, cg, td, std, fuel);
    rntd_newtype: (SomeNewTypeTd(name, _, gps, rhs, cg), td, std, fuel) =>
        ResolvePlainNewTypeTd(name, gps, rhs, cg, td, std, fuel);
}

#[k::function(total, internal)]
pub fn ResolvePlainStructTd(
    name: Term<String>,
    gps: Term<GParamList>,
    body: Term<StructBody>,
    cg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    if !GParamIsEmpty(gps) {
        TypeOrErrCtor::ErrTy("generic struct requires type arguments")
    } else {
        WrapStructType(name, ResolveStructBody(body, cg, td, std, fuel))
    }
}

#[k::function(total, internal)]
pub fn ResolvePlainAliasTd(
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    if !GParamIsEmpty(gps) {
        TypeOrErrCtor::ErrTy("generic type alias requires type arguments")
    } else {
        ResolveTypeIn(rhs, cg, td, std, fuel)
    }
}

#[k::function(total, internal)]
pub fn ResolvePlainNewTypeTd(
    name: Term<String>,
    gps: Term<GParamList>,
    rhs: Term<CompactType>,
    cg: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    if !GParamIsEmpty(gps) {
        TypeOrErrCtor::ErrTy("generic new type requires type arguments")
    } else {
        WrapNewType(name, ResolveValueTypeIn(rhs, cg, td, std, fuel))
    }
}

#[k::function(total, internal)]
pub fn WrapNewType(name: Term<String>, inner: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapNewType;
    use TypeOrErrCtor::*;
    use CTypeCtor::*;
    wnt_err: (_, ErrTy(msg)) => ErrTy(msg);
    wnt_ok: (name, OkTy(t)) => OkTy(TNewType(name, t));
}

#[k::function(total, internal)]
pub fn ResolveAppType(
    name: Term<String>,
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr> {
    if name.eq::<String>("Set") {
        ResolveAppSet(gargs, genv, td, std, fuel)
    } else if name.eq::<String>("List") {
        ResolveAppList(gargs, genv, td, std, fuel)
    } else if name.eq::<String>("Map") {
        ResolveAppMap(gargs, genv, td, std, fuel)
    } else if name.eq::<String>("MerkleTree") {
        ResolveAppMerkle(false, gargs, genv, td, std, fuel)
    } else if name.eq::<String>("HistoricMerkleTree") {
        ResolveAppMerkle(true, gargs, genv, td, std, fuel)
    } else if std && name.eq::<String>("Maybe") {
        ResolveAppMaybe(gargs, genv, td, std, fuel)
    } else if std && name.eq::<String>("Either") {
        ResolveAppEither(gargs, genv, td, std, fuel)
    } else if std && name.eq::<String>("MerkleTreePath") {
        ResolveAppMerklePath(gargs, genv, td, std, fuel)
    } else {
        ResolveAppUserType(LookupTypeDecl(name, td), gargs, genv, td, std, fuel)
    }
}

#[k::function(total, internal)]
pub fn ResolveAppSet(
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppSet;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ras_many: (GArgs(Cons(_, _)), _, _, _, _) => ErrTy("Set expects 1 type argument");
    #[k::equation(owise)]
    ras_one: (GArgs(a), genv, td, std, fuel) =>
        WrapSetType(ResolveGenericArgAsValueType(a, genv, td, std, fuel));
}

#[k::function(total, internal)]
pub fn WrapSetType(res: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapSetType;
    use TypeOrErrCtor::*;
    use CTypeCtor::*;
    wst_err: ErrTy(msg) => ErrTy(msg);
    wst_ok: OkTy(t) => OkTy(TSet(t));
}

#[k::function(total, internal)]
pub fn ResolveAppList(
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppList;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ral_many: (GArgs(Cons(_, _)), _, _, _, _) => ErrTy("List expects 1 type argument");
    #[k::equation(owise)]
    ral_one: (GArgs(a), genv, td, std, fuel) =>
        WrapListType(ResolveGenericArgAsValueType(a, genv, td, std, fuel));
}

#[k::function(total, internal)]
pub fn WrapListType(res: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapListType;
    use TypeOrErrCtor::*;
    use CTypeCtor::*;
    wlt_err: ErrTy(msg) => ErrTy(msg);
    wlt_ok: OkTy(t) => OkTy(TList(t));
}

#[k::function(total, internal)]
pub fn ResolveAppMap(
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppMap;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ram_cons: (GArgs(Cons(k, rest)), genv, td, std, fuel) =>
        ResolveAppMapTail(k, rest, genv, td, std, fuel);
    #[k::equation(owise)]
    ram_one: (_, _, _, _, _) => ErrTy("Map expects 2 type arguments");
}

#[k::function(total, internal)]
pub fn ResolveAppMapTail(
    k: Term<GenericArg>,
    rest: Term<GenericArgElems>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppMapTail;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ramt2_many: (_, Cons(_, _), _, _, _, _) => ErrTy("Map expects 2 type arguments");
    #[k::equation(owise)]
    ramt2_ok: (k, v, genv, td, std, fuel) =>
        WrapMapType(
            ResolveGenericArgAsValueType(k, genv, td, std, fuel),
            ResolveGenericArgAsMapValue(v, genv, td, std, fuel),
        );
}

#[k::function(total, internal)]
pub fn ResolveGenericArgAsMapValue(
    arg: Term<GenericArg>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveGenericArgAsMapValue;
    use crate::syntax::types::GenericArgSyntax::*;
    use TypeOrErrCtor::*;
    rgamv_nat: (GaNat(_), _, _, _, _) => ErrTy("Map value must be a type or ledger ADT");
    rgamv_ty: (GaType(ty), genv, td, std, fuel) => ResolveTypeIn(ty, genv, td, std, fuel);
}

#[k::function(total, internal)]
pub fn WrapMapType(k: Term<TypeOrErr>, v: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapMapType;
    use TypeOrErrCtor::*;
    use CTypeCtor::*;
    wmt_ek: (ErrTy(msg), _) => ErrTy(msg);
    wmt_ev: (OkTy(_), ErrTy(msg)) => ErrTy(msg);
    wmt_ok: (OkTy(kt), OkTy(vt)) => OkTy(TMap(kt, vt));
}

#[k::function(total, internal)]
pub fn ResolveAppMerkle(
    historic: Term<Bool>,
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppMerkle;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ramt_cons: (hist, GArgs(Cons(d, rest)), genv, td, std, fuel) =>
        ResolveAppMerkleTail(hist, d, rest, genv, td, std, fuel);
    #[k::equation(owise)]
    ramt_one: (_, _, _, _, _, _) => ErrTy("MerkleTree expects 2 arguments (depth, value type)");
}

#[k::function(total, internal)]
pub fn ResolveAppMerkleTail(
    hist: Term<Bool>,
    d: Term<GenericArg>,
    rest: Term<GenericArgElems>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppMerkleTail;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ramtt_many: (_, _, Cons(_, _), _, _, _, _) =>
        ErrTy("MerkleTree expects 2 arguments (depth, value type)");
    #[k::equation(owise)]
    ramtt_ok: (hist, d, v, genv, td, std, fuel) =>
        WrapMerkleType(
            hist,
            ResolveGenericArgAsNat(d, genv),
            ResolveGenericArgAsValueType(v, genv, td, std, fuel),
        );
}

#[k::function(total, internal)]
pub fn WrapMerkleType(
    hist: Term<Bool>,
    depth: Term<IntOrErr>,
    elem: Term<TypeOrErr>,
) -> Term<TypeOrErr>;

k::equations! {
    for WrapMerkleType;
    use IntOrErrCtor::*;
    use TypeOrErrCtor::*;
    wmt2_ed: (_, ErrInt(msg), _) => ErrTy(msg);
    wmt2_ee: (_, OkInt(_), ErrTy(msg)) => ErrTy(msg);
    wmt2_ok: (hist, OkInt(d), OkTy(et)) => WrapMerkleTypeCheck(hist, d, et);
}

#[k::function(total, internal)]
pub fn WrapMerkleTypeCheck(hist: Term<Bool>, d: Term<Int>, et: Term<CType>) -> Term<TypeOrErr> {
    if d < 2 || d > 32 {
        TypeOrErrCtor::ErrTy("MerkleTree depth must be between 2 and 32")
    } else if hist {
        TypeOrErrCtor::OkTy(CTypeCtor::THistoricMerkleTree(d, et))
    } else {
        TypeOrErrCtor::OkTy(CTypeCtor::TMerkleTree(d, et))
    }
}

#[k::function(total, internal)]
pub fn ResolveAppMaybe(
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppMaybe;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ramy_many: (GArgs(Cons(_, _)), _, _, _, _) => ErrTy("Maybe expects 1 type argument");
    #[k::equation(owise)]
    ramy_one: (GArgs(a), genv, td, std, fuel) =>
        WrapMaybeType(ResolveGenericArgAsValueType(a, genv, td, std, fuel));
}

#[k::function(total, internal)]
pub fn WrapMaybeType(res: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapMaybeType;
    use TypeOrErrCtor::*;
    wmay_err: ErrTy(msg) => ErrTy(msg);
    wmay_ok: OkTy(t) => OkTy(StdlibMaybeType(t));
}

#[k::function(total, internal)]
pub fn ResolveAppEither(
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppEither;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    raei_cons: (GArgs(Cons(a, rest)), genv, td, std, fuel) =>
        ResolveAppEitherTail(a, rest, genv, td, std, fuel);
    #[k::equation(owise)]
    raei_one: (_, _, _, _, _) => ErrTy("Either expects 2 type arguments");
}

#[k::function(total, internal)]
pub fn ResolveAppEitherTail(
    a: Term<GenericArg>,
    rest: Term<GenericArgElems>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppEitherTail;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    raeit_many: (_, Cons(_, _), _, _, _, _) => ErrTy("Either expects 2 type arguments");
    #[k::equation(owise)]
    raeit_ok: (a, b, genv, td, std, fuel) =>
        WrapEitherType(
            ResolveGenericArgAsValueType(a, genv, td, std, fuel),
            ResolveGenericArgAsValueType(b, genv, td, std, fuel),
        );
}

#[k::function(total, internal)]
pub fn WrapEitherType(a: Term<TypeOrErr>, b: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapEitherType;
    use TypeOrErrCtor::*;
    wei_ea: (ErrTy(msg), _) => ErrTy(msg);
    wei_eb: (OkTy(_), ErrTy(msg)) => ErrTy(msg);
    wei_ok: (OkTy(ta), OkTy(tb)) => OkTy(StdlibEitherType(ta, tb));
}

#[k::function(total, internal)]
pub fn ResolveAppMerklePath(
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppMerklePath;
    use crate::syntax::types::GenericArgListSyntax::*;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    ramp_cons: (GArgs(Cons(d, rest)), genv, td, std, fuel) =>
        ResolveAppMerklePathTail(d, rest, genv, td, std, fuel);
    #[k::equation(owise)]
    ramp_one: (_, _, _, _, _) => ErrTy("MerkleTreePath expects 2 arguments");
}

#[k::function(total, internal)]
pub fn ResolveAppMerklePathTail(
    d: Term<GenericArg>,
    rest: Term<GenericArgElems>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppMerklePathTail;
    use crate::syntax::types::GenericArgElemsSyntax::*;
    use TypeOrErrCtor::*;
    rampt_many: (_, Cons(_, _), _, _, _, _) => ErrTy("MerkleTreePath expects 2 arguments");
    #[k::equation(owise)]
    rampt_ok: (d, v, genv, td, std, fuel) =>
        WrapMerklePathType(
            ResolveGenericArgAsNat(d, genv),
            ResolveGenericArgAsValueType(v, genv, td, std, fuel),
        );
}

#[k::function(total, internal)]
pub fn WrapMerklePathType(d: Term<IntOrErr>, v: Term<TypeOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapMerklePathType;
    use IntOrErrCtor::*;
    use TypeOrErrCtor::*;
    wmpt_ed: (ErrInt(msg), _) => ErrTy(msg);
    wmpt_ev: (OkInt(_), ErrTy(msg)) => ErrTy(msg);
    wmpt_ok: (OkInt(n), OkTy(t)) => OkTy(StdlibMerklePathType(n, t));
}

#[k::function(total, internal)]
pub fn ResolveAppUserType(
    found: Term<OptTypeDecl>,
    gargs: Term<GenericArgList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for ResolveAppUserType;
    use OptTypeDeclCtor::*;
    use TypeOrErrCtor::*;

    raut_none: (NoTd(), _, _, _, _, _) => ErrTy("unknown generic type");
    raut_enum: (SomeEnumTd(_, _, _), _, _, _, _, _) => ErrTy("enum cannot take generic arguments");
    raut_struct: (SomeStructTd(name, _, gps, body, cg), gargs, genv, td, std, fuel) =>
        FinishAppStruct(
            name,
            body,
            BindGenericArgs(gps, gargs, genv, cg, td, std, fuel),
            td,
            std,
            fuel,
        );
    raut_alias: (SomeAliasTd(_, _, gps, rhs, cg), gargs, genv, td, std, fuel) =>
        FinishAppAlias(
            rhs,
            BindGenericArgs(gps, gargs, genv, cg, td, std, fuel),
            td,
            std,
            fuel,
        );
    raut_newtype: (SomeNewTypeTd(name, _, gps, rhs, cg), gargs, genv, td, std, fuel) =>
        FinishAppNewType(
            name,
            rhs,
            BindGenericArgs(gps, gargs, genv, cg, td, std, fuel),
            td,
            std,
            fuel,
        );
}

#[k::function(total, internal)]
pub fn FinishAppStruct(
    name: Term<String>,
    body: Term<StructBody>,
    bound: Term<GenericEnvOrErr>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for FinishAppStruct;
    use GenericEnvOrErrCtor::*;
    use TypeOrErrCtor::*;
    fas_err: (_, _, ErrGEnv(msg), _, _, _) => ErrTy(msg);
    fas_ok: (name, body, OkGEnv(inst_env), td, std, fuel) =>
        WrapStructType(name, ResolveStructBody(body, inst_env, td, std, fuel));
}

#[k::function(total, internal)]
pub fn FinishAppAlias(
    rhs: Term<CompactType>,
    bound: Term<GenericEnvOrErr>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for FinishAppAlias;
    use GenericEnvOrErrCtor::*;
    use TypeOrErrCtor::*;
    faa_err: (_, ErrGEnv(msg), _, _, _) => ErrTy(msg);
    faa_ok: (rhs, OkGEnv(inst_env), td, std, fuel) => ResolveTypeIn(rhs, inst_env, td, std, fuel);
}

#[k::function(total, internal)]
pub fn FinishAppNewType(
    name: Term<String>,
    rhs: Term<CompactType>,
    bound: Term<GenericEnvOrErr>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<TypeOrErr>;

k::equations! {
    for FinishAppNewType;
    use GenericEnvOrErrCtor::*;
    use TypeOrErrCtor::*;
    fant_err: (_, _, ErrGEnv(msg), _, _, _) => ErrTy(msg);
    fant_ok: (name, rhs, OkGEnv(inst_env), td, std, fuel) =>
        WrapNewType(name, ResolveValueTypeIn(rhs, inst_env, td, std, fuel));
}

// ============================================================================
// Struct body resolution
// ============================================================================

#[k::function(total, internal)]
pub fn WrapStructType(name: Term<String>, res: Term<FieldTyListOrErr>) -> Term<TypeOrErr>;

k::equations! {
    for WrapStructType;
    use FieldTyListOrErrCtor::*;
    use TypeOrErrCtor::*;
    use CTypeCtor::*;
    wst2_err: (_, ErrFtList(msg)) => ErrTy(msg);
    wst2_ok: (name, OkFtList(fs)) => OkTy(TStruct(name, fs));
}

#[k::function(total, internal)]
pub fn ResolveStructBody(
    body: Term<StructBody>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<FieldTyListOrErr>;

k::equations! {
    for ResolveStructBody;
    use crate::syntax::decls::StructBodySyntax::*;
    use CFieldTyListCtor::*;
    use FieldTyListOrErrCtor::*;

    rsb_empty: (SbEmpty(), _, _, _, _) => OkFtList(FtNil());
    rsb_single: (SbSingle(f), genv, td, std, fuel) =>
        ConsStructField(f, OkFtList(FtNil()), genv, td, std, fuel);
    rsb_semi: (SbSemi(fs), genv, td, std, fuel) =>
        ResolveStructSemi(fs, genv, td, std, fuel);
    rsb_comma: (SbComma(fs), genv, td, std, fuel) =>
        ResolveStructComma(fs, genv, td, std, fuel);
}

#[k::function(total, internal)]
pub fn ResolveStructSemi(
    fs: Term<StructFieldSemiList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<FieldTyListOrErr>;

k::equations! {
    for ResolveStructSemi;
    use crate::syntax::decls::StructFieldSemiListSyntax::*;
    use CFieldTyListCtor::*;
    use FieldTyListOrErrCtor::*;

    rss_end: (SfSemiEnd(f), genv, td, std, fuel) =>
        ConsStructField(f, OkFtList(FtNil()), genv, td, std, fuel);
    rss_pair: (SfSemiPair(a, b), genv, td, std, fuel) =>
        ConsStructField(a, ConsStructField(b, OkFtList(FtNil()), genv, td, std, fuel), genv, td, std, fuel);
    rss_cons: (SfSemiCons(h, t), genv, td, std, fuel) =>
        ConsStructField(h, ResolveStructSemi(t, genv, td, std, fuel), genv, td, std, fuel);
}

#[k::function(total, internal)]
pub fn ResolveStructComma(
    fs: Term<StructFieldCommaList>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<FieldTyListOrErr>;

k::equations! {
    for ResolveStructComma;
    use crate::syntax::decls::StructFieldCommaListSyntax::*;
    use CFieldTyListCtor::*;
    use FieldTyListOrErrCtor::*;

    rsc_end: (SfCommaEnd(f), genv, td, std, fuel) =>
        ConsStructField(f, OkFtList(FtNil()), genv, td, std, fuel);
    rsc_pair: (SfCommaPair(a, b), genv, td, std, fuel) =>
        ConsStructField(a, ConsStructField(b, OkFtList(FtNil()), genv, td, std, fuel), genv, td, std, fuel);
    rsc_cons: (SfCommaCons(h, t), genv, td, std, fuel) =>
        ConsStructField(h, ResolveStructComma(t, genv, td, std, fuel), genv, td, std, fuel);
}

#[k::function(total, internal)]
pub fn ConsStructField(
    f: Term<StructFieldDecl>,
    rest: Term<FieldTyListOrErr>,
    genv: Term<GenericEnv>,
    td: Term<TypeDeclEnv>,
    std: Term<Bool>,
    fuel: Term<Int>,
) -> Term<FieldTyListOrErr>;

k::equations! {
    for ConsStructField;
    use crate::syntax::decls::StructFieldDeclSyntax::*;
    use FieldTyListOrErrCtor::*;

    csf_err: (_, ErrFtList(msg), _, _, _, _) => ErrFtList(msg);
    csf_ok: (SField(id, ty), OkFtList(tail), genv, td, std, fuel) =>
        ConsStructFieldResolved(IdToStr(id), ResolveValueTypeIn(ty, genv, td, std, fuel), tail);
}

#[k::function(total, internal)]
pub fn ConsStructFieldResolved(
    name: Term<String>,
    ty: Term<TypeOrErr>,
    tail: Term<CFieldTyList>,
) -> Term<FieldTyListOrErr>;

k::equations! {
    for ConsStructFieldResolved;
    use TypeOrErrCtor::*;
    use FieldTyListOrErrCtor::*;
    csfr_err: (_, ErrTy(msg), _) => ErrFtList(msg);
    csfr_ok: (name, OkTy(t), tail) => ConsStructFieldDupCheck(name, t, tail);
}

#[k::function(total, internal)]
pub fn ConsStructFieldDupCheck(
    name: Term<String>,
    t: Term<CType>,
    tail: Term<CFieldTyList>,
) -> Term<FieldTyListOrErr> {
    if FieldTyHasName(name, tail) {
        FieldTyListOrErrCtor::ErrFtList("duplicate struct field name")
    } else {
        FieldTyListOrErrCtor::OkFtList(CFieldTyListCtor::FtCons(name, t, tail))
    }
}

#[k::function(total, internal)]
pub fn NameListPrefix(pfx: Term<String>, name: Term<String>) -> Term<String> {
    k::builtin::string::concat(pfx, name)
}

#[k::function(total, internal)]
pub fn MarkTypeDeclExported(name: Term<String>, env: Term<TypeDeclEnv>) -> Term<TypeDeclEnv>;

k::equations! {
    for MarkTypeDeclExported;
    use TypeDeclEnvCtor::*;
    mtde_nil: (_, TdNil()) => TdNil();
    mtde_struct: (n, TdStruct(k, canon, e, gps, b, cg, t)) =>
        TdStruct(k, canon, e || n.eq::<String>(k), gps, b, cg, MarkTypeDeclExported(n, t));
    mtde_enum: (n, TdEnum(k, canon, e, vs, t)) =>
        TdEnum(k, canon, e || n.eq::<String>(k), vs, MarkTypeDeclExported(n, t));
    mtde_alias: (n, TdAlias(k, e, gps, rhs, cg, t)) =>
        TdAlias(k, e || n.eq::<String>(k), gps, rhs, cg, MarkTypeDeclExported(n, t));
    mtde_newtype: (n, TdNewType(k, canon, e, gps, rhs, cg, t)) =>
        TdNewType(k, canon, e || n.eq::<String>(k), gps, rhs, cg, MarkTypeDeclExported(n, t));
}

#[k::function(total, internal)]
pub fn ClearTypeDeclExports(env: Term<TypeDeclEnv>) -> Term<TypeDeclEnv>;

k::equations! {
    for ClearTypeDeclExports;
    use TypeDeclEnvCtor::*;
    ctde_nil: TdNil() => TdNil();
    ctde_struct: TdStruct(k, canon, _, gps, b, cg, t) =>
        TdStruct(k, canon, false, gps, b, cg, ClearTypeDeclExports(t));
    ctde_enum: TdEnum(k, canon, _, vs, t) =>
        TdEnum(k, canon, false, vs, ClearTypeDeclExports(t));
    ctde_alias: TdAlias(k, _, gps, rhs, cg, t) =>
        TdAlias(k, false, gps, rhs, cg, ClearTypeDeclExports(t));
    ctde_newtype: TdNewType(k, canon, _, gps, rhs, cg, t) =>
        TdNewType(k, canon, false, gps, rhs, cg, ClearTypeDeclExports(t));
}

#[k::function(total, internal)]
pub fn EnsureNotDupName(name: Term<String>, seen: Term<CNameList>) -> Term<Bool> {
    NameInList(name, seen)
}
