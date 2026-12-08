# `compact-krs`

Formal executable semantics and KINK differential/mutation testing for Midnight **ZKIR** (`midnight-zkir`) and **Compact** (`../compact` & `../compact/compact-scheme`), authored in [KRS](https://github.com/midnightntwrk/k-rust).

## Workspace Layout

```text
zkir-krs/               ZKIR v3.0–3.2 concrete JSON syntax & operational semantics (KRS)
  src/
    lexical.rs          JSON whitespace layout, atomic JSON keyword tokens, VarStr / HexImmStr / NatLit
    syntax/             Concrete ZKIR circuit & execution test envelope grammar
    semantics/          BLS12-381 Fr field arithmetic, hex decoding, ZkirMachine, instruction rules
  compare/              `zkir-krs-compare` (kink-implementation/6 dual oracle)
                        - `offcircuit`: `midnight-zkir` preprocessing VM (`IrSource::check`)
                        - `incircuit`:  `midnight-zkir` Halo2 synthesizer (`MidnightCircuit` + `MockProver`)
  kink/                 KINK corpus (`FLOW.toml`, `ends.k`, `definition.k`, `PATTERNS.toml`,
                        `MUTATIONS.toml`, `SEMANTIC_MUTATIONS.toml`, `kink.lock`, fixtures)

compact-krs/            Midnight Compact concrete syntax, typechecker, WPP, & operational semantics (KRS)
  src/
    lexical.rs          Whitespace, `//` & non-nested `/* ... */` layout, CompactId / CompactNat / CompactStr
    syntax/             Compact declarations, types, statements, precedence-stratified expressions, `.compact-test`
    semantics/          BLS12-381 Fr & exact-bound Uint values, typechecker, purity/recursion checks,
                        Witness Protection Pass (WPP), and operational execution (`CompactMachine`)
  compare/              `compact-krs-compare` (kink-implementation/6 multi-layer oracle)
                        - `offcircuit`:         `compact check` / `compact build --skip-zk` -> `midnight-zkir::IrSource::check`
                        - `incircuit`:          `compact check` / `compact build --skip-zk` -> Halo2 `MockProver`
                        - `klower-zkir-krs`:    `compact-zkir-krs` K-lowered ZKIR JSON -> `zkir-krs` (`ZkirMachine`)
                        - `klower-offcircuit`:  `compact-zkir-krs` K-lowered ZKIR JSON -> `midnight-zkir::IrSource::check`
                        - `klower-incircuit`:   `compact-zkir-krs` K-lowered ZKIR JSON -> Halo2 `MockProver`
  kink/                 KINK corpus (`FLOW.toml`, `ends.k`, `definition.k`, `PATTERNS.toml`,
                        `MUTATIONS.toml`, `SEMANTIC_MUTATIONS.toml`, `*.lock`, fixtures)

compact-zkir-krs/       End-to-end Compact -> ZKIR v3.1 lowering & cross-layer equivalence (KRS)
                        Composes `compact-krs:core` and `zkir-krs:ir` (no duplicated grammar/IR)
  src/
    wire.rs             Compact <-> ZKIR wire layout, `WVal` SSA values, `Fr` wire encoding/decoding
    lower_ops.rs        Arithmetic, comparison, cast, `Bytes<n>` packing/unpacking, & indexing/slicing lowering
    lower.rs            Guarded SSA expression/statement lowering (`CondSelect`, guarded `Assert`/`PrivateInput`),
                        `for`/`map`/`fold`, generics, helpers, and cross-layer `ValEq` check
    lib.rs              `CompactZkirMachine` emitting canonical ZKIR v3.1 JSON into `<zkir>`
  kink/                 6-way cross-layer KINK corpus (`FLOW.toml`, `ends.k`, `definition.k`,
                        `PATTERNS.toml`, `SEMANTIC_MUTATIONS.toml`, `COMPARE.lock`, `QUERY.lock`, fixtures)
```

## Quick Start

Configure a local `k-rust` checkout (matching the pinned `rev` in `Cargo.toml`) in `.cargo/config.toml` so `krs` collector builds resolve the `krs` crate to the same package:

```toml
# .cargo/config.toml (gitignored)
[patch."https://github.com/midnightntwrk/k-rust"]
krs = { path = "/path/to/k-rust/krs/crates/krs" }
```

Then build and run the full KINK verification loops:

```sh
# 1. Verify Rust compilation & KRS descriptor registration across workspace
cargo test --workspace

# 2. Build the dual differential oracles
cargo build --release -p zkir-krs-compare -p compact-krs-compare

# 3. Re-emit definition.k (after editing src/**)
krs emit-k --package zkir-krs    --definition main --output target/krs/zkir-main
cp target/krs/zkir-main/definition.k zkir-krs/kink/definition.k

krs emit-k --package compact-krs      --definition main --output target/krs/compact-main
cp target/krs/compact-main/definition.k compact-krs/kink/definition.k

krs emit-k --package compact-zkir-krs --definition main --output target/krs/compact-zkir-main
cp target/krs/compact-zkir-main/definition.k compact-zkir-krs/kink/definition.k

# Optional: precompile K definitions for fast `klower-*` cross-layer oracle runs
krust kcompile compact-zkir-krs/kink/ends.k --main-module COMPACT-ZKIR-KINK --syntax-module COMPACT-SYNTAX --output-directory target/krust/compact-zkir
krust kcompile zkir-krs/kink/ends.k         --main-module ZKIR-KINK         --syntax-module ZKIR-SYNTAX    --output-directory target/krust/zkir

# 4. Run the ZKIR KINK loop
kink-flow check    zkir-krs/kink/FLOW.toml
kink-flow compare  zkir-krs/kink/FLOW.toml --jobs auto --lock zkir-krs/kink/kink.lock --locked --output text
kink-flow query    zkir-krs/kink/FLOW.toml zkir-krs/kink/PATTERNS.toml --lock zkir-krs/kink/kink.lock --locked
kink-flow coverage zkir-krs/kink/FLOW.toml --tier 1 --output text
kink-flow run      zkir-krs/kink/FLOW.toml zkir-krs/kink/MUTATIONS.toml --jobs auto --lock zkir-krs/kink/kink.lock --locked --output verdicts
kink-flow run      zkir-krs/kink/FLOW.toml zkir-krs/kink/SEMANTIC_MUTATIONS.toml --jobs auto --output verdicts

# 5. Run the Compact KINK loop (set COMPACT_BIN if `compact` is not in ../compact or PATH)
kink-flow check    compact-krs/kink/FLOW.toml
kink-flow compare  compact-krs/kink/FLOW.toml --lock compact-krs/kink/COMPARE.lock --locked
kink-flow query    compact-krs/kink/FLOW.toml compact-krs/kink/PATTERNS.toml --lock compact-krs/kink/QUERY.lock --locked
kink-flow coverage compact-krs/kink/FLOW.toml --tier 1
kink-flow run      compact-krs/kink/FLOW.toml compact-krs/kink/MUTATIONS.toml --lock compact-krs/kink/MUTATIONS.lock --locked
kink-flow run      compact-krs/kink/FLOW.toml compact-krs/kink/SEMANTIC_MUTATIONS.toml

# 6. Run the Compact -> ZKIR 6-way cross-layer equivalence KINK loop
kink-flow check    compact-zkir-krs/kink/FLOW.toml
kink-flow compare  compact-zkir-krs/kink/FLOW.toml --jobs auto --lock compact-zkir-krs/kink/COMPARE.lock --locked
kink-flow query    compact-zkir-krs/kink/FLOW.toml compact-zkir-krs/kink/PATTERNS.toml --lock compact-zkir-krs/kink/QUERY.lock --locked
kink-flow coverage compact-zkir-krs/kink/FLOW.toml --tier 1
kink-flow run      compact-zkir-krs/kink/FLOW.toml compact-zkir-krs/kink/SEMANTIC_MUTATIONS.toml --jobs auto --output verdicts
```

## Milestones

- [x] **M1.1 (`zkir-krs` core slice)**: ZKIR v3.0–3.2 JSON syntax, BLS12-381 `Fr` & `Bool` operational semantics (24 instructions), dual `midnight-zkir` off-circuit + in-circuit `MockProver` oracle, 3-way KINK comparison, `PATTERNS.toml`, grammar & semantic mutation suites, `kink.lock`.
- [x] **M1.2 (`Byte` & `Bytes<n>`)**: `Byte` & `Bytes<n>` types (`1 <= n <= 2^24`), multi-limb `Fr` encoding/decoding, and all 13 byte instructions (`to_bytes`, `from_bytes` with modular reduction, `reverse`, `slice`, `nth`, `concat`, `bytes_into_natives`, `bytes_from_natives`, plus deprecated ZKIR 3.0 `Bytes32` bridges).
- [x] **M1.3 (Elliptic curves)**: `Jubjub`, `Secp256k1`, `Secp256r1`, and `Curve25519` (all 11 curve types, foreign-field `-1`-shifted public-input encoding including `Curve25519Scalar`'s `204/51`-bit split, Edwards & Weierstrass arithmetic, subgroup checks, SEC1 33-byte & Edwards 32-byte compression/decompression, and `ec_mul`, `ec_mul_generator`, `into_coordinates`, `from_coordinates`, `jubjub_scalar_from_native`).
- [x] **M1.4 (Hashes, `communications_commitment`, & real circuits)**: Full ZKIR v3.0–3.2 instruction coverage — Poseidon (`transient_hash`, width 3 / rate 2 / 8+60 rounds over BLS12-381 `Fr`), Jubjub SVDW `hash_to_curve`, FAB `Alignment` decoding, SHA-256 (`persistent_hash`), Keccak-256 (`keccak256`), SHA-512 (`sha512`), `do_communications_commitment: true`, and real `../compact`-compiled circuits (`verify_jubjub_schnorr.zkir`, `foreign_field_and_hashes.zkir`) verified 3-way against `midnight-zkir` off-circuit + Halo2 `MockProver`.
- [x] **M2.1 (`compact-krs` core slice + 3-way compiler-to-ZKIR harness)**: Compact lexical grammar (including non-nested block comments and `dec`/`0x`/`0b`/`0o` literals), core declarations (`pragma`, `import`, `ledger`, `witness`, `circuit`/`pure`/`export`), types (`Field`, `Boolean`, `Uint<n>`, `Uint<0..m>`, `Bytes<n>`, `[]`, tuples, `Vector<n, T>`, `Counter`), statements (`const`, `return`, `if`/`else`, blocks, assignments), exact operator precedence (`as` tighter than `<`, looser than `+`), static typechecker, recursion rejection, purity enforcement, 3-level Witness Protection Pass (WPP), and operational execution differentially verified 3-way across `compact-krs`, `compact` → ZKIR v3.1 → `midnight-zkir`, and Halo2 `MockProver` (56 programs, 152/152 equal, 76/76 3-way checks hold, 48/48 grammar mutations killed, 26/26 semantic mutations killed).
- [x] **M2.2 (`compact-krs` full language: algebraic types, iterators, generics, modules, & ledger ADTs)**: Complete concrete syntax, static typing, WPP, and operational semantics for `struct` (semicolon/comma/empty/single, positional/named/`...spread`, `.field`, destructuring `const { x, y: z }`), `enum` (variants, `.Variant`, `==`/`!=`, casts with runtime bounds), `type` aliases (with cycle detection), nominal `new type` (`as` conversion), `Opaque<"str">`, `for (const i of lo..hi)` and `for (const x of vec)` loops (including bounded `Uint` indexing), `map`/`fold` (named/generic circuits and inline arrow exprs/blocks), `slice<k>`, `pad`, `Bytes[...]`, tuple/vector `[...v, x]` spread & tuple destructuring, `<#N, T>` generics (`struct`, `type`, `new type`, `witness`, `circuit`, `module`), `[export] module` / `import` (`{ a as b } from`, `<gargs>`, `prefix`) / `export { ... }` + `CompactStandardLibrary` (`Maybe<T>`, `Either<A, B>`, `some`/`none`/`left`/`right`, `MerkleTree*`, address/coin types), and all 8 ledger ADTs (`Cell`, `Counter`, `Set`, `List`, `Map` with nested chained `.lookup(...)`, `MerkleTree<n, T>`, `HistoricMerkleTree<n, T>`, `Kernel` including `claimContractCall` 3rd-arg `discloses nothing`) plus `sealed ledger` and `constructor`. Differentially verified 3-way across `compact-krs`, `compact` → ZKIR v3.1 → `midnight-zkir`, and Halo2 `MockProver` (86 programs, 230/230 equal, 115/115 3-way checks hold, 83/83 query patterns hit, 85.0% tier-1 syntax coverage, 48/48 grammar mutations killed, 45/45 semantic mutations killed, 0 confluence findings).
- [x] **M2.3 (`compact-zkir-krs` end-to-end Compact → ZKIR lowering & 6-way cross-layer equivalence)**: Multi-crate KRS composition (`compact-zkir-krs` composing `compact-krs:core` and `zkir-krs:ir`) implementing path-condition-guarded SSA lowering from Compact to ZKIR v3.1 (`Field`, `Uint`, `Boolean`, `Bytes<n>` multi-limb reverse-chunk packing/unpacking, tuples/vectors/spread, structs/spread, enums, `new type`, short-circuit `&&`/`||`/ternary, `if`/`else` with early `return`, `for`/`map`/`fold`, `slice`/`pad`/`Bytes[...]`, generics & modules, stdlib `Maybe`/`Either`, guarded `assert`, guarded `witness` → `private_input`, and write-only ledger ops), canonical ZKIR v3.1 JSON serialization in `<zkir>`, and in-K BLS12-381 `Fr` evaluation asserting `ValEq(eval_compact, decode(eval_zkir(lower(P))))`. Verified **6-way** across (1) `compact-zkir-krs` in-K equivalence, (2) `zkir-krs` (`ZKIR-SYNTAX` + `ZkirMachine`) executing our K-lowered ZKIR JSON, (3) `midnight-zkir` off-circuit (`IrSource::check`) on our K-lowered ZKIR JSON, (4) Halo2 `MockProver` (`MidnightCircuit`) proving our K-lowered ZKIR JSON in-circuit, (5) `../compact` off-circuit, and (6) `../compact` Halo2 `MockProver` (36 programs, 360/360 equal verdicts, 72/72 6-way checks hold, 0 diffs, 14/14 query patterns hit, 72.5% tier-1 syntax coverage across the composed 3-crate definition, 24/24 lowering & IR semantic mutations killed, 0 confluence findings).

## Differential Findings (M2.1–M2.3 Survey & Oracle vs `../compact`)

During M2.1 and M2.2 formalization against the upstream Scheme specification (`compact-scheme`) and differential testing against the pure-Rust compiler (`../compact`), we identified several concrete discrepancies in `../compact`:

1. **`Uint<0..N>` off-by-one bit width** (`compact-sema/src/lib.rs:2916`): `Uint<0..256>` computes `bit_width(256) = 9` instead of `bit_width(256 - 1) = 8` (exclusive upper bound per `compact-scheme/compiler/analysis-passes/expand-modules-and-types.ss:1306`).
2. **Unchecked `Uint` subtraction underflow** (`compact-circuit/src/lib.rs:2514`): `Uint - Uint` lowers directly to field `Neg + Add` without asserting `lhs >= rhs` (wrapping modulo BLS12-381 `Fr` instead of refusing negative results per `infer-types.ss:718-736`).
3. **Unchecked `Uint` downcast & non-widening `+`/`*`** (`compact-sema/src/lib.rs:5082`, `compact-circuit/src/lib.rs:2205-2404`): `Uint<N> + Uint<N>` stays `Uint<N>` instead of widening to `max1 + max2`, and `(e as Uint<M>)` from `Uint<N>` emits no `ConstrainBits(M)` range check.
4. **Leading-zero decimal literals accepted** (`compact-parser/src/lexer.rs`): `01` is accepted by `../compact`, whereas `compact-scheme/compiler/lexer.ss:173` rejects leading `0` followed by digits.
5. ~~**Unchecked `MerkleTree` / `HistoricMerkleTree` depth bounds**~~ *(Fixed in `../compact` commit `d3804c1`; locked in `refused/36_merkle_depth_too_small.compact`)*: previously accepted `MerkleTree<1, Field>` instead of enforcing `2 <= n <= 32`.
6. ~~**Top-level exported generic circuits accepted**~~ *(Fixed in `../compact` commit `d3804c1`; locked in `refused/37_export_generic_circuit.compact`)*: previously accepted `export pure circuit id<T>(x: T): T` at top level.
7. ~~**Generic `witness` declarations unimplemented in `compact-sema`**~~ *(Fixed in `../compact` commit `d3804c1`; locked in `cases/12_generics.compact`)*: previously failed to bind witness generic parameters in sema.
8. **Unguarded `constrain_bits` on `Field as Uint<N>` inside untaken `if` branches** (`compact-circuit/src/lib.rs`): lowering `if (false) { const small: Uint<8> = big as Uint<8>; ... }` with `big = 300` emits an unguarded `constrain_bits(8)` on `big`, causing `../compact`'s compiled ZKIR to fail at runtime (`constrain_bits(8) failed`), whereas Compact operational semantics (`compact-krs`) and guarded ZKIR lowering (`compact-zkir-krs`, clamping `CondSelect(guard, op, 0)` before `constrain_bits`) succeed cleanly across `zkir-krs`, `midnight-zkir`, and Halo2 `MockProver`.
