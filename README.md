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
                        `MUTATIONS.toml`, `SEMANTIC_MUTATIONS.toml`, `kink.lock`, fixtures)

compact-zkir-krs/       End-to-end Compact -> ZKIR v3.1 lowering & cross-layer equivalence (KRS)
                        Composes `compact-krs:core` and `zkir-krs:ir` (no duplicated grammar/IR)
  src/
    wire.rs             Compact <-> ZKIR wire layout, `WVal` SSA values, `Fr` wire encoding/decoding
    lower_ops.rs        Arithmetic, comparison, cast, `Bytes<n>` packing/unpacking, & indexing/slicing lowering
    lower.rs            Guarded SSA expression/statement lowering (`CondSelect`, guarded `Assert`/`PrivateInput`),
                        `for`/`map`/`fold`, generics, helpers, and cross-layer `ValEq` check
    lib.rs              `CompactZkirMachine` emitting canonical ZKIR v3.1 JSON into `<zkir>`
  kink/                 6-way cross-layer KINK corpus (`FLOW.toml`, `ends.k`, `definition.k`,
                        `PATTERNS.toml`, `SEMANTIC_MUTATIONS.toml`, `kink.lock`, fixtures)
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
kink-flow compare  compact-krs/kink/FLOW.toml --jobs auto --lock compact-krs/kink/kink.lock --locked --output text
kink-flow query    compact-krs/kink/FLOW.toml compact-krs/kink/PATTERNS.toml --lock compact-krs/kink/kink.lock --locked
kink-flow coverage compact-krs/kink/FLOW.toml --tier 1 --output text
kink-flow run      compact-krs/kink/FLOW.toml compact-krs/kink/MUTATIONS.toml --jobs auto --lock compact-krs/kink/kink.lock --locked --output verdicts
kink-flow run      compact-krs/kink/FLOW.toml compact-krs/kink/SEMANTIC_MUTATIONS.toml --jobs auto --output verdicts

# 6. Run the Compact -> ZKIR 6-way cross-layer equivalence KINK loop
kink-flow check    compact-zkir-krs/kink/FLOW.toml
kink-flow compare  compact-zkir-krs/kink/FLOW.toml --jobs auto --lock compact-zkir-krs/kink/kink.lock --locked --output text
kink-flow query    compact-zkir-krs/kink/FLOW.toml compact-zkir-krs/kink/PATTERNS.toml --lock compact-zkir-krs/kink/kink.lock --locked
kink-flow coverage compact-zkir-krs/kink/FLOW.toml --tier 1 --output text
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

## Current Verification & Tier-1 Coverage Status

| Spec | Corpus | Differential Compare | Query Patterns | Tier-1 Syntax | Tier-1 Rules | Tier-1 Requirements | Mutations |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **`zkir-krs`** | 233 programs | **1,114/1,114 equal** (665/665 3-way checks, 0 diffs) | 23/23 hit | **184/184 (100.0%)** | **1,157/1,194 (96.9%)** (+5 waived) | 773/862 (89.7%) | 17/17 grammar, 53/53 semantic killed |
| **`compact-krs`** | 319 programs | **780/780 equal** (390/390 3-way checks, 0 diffs) | 30/30 hit | **407/412 (98.8%)** *(100% concrete grammar: 372/372)* | **2,071/2,660 (77.9%)** (+5 waived) | 2,929/3,533 (82.9%) | 48/48 grammar, 45/45 semantic killed |
| **`compact-zkir-krs`** | 53 programs | **490/490 equal** (98/98 6-way checks, 0 diffs) | 20/20 hit | **432/502 (86.1%)** | **2,486/3,865 (64.3%)** (+5 waived) | 2,669/3,944 (67.7%) | 24/24 lowering & IR semantic killed |

## Differential Findings

### `../compact` (All 12 Findings Resolved as of `5784c02`)

During M2.1–M2.3 formalization and coverage expansion against upstream `compact-scheme` and the pure-Rust compiler (`../compact`), every identified discrepancy has been fixed and locked with regression tests:

1. ~~**`Uint<0..N>` off-by-one bit width**~~ *(Fixed in `5784c02`; locked in `exec/27` & `compact-zkir-krs/exec/33`)*: `Uint<0..256>` now computes `bit_width(256 - 1) = 8` (exclusive upper bound).
2. ~~**Unchecked `Uint` subtraction underflow**~~ *(Fixed in `5784c02`; locked in `refused/43` & `compact-zkir-krs/refused/11`)*: `Uint - Uint` now asserts `lhs >= rhs` instead of wrapping modulo `Fr`.
3. ~~**Unchecked `Uint` downcast & non-widening `+`/`*`**~~ *(Fixed in `5784c02`; locked in `exec/27`, `refused/44`, `compact-zkir-krs/exec/33`, `refused/12`)*: `Uint` arithmetic widens to `max1 + max2` and `Uint<N> as Uint<M>` emits a `constrain_bits(M)` range check.
4. ~~**Leading-zero decimal literals accepted**~~ *(Fixed in `5784c02`)*: `01` is now rejected.
5. ~~**Unchecked `MerkleTree` / `HistoricMerkleTree` depth bounds**~~ *(Fixed in `d3804c1`; locked in `refused/36`)*: enforces `2 <= n <= 32`.
6. ~~**Top-level exported generic circuits accepted**~~ *(Fixed in `d3804c1`; locked in `refused/37` & `refused/38`)*: rejected at top level.
7. ~~**Generic `witness` declarations unimplemented in `compact-sema`**~~ *(Fixed in `d3804c1`; locked in `cases/12` & `cases/15`)*: witness generic parameters are now bound.
8. ~~**Unguarded `constrain_bits` on `Field as Uint<N>` inside untaken `if` branches**~~ *(Fixed in `f77c165`; locked in `exec/27` & `compact-zkir-krs/exec/33`)*: fallible ops in untaken branches are now guarded.
9. ~~**Broken lowering / debug panic on `Bytes<0> as Field` / `Uint<N>`**~~ *(Fixed in `5784c02`; locked in `exec/27` & `compact-zkir-krs/exec/33`)*: lowers cleanly to `0x00` (1 wire).
10. ~~**WPP missing witness-dependent control flow on `if (secret()) { return 1; } else { return 2; }`**~~ *(Fixed in `5784c02`; locked in `refused/221`)*: rejected without `disclose(...)`.
11. ~~**Generic circuit ref in `map(id<Field>, v)` failed to parse**~~ *(Fixed in `5784c02`; locked in `cases/18`)*: parses and typechecks cleanly.
12. ~~**Missing sema checks for `Uint<0..0>`, duplicate `module` / generic params, `Counter` boolean args, and duplicate struct spread overrides**~~ *(Fixed in `5784c02`; locked in `refused/48`, `51`, `59`, `127`, `227`, `228`)*: all rejected consistently across `compact-krs` and `../compact`.

### `midnight-zkir` v3.2.1 (Off-Circuit `IrSource::check` vs In-Circuit Halo2 `MidnightCircuit`)

Discovered while pushing `zkir-krs` to 100% syntax and 96.9% rule coverage:

1. **`assert` on non-boolean native (`0x02`)**: off-circuit rejects (`Expected boolean, found: 02`), while in-circuit accepts.
2. **`cond_select` on `Bytes<n>`**: off-circuit accepts, while in-circuit rejects (`Unsupported cond_select: Bytes(4) ? Bytes(4)`).
3. **`test_eq` on mismatched `Bytes` lengths (`Bytes<1>` vs `Bytes<2>`)**: off-circuit accepts, while in-circuit rejects (`Unsupported test_eq: Bytes(1) == Bytes(2)`).
4. **Bit-bound limits (`bits` in `249..=255`)**: `constrain_bits(bits=255)`, `div_mod_power_of_two(bits=249..255)`, and `reconstitute_field(bits=249..255)` are rejected off-circuit but accepted in-circuit (which only rejects `bits >= 256`).
5. **`neg(Bool)`**: accepted by both off-circuit and in-circuit as boolean negation.
6. **Duplicate JSON keys in circuit documents**: `serde_json` silently overwrites duplicate keys, whereas `zkir-krs` explicitly rejects them.
