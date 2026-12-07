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
```

## Quick Start

Configure a local `k-rust` checkout (matching the pinned `rev` in `Cargo.toml`) in `.cargo/config.toml` so `krs` collector builds resolve the `krs` crate to the same package:

```toml
# .cargo/config.toml (gitignored)
[patch."https://github.com/midnightntwrk/k-rust"]
krs = { path = "/path/to/k-rust/krs/crates/krs" }
```

Then build and run the full KINK verification loop:

```sh
# 1. Verify Rust compilation & KRS descriptor registration
cargo test -p zkir-krs

# 2. Build the dual midnight-zkir oracle (off-circuit VM + in-circuit Halo2 MockProver)
cargo build --release -p zkir-krs-compare

# 3. Re-emit definition.k (after editing zkir-krs/src/**)
krs emit-k --package zkir-krs --definition main --output target/krs-emit/zkir-krs
cp target/krs-emit/zkir-krs/definition.k zkir-krs/kink/definition.k

# 4. Run the full KINK loop
kink-flow check    zkir-krs/kink/FLOW.toml
kink-flow compare  zkir-krs/kink/FLOW.toml --jobs auto --lock zkir-krs/kink/kink.lock --locked --output text
kink-flow query    zkir-krs/kink/FLOW.toml zkir-krs/kink/PATTERNS.toml --lock zkir-krs/kink/kink.lock --locked
kink-flow coverage zkir-krs/kink/FLOW.toml --tier 1 --output text
kink-flow run      zkir-krs/kink/FLOW.toml zkir-krs/kink/MUTATIONS.toml --jobs auto --lock zkir-krs/kink/kink.lock --locked --output verdicts
kink-flow run      zkir-krs/kink/FLOW.toml zkir-krs/kink/SEMANTIC_MUTATIONS.toml --jobs auto --output verdicts
```

## Milestones

- [x] **M1.1 (`zkir-krs` core slice)**: ZKIR v3.0–3.2 JSON syntax, BLS12-381 `Fr` & `Bool` operational semantics (24 instructions), dual `midnight-zkir` off-circuit + in-circuit `MockProver` oracle, 3-way KINK comparison, `PATTERNS.toml`, grammar & semantic mutation suites, `kink.lock`.
- [x] **M1.2 (`Byte` & `Bytes<n>`)**: `Byte` & `Bytes<n>` types (`1 <= n <= 2^24`), multi-limb `Fr` encoding/decoding, and all 13 byte instructions (`to_bytes`, `from_bytes` with modular reduction, `reverse`, `slice`, `nth`, `concat`, `bytes_into_natives`, `bytes_from_natives`, plus deprecated ZKIR 3.0 `Bytes32` bridges).
- [x] **M1.3 (Elliptic curves)**: `Jubjub`, `Secp256k1`, `Secp256r1`, and `Curve25519` (all 11 curve types, foreign-field `-1`-shifted public-input encoding including `Curve25519Scalar`'s `204/51`-bit split, Edwards & Weierstrass arithmetic, subgroup checks, SEC1 33-byte & Edwards 32-byte compression/decompression, and `ec_mul`, `ec_mul_generator`, `into_coordinates`, `from_coordinates`, `jubjub_scalar_from_native`).
- [x] **M1.4 (Hashes, `communications_commitment`, & real circuits)**: Full ZKIR v3.0–3.2 instruction coverage — Poseidon (`transient_hash`, width 3 / rate 2 / 8+60 rounds over BLS12-381 `Fr`), Jubjub SVDW `hash_to_curve`, FAB `Alignment` decoding, SHA-256 (`persistent_hash`), Keccak-256 (`keccak256`), SHA-512 (`sha512`), `do_communications_commitment: true`, and real `../compact`-compiled circuits (`verify_jubjub_schnorr.zkir`, `foreign_field_and_hashes.zkir`) verified 3-way against `midnight-zkir` off-circuit + Halo2 `MockProver`.
- [ ] **Phase 2 (`compact-krs`)**: Compact syntax → typecheck / Witness Protection Pass → operational semantics → ZKIR lowering, differentially tested against `../compact`, `../compact/compact-scheme`, and `zkir-krs`.
