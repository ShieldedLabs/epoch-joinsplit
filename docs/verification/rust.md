# Rust correspondence for RSM2

The [knowledge theorem](../../verification/Boundary/EndToEnd.lean) concerns
the Lean algorithm. A separate audit checks parts of the Rust implementation
against this model. These checks are optional for the mathematical theorem.

## Reproduce

Run on little-endian AArch64 with the pinned Rust and Lean versions.
Install [Aeneas](https://github.com/AeneasVerif/aeneas) with its bundled
Charon. Set `AENEAS_HOME` to the directory containing both executables
and `backends/lean`. The default is `$HOME/.local/share/aeneas-tools/aeneas`.
The tested versions are Aeneas `nightly-2026.12.03-bdd300b`, Charon
`c15e066e00d7e4968a743d5095aa8e14e5a7c530` and Lean 4.36.0.

```sh
./check arithmetic
./check rust
```

The [script](../../verification/CheckRust.sh) extracts the local crate
into a temporary directory. The second command includes the first audit.
Only handwritten definitions of [external types](../../verification/Rust/Leaf/TypesExternal.lean)
and [operations](../../verification/Rust/Leaf/FunsExternal.lean) replace
the generated templates. Review these models, especially vector intrinsics,
register layout and byte ordering. The toolchain, extraction and correspondence
of the external operations to hardware are trusted here.

## What to read

The [arithmetic audit](../../verification/AuditArithmetic.lean) checks the
field arithmetic, carryless multiplication and reduction, butterfly kernels,
folds, dot products and leaf projection. The [larger audit](../../verification/AuditRust.lean)
lists the exact statements for the additional components.

* [Public input](../../verification/Rust/Statement.lean) and [prefix parsing](../../verification/Rust/Dispatch.lean)
  relate the packed words and RSM2 gate to the Lean parser. The production
  verifier and the extraction use the same [`begin`](../../src/composition/recovery.rs)
  function. It checks the length and tag before absorbing public words, then
  hands the verifier the transcript and a reader positioned at byte 1922.
* [Inner replay](../../verification/Rust/InnerReplay.lean) follows the
  first two anchors through the transcript. [Bridge](../../verification/Rust/Bridge.lean)
  checks the transition to the outer proof.
* [Position sampling](../../verification/Rust/PositionReplay.lean) and
  [Merkle authentication](../../verification/Rust/Opening.lean) cover
  individual operations used by the outer verifier.

As a regression check, `./check integration` verifies the pinned proof both
with the streaming verifier and by replaying the prover's stage order in
read mode. The two paths share `begin`. The test also checks rejection of
padding and mutations throughout the proof.

The audit does not prove the complete Rust verifier entry point. Check
seed derivation, the compiled circuit and its allocation, the remaining
outer control flow and the concrete hash separately. The [rank test](rs-rank.md)
is an honest-prover check and has its own review boundary.
