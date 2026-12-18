import Security.Opening
import Proofs.Recovery.Check
import Review.Key

/-! # Recovery JoinSplit

For the same 200 public bytes, do satisfying bit assignments decode to
exactly the transfers allowed by the specification?

The only upstream project dependency of Sections 1–3 is the IronwoodJoinSplit
specification via `Security.Opening`. `./check security` counts definition
lines, excluding theorem proofs, comments, blank lines and standard libraries.

| Sections 1–3 | Definition lines | Parameter lines |
| --- | ---: | ---: |
| This file | 28 | 0 |
| Specification | 317 | 1,125 |
| Total | 345 | 1,125 |

Run `./check parameters` to compare the Orchard tables with the pinned data. -/
namespace Review
open Ironwood.Security RecoveryJoinSplit

/-! ## 1. What is the constraint system?

Binary R1CS with linear copy constraints. The witness `w` is a bit string
whose first `p` bits must match the public input.

`dot` XORs the bits selected by a list of indices. Each gate requires
`(dot A && dot B) = dot C`. Each copy list must XOR to zero, so `[i, j]`
requires `w i = w j`. -/

structure R1CS (p : Nat) where
  witnessBits : Nat
  publicFits : p ≤ witnessBits
  constraints : Nat
  copies : Nat
  (a b c : Fin constraints → List (Fin witnessBits))
  copy : Fin copies → List (Fin witnessBits)

abbrev R1CS.Witness {p : Nat} (k : R1CS p) :=
  Fin k.witnessBits → Bool

def R1CS.Satisfies {p : Nat} (k : R1CS p) (x : Fin p → Bool) (w : k.Witness) : Prop :=
  let dot := fun indices => List.foldr (fun j b => w j ^^ b) false indices
  (∀ j : Fin p, w (j.castLE k.publicFits) = x j) ∧
  (∀ i, (dot (k.a i) && dot (k.b i)) = dot (k.c i)) ∧
  (∀ i, dot (k.copy i) = false)

/-! ## 2. What is the IronwoodJoinSplit statement?

The primary input is a public statement `s` encoded as 200 bytes `x`.
The auxiliary input is the private witness `t`, a transfer with a spending
key, two inputs and two outputs.

In `lean/Spec/RecoveryJoinSplit.lean`, `transferRules` checks keys, balance,
membership, nullifiers and commitments. `Sequential.defined` requires all
five Sinsemilla hashes to be defined.

[IronwoodJoinSplit statement](https://zcash.github.io/pqzcash/interim-pq-protocol/shielded/ironwood-joinsplit.html#the-statement) -/

abbrev IronwoodJoinSplit.AuxiliaryInput := Transfer

def IronwoodJoinSplit.Satisfies (x : Public) (t : IronwoodJoinSplit.AuxiliaryInput) : Prop :=
  Opens x t

theorem IronwoodJoinSplit.satisfies_iff (x : Public) (t : IronwoodJoinSplit.AuxiliaryInput) :
    IronwoodJoinSplit.Satisfies x t ↔ ∃ s : Statement, s.encode = x ∧
      transferRules Orchard.parameters s t ∧ Sequential.defined Orchard.parameters s t :=
  Iff.rfl

/-! ## 3. When is a circuit faithful to the specification?

A single decoder must meet both conditions for every public input `x`.

* Soundness. Every satisfying bit assignment decodes to a valid transfer for `x`.
* Completeness. Every valid transfer for `x` has a satisfying assignment that
  decodes back to that transfer. -/

/-- Encode 1 in 64 bits, then append each byte of `x`, low bit first. -/
def publicInput (x : Public) (j : Fin (64 + 200 * 8)) : Bool :=
  if j.val < 64 then decide (j.val = 0)
  else
    let i := j.val - 64
    (x[i / 8]'(by omega)).toBitVec.getLsbD (i % 8)

structure CheckedCircuit (k : R1CS (64 + 200 * 8)) where
  decode : k.Witness → IronwoodJoinSplit.AuxiliaryInput
  sound : ∀ x w, k.Satisfies (publicInput x) w →
    IronwoodJoinSplit.Satisfies x (decode w)
  complete : ∀ x t, IronwoodJoinSplit.Satisfies x t →
    ∃ w, k.Satisfies (publicInput x) w ∧ decode w = t

/-! ## 4. Is the Recovery circuit faithful to the specification?

Yes. For the certified Recovery matrices, `circuit_sound` and `circuit_complete`
prove both directions in `verification/Review/Proof/Circuit.lean`.
`circuit_iff` states the result in terms of witness existence.

`decode` unpacks a transfer already present in the witness. The certified
layout fixes where to read the spending key, two input notes and two output
notes. For each input, the decoder assembles its position from 32 direction
bits and copies the 32 sibling hashes. It performs no search or hashing.
See `TransferProof.transfer` in `lean/Proofs/Transaction/Transfer.lean`.

342 fixed 64-bit words suffice. Four hold the key. Each input uses 18 for
the note and 130 for its path, and each output uses 21. `decode_from_words`
proves that assignments agreeing on these words decode identically.
This bounds the witness data needed. It gives no runtime bound.

Two more imports identify the circuit. Counts here cover the functions
and types used directly in each file.

* `Review.Key` (11 lines) supplies the matrices and their indexing.
* `Proofs.Recovery.Check` (21 lines) loads the certified layout and checks
  its encoding against `circuits/recovery.iwk` byte for byte at runtime.

Following `circuit_sound` through the certificate, matrices and decoder
reaches 4,028 definition lines in total, including the specification.
This separate count excludes the parameter tables and runtime file check. -/

def loadRecovery := checkedDimensions "circuits/recovery.iwk"

/-- Give each gate and each copy equation a single index in its own matrix. -/
noncomputable def Key.r1cs (k : Key) : R1CS (64 + 200 * 8) where
  witnessBits := Ironwood.Composition.N * 128
  publicFits := by decide
  constraints := 64 * 2^21
  copies := 64 * 2^17
  a := linearize k.a
  b := linearize k.b
  c := linearize k.c
  copy := linearize k.copy

/-- `checkedCircuit` supplies the decoder and both proofs for these matrices. -/
abbrev RecoveryBridge {C : Ironwood.R1CS.ChipCircuit} (cert : Ironwood.Boundary.Certified C) :=
  CheckedCircuit (key cert.dimensions).r1cs

end Review
