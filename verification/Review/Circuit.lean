import Security.Opening
import Proofs.Recovery.Check
import Review.Key

/-! # Recovery JoinSplit

For the same 200 public bytes, do satisfying bit assignments decode to
exactly the transfers allowed by the specification? -/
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

At runtime, `loadRecovery` certifies the compiled circuit and checks that
its encoding matches `circuits/recovery.iwk` byte for byte. -/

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
