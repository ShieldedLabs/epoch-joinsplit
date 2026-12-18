import Security.Opening
import Proofs.Recovery.Check
import Review.Key

/-! # Recovery JoinSplit

A circuit witness is a vector of bits. A specification witness is a transfer.
Both describe the same 200 public bytes. -/
namespace Review
open Ironwood.Security RecoveryJoinSplit

/-! ## 1. Binary R1CS with linear copy constraints

The first p witness bits are public. Each list selects bits to XOR.
A copy list must XOR to zero. For example, [i, j] requires w i = w j. -/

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

/-! ## 2. JoinSplit specification

The private transfer contains the spending key, two inputs and two outputs.
It must open a statement that encodes to exactly the public bytes x. -/

abbrev Spec.Witness := Transfer

def Spec.Satisfies (x : Public) (t : Spec.Witness) : Prop :=
  Opens x t

theorem opens_iff (x : Public) (t : Spec.Witness) :
    Spec.Satisfies x t ↔ ∃ s : Statement, s.encode = x ∧
      transferRules Orchard.parameters s t ∧ Sequential.defined Orchard.parameters s t :=
  Iff.rfl

/-! ## 3. Witness bridge

The circuit's public prefix is the 64-bit integer one followed by x, low bit first.
The decoder reads only the witness and preserves the public statement. -/

def publicInput (x : Public) (j : Fin (64 + 200 * 8)) : Bool :=
  if j.val < 64 then decide (j.val = 0)
  else
    let i := j.val - 64
    (x[i / 8]'(by omega)).toBitVec.getLsbD (i % 8)

structure CheckedCircuit (k : R1CS (64 + 200 * 8)) where
  decode : k.Witness → Spec.Witness
  sound : ∀ x w, k.Satisfies (publicInput x) w → Spec.Satisfies x (decode w)
  complete : ∀ x t, Spec.Satisfies x t → ∃ w, k.Satisfies (publicInput x) w ∧ decode w = t

/-! ## 4. Recovery circuit

The checker requires a byte-for-byte match with the certified layout.
Each of its four matrices keeps its own equations. -/

def loadRecovery := checkedDimensions "circuits/recovery.iwk"

noncomputable def Key.r1cs (k : Key) : R1CS (64 + 200 * 8) where
  witnessBits := Ironwood.Composition.N * 128
  publicFits := by decide
  constraints := 64 * 2^21
  copies := 64 * 2^17
  a := linearize k.a
  b := linearize k.b
  c := linearize k.c
  copy := linearize k.copy

/-- Review/Proof/Circuit.lean proves both directions for these matrices. -/
abbrev RecoveryBridge {C : Ironwood.R1CS.ChipCircuit} (cert : Ironwood.Boundary.Certified C) :=
  CheckedCircuit (key cert.dimensions).r1cs

end Review
