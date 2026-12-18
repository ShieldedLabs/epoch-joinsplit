import Security.Opening
import Proofs.Recovery.Check
import Review.Key

/-! # Circuit correctness

Sections 1–3 state the mathematical contract. Section 4 selects the Recovery
artifact and specializes that contract to its constraints. -/
namespace Review
open Ironwood.Security RecoveryJoinSplit

/-! ## 1. Binary R1CS

The first p witness bits are public. Addition is XOR and multiplication is AND. -/

structure R1CS (p : Nat) where
  witnessBits : Nat
  publicFits : p ≤ witnessBits
  constraints : Nat
  -- Each list selects the witness bits to XOR in one linear form.
  (a b c : Fin constraints → List (Fin witnessBits))

abbrev R1CS.Witness {p : Nat} (k : R1CS p) :=
  Fin k.witnessBits → Bool

def R1CS.Satisfies {p : Nat} (k : R1CS p) (x : Fin p → Bool) (w : k.Witness) : Prop :=
  let dot := fun indices => List.foldr (fun j b => w j ^^ b) false indices
  (∀ j : Fin p, w (j.castLE k.publicFits) = x j) ∧
  (∀ i, (dot (k.a i) && dot (k.b i)) = dot (k.c i))

/-! ## 2. JoinSplit specification

Opens is the same predicate used by the proof system. This equality holds
by definition. Follow transferRules and Sequential.defined in
Spec/RecoveryJoinSplit.lean for the transaction rules and the five hashes. -/
theorem opens_iff (x : Public) (t : Transfer) :
    Opens x t ↔ ∃ s : Statement, s.encode = x ∧
      transferRules Orchard.parameters s t ∧ Sequential.defined Orchard.parameters s t :=
  Iff.rfl

/-! ## 3. Witness bridge -/
/-- The 64-bit integer one, then the statement bytes, low bit first. -/
def publicInput (x : Public) (j : Fin (64 + 200 * 8)) : Bool :=
  if j.val < 64 then decide (j.val = 0)
  else
    let i := j.val - 64
    (x[i / 8]'(by omega)).toBitVec.getLsbD (i % 8)

structure CheckedCircuit (key : R1CS (64 + 200 * 8)) where
  decode : key.Witness → Transfer
  -- Every satisfying witness opens the same public statement.
  sound : ∀ x w, key.Satisfies (publicInput x) w → Opens x (decode w)
  -- Every valid transfer has a witness that decodes back to that transfer.
  complete : ∀ x t, Opens x t → ∃ w, key.Satisfies (publicInput x) w ∧ decode w = t

/-! ## 4. Recovery circuit

The checker compiles JoinSplit.compiledRecovery, certifies its layout and
requires its serialization to match the entire file before returning. -/
open Ironwood.Boundary

def loadRecovery := checkedDimensions "circuits/recovery.iwk"

noncomputable section
open Ironwood

open Key in
/-- A copy parity D·w = 0 becomes the rank-one equation 0 · 0 = D·w.
Both kinds of constraint use the original witness with no extra bits. -/
def Key.r1cs (k : Key) : R1CS (64 + 200 * 8) where
  witnessBits := Composition.N * 128
  publicFits := by decide
  constraints := 64 * 2^21 + 64 * 2^17
  a := combine k.a (fun _ _ => [])
  b := combine k.b (fun _ _ => [])
  c := combine k.c k.copy

/-- Review/Proof/Circuit.lean constructs this bridge in checkedCircuit.
Both loadCircuit and the proof system use the certificate from loadRecovery. -/
abbrev RecoveryBridge {C : Ironwood.R1CS.ChipCircuit} (cert : Certified C) :=
  CheckedCircuit (key cert.dimensions).r1cs

end
end Review
