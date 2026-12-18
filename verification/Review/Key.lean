import Boundary.Circuit

/-! The verifier and the circuit review use the same matrices. Only the
public prefix depends on the statement, so any bytes give the same key. -/
noncomputable section
namespace Review
open Drift Ironwood Boundary Composition

abbrev Matrix (n : ℕ) := Fin 64 → Binary.Bits n → List (Fin (N*128))
structure Key where
  -- For each gate the three lists select bits to XOR for A, B and C in A·B = C.
  (a b c : Matrix 21)
  copy : Matrix 17

def matrices (I : Circuit) : Key := ⟨I.a,I.b,I.c,I.copy⟩

def key {C : R1CS.ChipCircuit} (d : Dimensions C) : Key :=
  matrices (binary d (Vector.replicate 200 0))

namespace Key

/-- Number the gate equations first, followed by the copy equations. -/
abbrev Index (n : Nat) := Fin 64 × Binary.Bits n

def linearIndex (n : Nat) : Index n ≃ Fin (64 * 2^n) :=
  (Equiv.prodCongr (Equiv.refl _) (Coding.index n)).trans finProdFinEquiv

def constraintIndex :
    (Index 21 ⊕ Index 17) ≃ Fin (64 * 2^21 + 64 * 2^17) :=
  (Equiv.sumCongr (linearIndex 21) (linearIndex 17)).trans finSumFinEquiv

def combine (gates : Matrix 21) (copies : Matrix 17) :=
  Sum.elim (Function.uncurry gates) (Function.uncurry copies) ∘ constraintIndex.symm

end Key
end Review
