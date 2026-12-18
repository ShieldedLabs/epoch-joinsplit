import Review.Proof.Verifier
import Boundary.Witness
import Proofs.Recovery.Check

/-! Matrix satisfaction and the JoinSplit opening predicate for the same checked key. -/
noncomputable section
namespace Review
open Drift Ironwood Boundary
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 400000

/-- Read the same four binary matrices as the verifier. -/
def Key.Satisfies (k : Key) (x : Security.Public) (w : Flat) :=
  (∀ j : Fin (Composition.N*128), j.val < 26*64 → w j = publicBits x j) ∧
  (∀ i j, (Ironwood.BinaryR1CS.parity w (k.a i j) && Ironwood.BinaryR1CS.parity w (k.b i j)) = Ironwood.BinaryR1CS.parity w (k.c i j)) ∧
  ∀ i j, Ironwood.BinaryR1CS.parity w (k.copy i j) = false

variable {C : R1CS.ChipCircuit} (dims : Dimensions C)
variable (x : Security.Public) (w : Flat)

open Composition Inner in
theorem satisfies_iff (width : C.publicWords = 26) :
    (key dims).Satisfies x w ↔
      C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) (Boundary.words dims w) := by
  let v := Frobenius.pack gf128TraceBasis w
  have bits_eq : bits v = w := Frobenius.unpack_pack gf128TraceBasis w
  constructor
  · rintro ⟨pub,gates,copies⟩
    have ok : Solves (binary dims x) v := by
      rw [solves_iff,bits_eq]
      refine ⟨⟨?_,?_⟩,gates,copies⟩
      · exact (pub ⟨0, by decide⟩ (by decide)).trans (by simp [publicBits])
      · intro j hj
        change j.val ≤ 26*64-1 at hj
        exact (pub j (by omega)).trans (congrFun (publicBits_eq x) j)
    have h := Boundary.satisfies dims width x v ok
    rwa [bits_eq] at h
  intro sat
  have eq : unpackWords (Boundary.words dims w) = w := by
    funext j
    have bound : j.val/64 < C.numWords := by
      have : j.val < 2^20 * 128 := j.isLt
      rw [dims.words]
      omega
    simp only [unpackWords,R1CS.Witness.bit,dite_eq_left bound,Boundary.words]
    rw [R1CS.getLsbD_pack64 _ ⟨j.val%64,by omega⟩]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have h := statement_of_satisfies dims width x _ sat
  rw [eq] at h
  refine ⟨?_,h.2⟩
  intro j hj
  rw [publicBits_eq]
  exact h.1.2.2 j (show j.val ≤ 26*64-1 by omega)

theorem circuit_iff (cert : Certified C) :
    (∃ w, (key cert.dimensions).Satisfies x w) ↔ ∃ t, Security.Opens x t := by
  constructor
  · rintro ⟨v,h⟩
    have sat := (satisfies_iff cert.dimensions x v cert.certificate.publicSize).mp h
    obtain ⟨s,t,_,enc,rules⟩ := Recovery.sound cert.certificate x _ sat
    exact ⟨t,s,enc,rules⟩
  · rintro ⟨t,s,rfl,valid⟩
    obtain ⟨v,sat,_⟩ := Recovery.openingComplete cert.certificate valid
    refine ⟨unpackWords v, (satisfies_iff cert.dimensions _ _ cert.certificate.publicSize).mpr ?_⟩
    rwa [words_unpack]

def loadCircuit : IO {k : Key // ∀ x, (∃ w, k.Satisfies x w) ↔ ∃ t, Security.Opens x t} := do
  let ⟨_,cert⟩ ← checkedDimensions
  return ⟨key cert.dimensions, fun x => circuit_iff x cert⟩

end Review
