import Init.Data.BitVec.Bitblast
import Lean.Elab.Tactic.Omega

namespace Ironwood.R1CS.Circuit.JoinSplit

/-- The Boolean equations in BodyBuilder.checkAdd. The XOR of the three bits
at a position recovers its incoming carry. -/
def addEquations (x y s : BitVec w) : Prop :=
  let carryAt := fun i => (x.getLsbD i ^^ y.getLsbD i) ^^ s.getLsbD i
  carryAt 0 = false ∧ ∀ i, i+1 < w →
    ((x.getLsbD i ^^ y.getLsbD i) && (y.getLsbD i ^^ s.getLsbD i)) =
      (x.getLsbD i ^^ carryAt (i+1))

private theorem gate (x y s k : Bool) :
    ((x ^^ y) && (y ^^ s)) = (x ^^ k) ↔
      k = Bool.atLeastTwo x y ((x ^^ y) ^^ s) := by
  cases x <;> cases y <;> cases s <;> cases k <;> decide

/-- Soundness and completeness of the bit equations at every positive width. -/
theorem addEquations_iff (hw : 0 < w) (x y s : BitVec w) :
    addEquations x y s ↔ s = x + y := by
  let carryAt := fun i => (x.getLsbD i ^^ y.getLsbD i) ^^ s.getLsbD i
  have decode (a b c d : Bool) : (((a ^^ b) ^^ c) = d) ↔ c = (a ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  constructor
  · rintro ⟨zero, step⟩
    have carries (i : Nat) (hi : i < w) : carryAt i = BitVec.carry i x y false := by
      induction i with
      | zero => exact zero.trans BitVec.carry_zero.symm
      | succ i ih => exact ((gate ..).mp (step i hi)).trans (by
          rw [BitVec.carry_succ, ← ih (by omega)])
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_add hi]
    exact (decode ..).mp (carries i hi)
  · rintro rfl
    have carries (i : Nat) (hi : i < w) :
        ((x.getLsbD i ^^ y.getLsbD i) ^^ (x+y).getLsbD i) = BitVec.carry i x y false :=
      (decode ..).mpr (BitVec.getLsbD_add hi x y)
    refine ⟨(carries 0 hw).trans BitVec.carry_zero, ?_⟩
    intro i hi
    apply (gate ..).mpr
    exact (carries (i+1) hi).trans (by rw [carries i (by omega), BitVec.carry_succ])

end Ironwood.R1CS.Circuit.JoinSplit
