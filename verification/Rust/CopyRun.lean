import Rust.Indexed
import Rust.CopySlots

/-! A run multiplies one packed coefficient by the terminal weight at
each relocated witness address and uses the matching equality-table port. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Copy
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.r1cs.copy_walk epoch_joinsplit.frobenius.evaluate
open Convolution (Coeff)
open SwitchBasis (Traversal)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def within (ports : List F128) (capacity : ℕ) : Range :=
  fun p m => p < ports.length ∧ m < capacity

def runSum (uses : ColumnUses) (ports : List F128) (weight : Coeff) (g : F128 → F128) :=
  total uses fun p m => weight m * g (lookup ports p)

variable {W : Type} (fn : core.ops.function.Fn W Usize F128) {w : W}
  {uses : ColumnUses} {ports : Slice F128} {capacity : ℕ} {weight : Coeff}

def Weights (w : W) (capacity : ℕ) (weight : Coeff) :=
  ∀ i : Usize, i.val < capacity → fn.call w i ⦃ z => z = weight i.val ⦄

open CopyRun.Insts PairsCopyRun.fold.closure.Insts in
theorem traversal (checked : Checked (within ports.val capacity) uses)
    (values : Weights fn w capacity weight) :
    Traversal (Epoch_joinsplitFrobeniusEvaluatePairs fn) (uses,ports,w)
      (runSum uses ports.val weight) := by
  intro T step state g add init zero
  apply fold (f := CoreOpsFunctionFnTupleUnredAccUsizeUsizeUnredAcc fn step)
    (step := (state,ports,w)) (R := Represents)
    (g := fun p m => weight m * g (lookup ports.val p)) _ checked zero
  rintro p m ⟨hp,hm⟩ t z ht
  change CoreOpsFunctionFnTupleUnredAccUsizeUsizeUnredAcc.call fn step (state,ports,w) (t,p,m)
    ⦃ r => Represents r (z + weight m.val * g (lookup ports.val p.val)) ⦄
  simp only [CoreOpsFunctionFnTupleUnredAccUsizeUsizeUnredAcc.call]
  step as ⟨x,hx⟩
  apply spec_bind (values m hm)
  rintro _ rfl
  rw [Convolution.get hp,← hx]
  exact add _ _ _ _ ht

theorem copies {s : Switch} {L : F128 →+ F128} (valid : SwitchBasis.Valid s L)
    (start : Usize) (d : Slice F128) (fit : start.val + d.val.length ≤ 128)
    (room : uses.count.val * d.val.length ≤ Usize.max)
    (checked : Checked (within ports.val capacity) uses) (values : Weights fn w capacity weight) :
    Switch.copies fn s start d uses ports w
      ⦃ r => r = runSum uses ports.val weight (SwitchBasis.packed L start.val d.val) ⦄ := by
  simp only [Switch.copies,ColumnUses.len,bind_ok]
  exact SwitchBasis.contract _ valid start d fit uses.count room (traversal fn checked values)

end Ironwood.Verifier.Rust.Native.Copy
