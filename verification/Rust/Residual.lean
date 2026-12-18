import Rust.Back
import Rust.FoldValue
import Rust.Equality
import Boundary.Equations

/-! Each of the 32 equations holds precisely when the full vector,
including the 96 transmitted values, satisfies the corresponding probe. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
open Drift Binary Ironwood.Outer.Terminal
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

abbrev Probe := Evaluation F128 7 0

def weights (a : Probe) := List.ofFn fun i : Fin 128 =>
  basis a.point.2 ((Drift.Coding.index 7).symm i)

theorem table {e : outer.probes.Evaluation} {a : Probe} (packed : Fold.Packed e a) :
    epoch_joinsplit.eq.eq_table_boolean e.point.deref ⦃ v => v.val = weights a ⦄ := by
  let r (k : ℕ) := if h : k < 7 then a.point.2 ⟨k,h⟩ else 0
  have point : e.point.deref.val = List.ofFn a.point.2 := by
    simp [alloc.vec.Vec.deref,packed.1,Wire.coordinates]
  have len : e.point.deref.val.length = 7 := by rw [point,List.length_ofFn]
  apply spec_mono (Native.Equality.table _ r (by rw [len]; decide) ?_)
  · intro v data
    rw [len] at data
    apply List.ext_getElem (by simp [data.1,weights])
    intro k hk hk'
    let i : Fin 128 := ⟨k,by simpa [weights] using hk'⟩
    have h := Native.Equality.basis_eq r ((Drift.Coding.index 7).symm i)
    rw [Equiv.apply_symm_apply] at h
    have eq : (fun j : Fin 7 => r j.val) = a.point.2 := by funext j; simp [r]
    rw [eq] at h
    simp only [data.2 k hk,weights,List.getElem_ofFn]
    exact h
  · intro k hk
    have lt : k < 7 := by rwa [len] at hk
    simp only [point,List.getElem_ofFn,r,dite_eq_left lt]

theorem joined (u : Head F128) (v : Tail F128) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  rw [List.ofFn_add]
  have left (i : Fin 32) :
      Fin.append u v (Fin.castLE (Nat.le_add_right _ 96) i) = u i := Fin.append_left _ _ i
  simp only [left,Fin.append_right]

theorem total (a : Probe) (u : Head F128) (v : Tail F128) :
    (products (weights a) (List.ofFn u ++ List.ofFn v)).sum =
      Binary.eval a.point (join u v) := by
  have data : products (weights a) (List.ofFn u ++ List.ofFn v) =
      List.ofFn (fun i : Fin 128 => basis a.point.2 ((Drift.Coding.index 7).symm i) *
        Fin.append u v i) := by
    rw [← joined]
    apply List.ext_getElem
    · simp [products,weights]
    · intro k hk hg; simp [products,weights]
  rw [data,List.sum_ofFn,Binary.eval]
  conv_rhs => rw [Fintype.sum_unique]
  erw [← (Drift.Coding.index 7).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply,Binary.weight,join]
  have empty (i : Bits 0) : basis a.point.1 i = 1 := by simp [basis]
  rw [empty,one_mul]
  rfl

def residualLine (a : Probe) (v : Tail F128) :=
  (weights a).take 32 ++ [a.value + (products ((weights a).drop 32) (List.ofFn v)).sum]

theorem residual_size (a : Probe) (v : Tail F128) : (residualLine a v).length = 33 := by
  simp [residualLine,weights]

theorem residual {a : Probe} {v : Tail F128} {w : Line} (line : w.val = residualLine a v)
    (u : Head F128) :
    eval (coeff w) (augment u) = 0 ↔ a.holds (join u v) := by
  have size : (weights a).length = 128 := by simp [weights]
  have first : ((weights a).take 32).length = 32 := by simp [size]
  have val := total a u v
  rw [← List.take_append_drop 32 (weights a),products,List.zipWith_append
    (by simp [first]),List.sum_append] at val
  rw [augmented (by rw [line,residual_size])]
  simp only [line,residualLine,List.take_append_of_le_length first.ge,List.take_take,
    Nat.min_self,List.getElem_append_right first.le,first,Nat.sub_self,List.getElem_cons_zero]
  rw [Evaluation.holds,← val,add_comm a.value,← add_assoc,CharTwo.add_eq_zero]
  rfl

end Ironwood.Verifier.Rust.Gauss
