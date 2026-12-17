import Rust.Simd
import Rust.ProbeDraw
import Ironwood.Outer.Wire

/-! The fold projects inherited evaluations by removing their leading
coordinate. The slopes and the ordinary target use the very same draw. -/
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128
open DriftLab Binary Folding
open Native (xor_eq mul_ok)
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace Fold
variable {m n k : ℕ}

theorem target {s : Shape} (h : Outer.Wire.Fold F128 s n) (t r : F128) :
    sumcheck.evaluate_linear_round t h.constant h.quadratic r =
      ok ((Outer.Wire.expand h).1.1.atPoint t r) := by
  rw [Outer.Wire.evaluate]
  simp only [sumcheck.evaluate_linear_round,xor_eq,mul_ok,bind_ok]

def Packed (e : outer.probes.Evaluation) (a : Evaluation F128 m n) :=
  e.point.val = Wire.coordinates a.point ∧ e.value = a.value

private theorem remove {p : alloc.vec.Vec F128} {a : Evaluation F128 m (n+1)}
    (point : p.val = Wire.coordinates a.point) :
    alloc.vec.Vec.remove alloc.alloc.Global p 0#usize ⦃ y =>
      y.1 = a.point.1 0 ∧ y.2.val = Wire.coordinates (suffix a) ⦄ := by
  have list : p.val = a.point.1 0 :: Wire.coordinates (suffix a) := by
    rw [point,Wire.coordinates,List.ofFn_succ]; rfl
  unfold alloc.vec.Vec.remove
  rw [dite_eq_left (by rw [list,List.length_cons]; change 0 < _ + 1; omega)]
  apply (spec_ok _).mpr
  simp only [alloc.vec.Vec.from_val,list]
  constructor <;> rfl

def All (v : Slice outer.probes.Evaluation) (a : Fin k → Evaluation F128 m n) :=
  v.val.length = k ∧ ∀ j : Fin k, ∃ e, v.val[j.val]? = some e ∧ Packed e (a j)

theorem project (v : Slice outer.probes.Evaluation) (a : Fin k → Evaluation F128 m (n+1))
    (input : All v a) (r : F128) (ds : Slice F128) (d : Fin k → F128)
    (slopes : ds.val = List.ofFn d) :
    outer.probes.project_evaluations v r ds ⦃ out => All out (fun j => (a j).advance (d j) r) ⦄ := by
  have size : ds.val.length = k := by rw [slopes,List.length_ofFn]
  unfold outer.probes.project_evaluations
  have len := input.1
  step
  unfold outer.probes.project_evaluations_loop
  apply loop.spec_decr_nat (fun p => k - p.2.val) (fun p =>
    p.1.val.length = k ∧ p.2.val ≤ k ∧ ∀ j : Fin k, ∃ e, p.1.val[j.val]? = some e ∧
      if j.val < p.2.val then Packed e ((a j).advance (d j) r) else Packed e (a j))
  · rintro ⟨xs,i⟩ ⟨sz,le,inv⟩
    dsimp only at *
    simp only [outer.probes.project_evaluations_loop.body]
    split
    · have lt : i.val < k := by scalar_tac
      let j : Fin k := ⟨i.val,lt⟩
      obtain ⟨e,atI,rep⟩ := inv j
      rw [ite_eq_right (Nat.lt_irrefl i.val)] at rep
      step as ⟨x,back,hx,hback⟩
      have same : x = e := by
        rw [List.getElem?_eq_getElem (by omega),← hx] at atI
        exact Option.some.inj atI
      rw [same]
      apply spec_bind (remove (a := a j) rep.1)
      rintro ⟨first,tail⟩ ⟨hf,ht⟩
      dsimp only at hf ht
      simp only [xor_eq,mul_ok,bind_ok]
      step as ⟨s,hs⟩
      step as ⟨i',inc⟩
      subst back
      refine ⟨by simp [sz],by omega,?_,by omega⟩
      intro l
      rw [Slice.set_val_eq]
      by_cases eq : l = j
      · subst l
        rw [List.getElem?_set_self (by omega)]
        refine ⟨_,rfl,?_⟩
        rw [ite_eq_left (show j.val < i'.val by change i.val < _; omega)]
        refine ⟨ht,?_⟩
        have hd : s = d j := by simp [hs,slopes,j]
        simp only [Outer.Wire.inherited,hf,hd,rep.2]
      · have ne : l.val ≠ i.val := fun h => eq (Fin.ext h)
        rw [List.getElem?_set_ne (by omega)]
        have iff : l.val < i'.val ↔ l.val < i.val := by omega
        simp only [iff]
        exact inv l
    · have done : i.val = k := by scalar_tac
      apply (spec_ok _).mpr
      exact ⟨sz,fun j => by simpa only [done,j.isLt,ite_true] using inv j⟩
  · exact ⟨len,Nat.zero_le _,fun j => by simpa using input.2 j⟩

end Fold
end Ironwood.Verifier.Rust
