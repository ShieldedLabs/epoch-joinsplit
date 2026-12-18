import Rust.Deferred

/-! Move each fold from the coefficient table onto the final word.
The number of remaining challenges determines the split into low
coordinates (an equality weight) and high coordinates (a word index). -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open epoch_joinsplit.field.gf128 Drift Binary
open Drift.Address
set_option maxHeartbeats 700000
variable {n m k : ℕ}

def spread (r : Fin k → F128) (a : Cube 7 F128) (b : Bits (k+7)) :=
  basis r (fun i => b (Fin.castAdd 7 i)) * a (fun j => b (Fin.natAdd k j))

def test (r : Fin k → F128) (a : Cube 7 F128) (dim : n+m = k+7) : Table F128 m n :=
  fun i j => spread r a (Fin.append i j ∘ Fin.cast dim.symm)

theorem spread_append (r : Fin k → F128) (a : Cube 7 F128) (i : Bits k) (j : Bits 7) :
    spread r a (Fin.append i j) = basis r i * a j := by simp [spread]

private theorem cons (z : F128) (r : Fin k → F128) (a : Cube 7 F128) (dim : n+m = k+7)
    (b : Bool) (i : Bits n) (j : Bits m) :
    test (Fin.cons z r) a (by omega : n+1+m = k+1+7) (Fin.cons b i) j =
      (if b then z else 1-z) * test r a dim i j := by
  let p : Bits (k+7) := Fin.append i j ∘ Fin.cast dim.symm
  have eq : (Fin.append (Fin.cons b i) j ∘ Fin.cast (by omega : k+1+7 = n+1+m)) =
      (Fin.cons b p : Bits (k+1+7)) := by
    rw [Fin.append_cons]
    funext t
    refine Fin.cases ?_ (fun u => ?_) t
    · simp
    · simp [p]
  simp only [test,eq,spread,basis,Fin.prod_univ_succ]
  have shift (t : Fin 7) : Fin.natAdd (k+1) t = (Fin.natAdd k t).succ := by
    ext; simp; omega
  simp only [shift]
  change ((if (Fin.cons b p : Bits (k+7+1)) 0 then _ else _) *
    ∏ t : Fin k, if (Fin.cons b p : Bits (k+7+1)) (Fin.castAdd 7 t).succ then _ else _) *
    a (fun t => (Fin.cons b p : Bits (k+7+1)) (Fin.natAdd k t).succ) = _
  simp only [Fin.cons_zero,Fin.cons_succ,p,Function.comp_apply,mul_assoc]

theorem adjoint (z : F128) (w : Table F128 m (n+1)) (r : Fin k → F128)
    (a : Cube 7 F128) (dim : n+m = k+7) :
    Outer.Equation.dot (Binary.fold z w) (test r a dim) =
      Outer.Equation.dot w (test (Fin.cons z r) a (by omega)) := by
  let t := test (Fin.cons z r) a (by omega : n+1+m = k+1+7)
  change (∑ i, ∑ j, Binary.fold z w i j * test r a dim i j) = ∑ i, ∑ j, w i j * t i j
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    (fun x => ∑ j, w (Fin.cons x.1 x.2) j * t (Fin.cons x.1 x.2) j)
    _ (fun _ => rfl),Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [t,cons z r a dim,Binary.fold,side]
  ring

theorem terminal_test (a : Table F128 7 0) :
    test (k := 0) Fin.elim0 (a Fin.elim0) rfl = a := by
  funext i j
  rw [Subsingleton.elim i (Fin.elim0 : Bits 0)]
  simp [test,spread,basis]

theorem column_test (r : Fin k → F128) (a : Cube 7 F128) :
    test r a (by omega : 0+(k+7) = k+7) Fin.elim0 = spread r a := by
  funext j
  simp [test]
  rfl

theorem test_split (r : Fin k → F128) (a : Cube 7 F128) (dim : n+m = k+7) :
    (Outer.Link.splitColumn F128 n m).symm (test r a dim) =
      test r a (by omega : 0+(n+m) = k+7) := by
  funext i p
  change spread r a (Fin.append (fun j => p (Fin.castAdd m j)) (fun j => p (Fin.natAdd n j))
    ∘ Fin.cast dim.symm) = _
  rw [Subsingleton.elim i (Fin.elim0 : Bits 0)]
  simp [test,Fin.append_castAdd_natAdd]
  rfl

private theorem pulled_append (a : Cube 7 F128) (r : Fin 13 → F128) (i : Bits 13) (j : Bits 7) :
    pulled (List.ofFn (a ∘ (Drift.Coding.index 7).symm)) (List.ofFn r) (flat i j) =
      basis r i * a j := by
  have bound : (Drift.Coding.index 13 i).val < 8192 := (Drift.Coding.index 13 i).isLt
  have div : flat i j / 8192 = (Drift.Coding.index 7 j).val := by unfold flat; omega
  have rem : flat i j % 8192 = (Drift.Coding.index 13 i).val := by unfold flat; omega
  rw [pulled,MaskRuns.pull,div,rem,Native.Equality.basis_eq,mul_comm]
  have get {t} (f : Fin t → F128) (b : Fin t) : Native.lookup (List.ofFn f) b.val = f b := by
    simp [Native.lookup]
  simp only [get,Function.comp_apply,Equiv.symm_apply_apply]

theorem initial_test (a : Cube 7 F128) (r : Fin 13 → F128) :
    test r a (by decide : 4+16 = 13+7) =
      fun i j => pulled (List.ofFn (a ∘ (Drift.Coding.index 7).symm)) (List.ofFn r) (flat i j) := by
  have eq (b : Bits 20) : spread r a b =
      pulled (List.ofFn (a ∘ (Drift.Coding.index 7).symm)) (List.ofFn r) (flat Fin.elim0 b) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := (Fin.appendEquiv 13 7).surjective b
    change spread r a (Fin.append i j) =
      pulled (List.ofFn (a ∘ (Drift.Coding.index 7).symm)) (List.ofFn r) (flat Fin.elim0 (Fin.append i j))
    rw [append,spread_append,pulled_append]
  funext i j
  rw [← append i j,← eq]
  rfl

end Ironwood.Verifier.Rust.Fold
