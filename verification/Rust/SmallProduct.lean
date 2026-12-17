import Rust.Convolution

/-! The four-by-four leaf of every Karatsuba product accumulates
into the incoming cleared slice. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 850000
set_option maxRecDepth 4800

def Reads (xs : List F128) (n : ℕ) (a : Coeff) :=
  xs.length = n ∧ ∀ i (hi : i < xs.length), xs[i] = a i

def Holds (xs : List UnredAcc) (n : ℕ) (z : Coeff) :=
  xs.length = n ∧ ∀ i (hi : i < xs.length), Represents xs[i] (z i)

theorem write {xs : List UnredAcc} {n i : ℕ} {a b : Coeff}
    (before : Holds xs n a) {u : UnredAcc} (at_i : Represents u (b i))
    (same : ∀ k, k < n → i ≠ k → a k = b k) : Holds (xs.set i u) n b := by
  refine ⟨by rw [List.length_set,before.1],?_⟩
  intro j hj
  rw [List.length_set] at hj
  by_cases hit : i = j
  · subst j
    rw [List.getElem_set_self]; exact at_i
  rw [List.getElem_set_ne hit,← same j (hj.trans_eq before.1) hit]
  exact before.2 j hj

abbrev Kernel := Slice F128 → Slice F128 → Slice UnredAcc → Result (Slice UnredAcc)

def Product (n : ℕ) (mul : Kernel) :=
  ∀ {a b : Coeff} {u v : Slice F128} {out : Slice UnredAcc},
    Reads u.val n a → Reads v.val n b → Holds out.val (2*n) 0 →
      mul u v out ⦃ s => Holds s.val (2*n) (prodAt n a b) ⦄

variable {a b : Coeff} {u v : Slice F128} {out : Slice UnredAcc}

private def partialSum (a b : Coeff) (i j k : ℕ) :=
  (∑ r ∈ range i, ∑ s ∈ range 4, term a b k r s) + ∑ s ∈ range j, term a b k i s

private theorem accumulate (input : Reads v.val 4 b) (i : Usize) (small : i.val < 4)
    (init : Holds out.val 8 (partialSum a b i.val 0)) :
    times4_unred_loop0_loop0 v out i (a i.val) 0#usize
      ⦃ s => Holds s.val 8 (partialSum a b (i.val+1) 0) ⦄ := by
  unfold times4_unred_loop0_loop0
  apply loop.spec_decr_nat (fun s => 4 - s.2.val)
    (fun s => s.2.val ≤ 4 ∧ Holds s.1.val 8 (partialSum a b i.val s.2.val))
  · rintro ⟨s,j⟩ ⟨le,h⟩
    dsimp only at le h
    simp only [times4_unred_loop0_loop0.body]
    split
    · rename_i lt
      have len := h.1
      have len' := input.1
      step as ⟨k,hk⟩
      step
      step as ⟨f,hf⟩
      rw [hf,input.2]
      rw [ua_post]
      apply spec_bind (mac (h.2 k.val (by scalar_tac)) _ _)
      intro z hz
      step as ⟨j',hj⟩
      rw [hj,index_mut_back_post,Slice.set_val_eq]
      refine ⟨by scalar_tac,write h ?_ ?_,by scalar_tac⟩
      · simpa only [partialSum,sum_range_succ _ j.val,term,hk,ite_true,add_assoc] using hz
      intro m _ ne
      rw [partialSum,partialSum,sum_range_succ _ j.val]
      simp only [term,ite_eq_right (show i.val+j.val ≠ m by omega),add_zero]
    · simp only [spec_ok]
      rw [show j.val = 4 by scalar_tac] at h
      rw [show partialSum a b (i.val+1) 0 = partialSum a b i.val 4 by
        funext m; simp only [partialSum,sum_range_succ _ i.val,range_zero,sum_empty,add_zero]]
      exact h
  · exact ⟨by scalar_tac,init⟩

theorem four : Product 4 times4_unred := by
  intro a b u v out first second init
  unfold times4_unred times4_unred_loop0
  apply loop.spec_decr_nat (fun s => 4 - s.2.val)
    (fun s => s.2.val ≤ 4 ∧ Holds s.1.val 8 (partialSum a b s.2.val 0))
  · rintro ⟨s,i⟩ ⟨le,h⟩
    dsimp only at le h
    simp only [times4_unred_loop0.body]
    split
    · rename_i lt
      have size := first.1
      step as ⟨x,hx⟩
      rw [hx,first.2]
      apply spec_bind (accumulate second i (by scalar_tac) h)
      intro r hr
      step as ⟨j,hj⟩
      rw [hj]
      exact ⟨by scalar_tac,hr,by scalar_tac⟩
    · simp only [spec_ok]
      rw [show i.val = 4 by scalar_tac] at h
      rw [show partialSum a b 4 0 = prodAt 4 a b by
        funext m; simp only [partialSum,range_zero,sum_empty,add_zero,prodAt]] at h
      exact h
  · refine ⟨by dsimp; decide,?_⟩
    change Holds out.val 8 (partialSum a b 0 0)
    rw [show partialSum a b 0 0 = 0 by funext m; simp [partialSum]]
    exact init

end Ironwood.Verifier.Rust.Native.Convolution
