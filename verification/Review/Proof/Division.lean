import Review.Proof.Coefficients

/-! Long division with a variable divisor. Prepare the inverse of its
leading coefficient at its own index. This makes every quotient digit a
dot product at fixed addresses, including the zero divisor case. -/
noncomputable section
namespace Review.Cost
open Ironwood Polynomial
open scoped Classical
variable {U : Type} {l : U → Commitment.History} {g : Bank U}
    {p q r t : U → Poly} {d n : ℕ}

private def pivot (q : Poly) (i : ℕ) : F :=
  if i = q.natDegree then q.leadingCoeff⁻¹ else 0

private theorem pivot_eq (q : Poly) (size : q.natDegree ≤ d) (i : ℕ) :
    pivot q i = if (∀ j ∈ Finset.Ico (i+1) (d+1), q.coeff j = 0) then (q.coeff i)⁻¹ else 0 := by
  have test : (∀ j ∈ Finset.Ico (i+1) (d+1), q.coeff j = 0) ↔ q.natDegree ≤ i := by
    rw [natDegree_le_iff_coeff_eq_zero]
    constructor
    · intro h j hj
      by_cases e : j ≤ d
      · exact h j (Finset.mem_Ico.mpr ⟨hj,Nat.lt_succ_of_le e⟩)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro h j hj
      exact h j (Finset.mem_Ico.mp hj).1
  simp only [test,pivot]
  rcases lt_trichotomy i q.natDegree with h|h|h
  · simp [h.ne,h.not_ge]
  · simp [h]
  · simp [h.le,h.ne',coeff_eq_zero_of_natDegree_lt h]

private theorem prepare (hq : Fits d q) (b : Cost l g q 0) :
    Cost l g (fun x (i : Fin (d+1)) => pivot (q x) i) (4*(d+1)^2) := by
  refine gather (n := 4*(d+1)) ?_ (by rw [Fintype.card_fin]; nlinarith)
  intro i
  have test := zeroes (Finset.Ico (i.val+1) (d+1)) b
  refine ((test.choose (b.coeff i).inv (.fixed 0) .field).pad ?_).rewrite
    (fun x => (pivot_eq _ (hq x) i).symm)
  rw [Nat.card_Ico]
  omega

private theorem digit {q r t : Poly} (hq : q.natDegree ≤ d) (ht : t.natDegree ≤ n)
    (safe : q = 0 → t = 0) (small : q ≠ 0 → r.degree < q.degree) :
    (∑ i : Fin (d+1), pivot q i * (q*t+r).coeff (i.val+n)) = t.coeff n := by
  by_cases z : q = 0
  · simp [safe z,z,pivot]
  let j : Fin (d+1) := ⟨q.natDegree,Nat.lt_succ_of_le hq⟩
  rw [Finset.sum_eq_single j]
  · have lt : r.degree < ↑(q.natDegree+n) := (small z).trans_le
      (degree_le_natDegree.trans (by exact_mod_cast Nat.le_add_right _ _))
    simp [j,pivot,coeff_eq_zero_of_degree_lt lt,
      coeff_mul_add_eq_of_natDegree_le (le_refl _) ht,
      inv_mul_cancel_left₀ (leadingCoeff_ne_zero.mpr z)]
  · intro i _ h
    simp [pivot,show i.val ≠ q.natDegree from fun e => h (Fin.ext e)]
  · simp

private def drop (t : Poly) (n : ℕ) := t - monomial n (t.coeff n)

private theorem lower (t : Poly) (ht : t.natDegree ≤ n+1) : (drop t (n+1)).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [drop,coeff_sub]
  by_cases eq : i = n+1
  · rw [eq,coeff_monomial_same,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_monomial,Finsupp.single_eq_of_ne eq,sub_zero]

private theorem subtract (n : ℕ) (hq : Fits d q) (hr : Fits d r) (ht : Fits d t)
    (den : Cost l g q 0) (num : Cost l g (fun x => q x * t x + r x) 0)
    (head : Cost l g (fun x => (t x).coeff n) 0) (hn : n ≤ d) :
    Cost l g (fun x => q x * drop (t x) n + r x) (2*d+1) := by
  have bound : Fits (2*d) (fun x => q x * drop (t x) n + r x) := by
    intro x
    refine (natDegree_add_le _ _).trans (max_le ?_ ((hr x).trans (by omega)))
    have sm := (natDegree_sub_le (t x) (monomial n ((t x).coeff n))).trans
      (max_le (ht x) ((natDegree_monomial_le _).trans hn))
    exact natDegree_mul_le.trans (by rw [two_mul]; exact Nat.add_le_add (hq x) sm)
  rw [← Nat.mul_one (2*d+1)]
  refine array bound fun i _ => ?_
  have e (x : U) : (q x * drop (t x) n + r x).coeff i =
      (if n ≤ i then (q x).coeff (i-n) else 0) * (t x).coeff n + (q x*t x+r x).coeff i := by
    rw [drop,mul_sub,sub_add_eq_add_sub,coeff_sub,← C_mul_X_pow_eq_monomial,← mul_assoc,
      coeff_mul_X_pow',coeff_mul_C,CharTwo.sub_eq_add,add_comm]
    split <;> simp
  simp only [e]
  split
  · exact (den.coeff _).fma head (num.coeff _)
  · exact (Cost.fixed 0).fma head (num.coeff _)

private theorem restore (n : ℕ) (ht : Fits n t)
    (tail : Cost l g (fun x => drop (t x) n) 0)
    (head : Cost l g (fun x => (t x).coeff n) 0) : Cost l g t 0 := by
  refine (array (n := 0) ht ?_).pad (by simp)
  intro i hi
  by_cases e : i = n
  · exact e.symm ▸ head
  · refine (tail.coeff i).rewrite ?_
    intro x
    rw [drop,coeff_sub,coeff_monomial,Finsupp.single_eq_of_ne e,sub_zero]

private theorem digits (hq : Fits d q) (hr : Fits d r) (small : ∀ x, q x ≠ 0 → (r x).degree < (q x).degree)
    (n : ℕ) (hn : n ≤ d) (ht : Fits n t) (safe : ∀ x, q x = 0 → t x = 0)
    (den : Cost l g q 0) (num : Cost l g (fun x => q x * t x + r x) 0)
    (lead : Cost l g (fun x (i : Fin (d+1)) => pivot (q x) i) 0) :
    Cost l g t ((n+1)*(3*d+2)) := by
  have read {n : ℕ} {t : U → Poly} {g : Bank U} (ht : Fits n t)
      (safe : ∀ x, q x = 0 → t x = 0)
      (num : Cost l g (fun x => q x * t x + r x) 0)
      (lead : Cost l g (fun x (i : Fin (d+1)) => pivot (q x) i) 0) :
      Cost l g (fun x => (t x).coeff n) (d+1) := by
    have e := products Finset.univ (fun x (i : Fin (d+1)) => pivot (q x) i)
      (fun x i => (q x*t x+r x).coeff (i.val+n)) lead.atIdx (fun i => num.coeff _)
    rw [Finset.card_univ,Fintype.card_fin] at e
    exact e.rewrite fun x => digit (hq x) (ht x) (safe x) (small x)
  induction n generalizing g t with
  | zero =>
    refine ((read ht safe num lead).constPoly.pad (by omega)).rewrite ?_
    exact fun x => (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (ht x))).symm
  | succ n ih =>
    have budget : (n+1+1)*(3*d+2) = (d+1) + ((2*d+1) + ((n+1)*(3*d+2) + 0)) := by ring
    rw [budget]
    refine (read ht safe num lead).use fun _ i c => ?_
    refine (subtract (n+1) hq hr (fun x => (ht x).trans hn) (den.more i)
      (num.more i) c hn).use fun _ j u => ?_
    have recCost := ih (t := fun x => drop (t x) (n+1)) (by omega)
      (fun x => lower (t x) (ht x)) (fun x e => by simp [safe x e,drop])
      (den.more (i.trans j)) u (lead.more (i.trans j))
    exact recCost.use fun _ k v => restore (n+1) ht v (c.more (j.trans k))

theorem divide (hp : Fits d p) (hq : Fits d q) (a : Cost l g p 0) (b : Cost l g q 0) :
    Cost l g (fun x => p x / q x) (7*(d+1)^2) := by
  have ht : Fits d (fun x => p x / q x) :=
    fun x => (natDegree_le_natDegree (degree_div_le ..)).trans (hp x)
  have hr : Fits d (fun x => p x % q x) := by
    intro x
    by_cases h : q x = 0
    · simpa [h] using hp x
    · exact (natDegree_le_natDegree (degree_mod_lt _ h).le).trans (hq x)
  refine ((prepare hq b).use (m := (d+1)*(3*d+2)) ?_).pad (by nlinarith)
  intro _ i lead
  exact digits hq hr (fun x => degree_mod_lt (p x)) d le_rfl ht
    (fun x h => by rw [h,EuclideanDomain.div_zero]) (b.more i)
    ((a.more i).rewrite fun x => (EuclideanDomain.div_add_mod _ _).symm) lead

end Review.Cost
