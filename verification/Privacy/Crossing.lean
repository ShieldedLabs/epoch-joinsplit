import Privacy.Offline

/-!
# Losing rank takes two coincidences

Let a bad event be a rank drop in a matrix with independent field inputs.
Each input affects one linear functional, affinely. Resample one scalar.
If rank changes, the old value was the unique bad value on that line.
Also the two endpoint functionals together with all the untouched ones
must have been dependent. A nonzero minor for the doubled list detects
this second event without reading the resampled scalar.

Replace every scalar in turn by one from an independent copy. Either
both copies were bad or we crossed from bad to good. No independence
between minors or between folds is needed.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Crossing
open Drift.Probability Offline Ironwood.Inner
open scoped Classical

abbrev Input (n : ℕ) := Fin n → F
variable {n : ℕ} (bad : Input n → Prop)

def shift (i : Fin n) (a : F) : Input n := fun j => if j = i then a else 0

def edge (i : Fin n) (x : Input n) := bad x ∧ ∃ a, ¬bad (x + shift i a)

/-- A specialization can establish nonvanishing. Degree is measured
on the small local system, without any witness or challenge samples. -/
structure Test (n : ℕ) where
  read : Input n → F
  degree : Degree 512 read
  possible : ∃ x, read x ≠ 0

structure Certificate (bad : Input n → Prop) where
  ordinary : Test n
  detects : ∀ x, bad x → ordinary.read x = 0
  doubled : Fin n → Test n
  singular : ∀ i x, edge bad i x → (doubled i).read x = 0
  ignores : ∀ i x a, (doubled i).read (x + shift i a) = (doubled i).read x
  unique : ∀ i x a b, edge bad i (x + shift i a) → edge bad i (x + shift i b) → a = b

theorem unionBound {A : Type} (d : Draw A) {k : ℕ} (P : Fin k → A → Prop)
    {r : ℝ} (h : ∀ i, d.prob (P i) ≤ r) : d.prob (fun x => ∃ i, P i x) ≤ k * r := by
  induction k with
  | zero => simp [Draw.prob,Draw.mean_const]
  | succ k ih =>
    simp_rw [Fin.exists_fin_succ]
    refine (d.prob_or_le _ _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (k * r)]
    exact add_le_add (h 0) (ih (fun i => P i.succ) fun i => h i.succ)

private theorem step (c : Certificate bad) (i : Fin n) :
    (Draw.uniform (Input n)).prob (edge bad i) ≤ 512 / (2:ℝ)^256 := by
  let d := Draw.uniform (Input n)
  let t := c.doubled i
  have translate (a : F) : d.prob (edge bad i) =
      d.mean (fun x => if edge bad i (x + shift i a) then 1 else 0) :=
    Tape.permutation (Equiv.addRight (shift i a)) _
  have avg : d.prob (edge bad i) = d.mean (fun x =>
      (Draw.uniform F).prob (fun a => edge bad i (x + shift i a))) := by
    unfold Draw.prob
    rw [Draw.mean_comm]
    change d.prob _ = _
    simp_rw [← translate,Draw.mean_const]
  rw [avg]
  have e := rareZeros t.degree t.possible
  have scaled := mul_le_mul_of_nonneg_left e (show 0 ≤ 1/(2:ℝ)^128 by positivity)
  simp only [Nat.cast_ofNat] at scaled
  rw [show (1/(2:ℝ)^128) * (512 / 2^128) = 512 / 2^256 by norm_num,
    Draw.prob, ← Draw.mean_scale] at scaled
  refine le_trans (d.mean_mono ?_) scaled
  intro x _
  by_cases hit : ∃ a, edge bad i (x + shift i a)
  · obtain ⟨a,ha⟩ := hit
    have zero := c.singular i _ ha
    rw [c.ignores] at zero
    rw [ite_eq_left zero,mul_one]
    refine ((Draw.uniform F).prob_mono (Q := fun b => b = a)
      (fun b _ hb => c.unique i x b a hb ha)).trans ?_
    rw [Draw.prob_uniform_eq, card_gf128, Nat.cast_pow,Nat.cast_ofNat,one_div]
  · push Not at hit
    simp [Draw.prob,hit,Draw.mean_const]
    split <;> norm_num

/-- Swap a prefix between two independent draws. -/
def swap (k : ℕ) : Equiv.Perm (Input n × Input n) :=
  let f := fun p : Input n × Input n =>
    ((fun i : Fin n => if i.val < k then p.2 i else p.1 i),
     (fun i : Fin n => if i.val < k then p.1 i else p.2 i))
  have invol : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext i <;> simp [f] <;> split <;> simp_all
  ⟨f,f,invol,invol⟩

private theorem path (p : Input n × Input n) (h : bad p.1) :
    (bad p.1 ∧ bad p.2) ∨ ∃ i : Fin n, edge bad i ((swap i.val p).1) := by
  by_cases e : ∃ i : Fin n, edge bad i ((swap i.val p).1)
  · exact .inr e
  left
  refine ⟨h,?_⟩
  have walk (k : ℕ) (bound : k ≤ n) : bad ((swap k p).1) := by
    induction k with
    | zero => simpa [swap] using h
    | succ k ih =>
      let i : Fin n := ⟨k,bound⟩
      by_contra fail
      apply e
      refine ⟨i,ih (by omega),p.2 i - p.1 i,?_⟩
      have same : (swap k p).1 + shift i (p.2 i - p.1 i) = (swap (k+1) p).1 := by
        funext j
        by_cases eq : j = i
        · subst j
          simp [swap,shift,i]
        · have lt : (j.val ≤ k) = (j.val < k) := propext (by
            have : j.val ≠ k := fun a => eq (Fin.ext a)
            omega)
          simp [swap,shift,eq,lt]
      exact same ▸ fail
  simpa [swap] using walk n le_rfl

/-- Per fold, at most 512 inputs and total degree at most 512. -/
theorem squared (c : Certificate bad) (small : n ≤ 512) :
    (Draw.uniform (Input n)).prob bad ≤ (2:ℝ)^19 / 2^256 := by
  let d := Draw.uniform (Input n)
  let pairs := Draw.uniform (Input n × Input n)
  have coarse : d.prob bad ≤ 512 / 2^128 := by
    have e := rareZeros c.ordinary.degree c.ordinary.possible
    simp only [Nat.cast_ofNat] at e
    exact (d.prob_mono fun x _ => c.detects x).trans e
  have both : pairs.prob (fun p => bad p.1 ∧ bad p.2) ≤ (512 / 2^128)^2 := by
    unfold Draw.prob
    refine Eq.trans_le (pairs.mean_congr (g := fun p => if bad p.1 then (if bad p.2 then 1 else 0) else 0)
      (fun p _ => by split_ifs <;> simp_all)) ?_
    rw [Draw.mean_uniform_ite_prod bad (fun x => if bad x then 1 else 0)]
    change d.prob bad * d.prob bad ≤ _
    rw [← sq]
    exact pow_le_pow_left₀ (d.prob_nonneg _) coarse 2
  have one (i : Fin n) : pairs.prob (fun p => edge bad i ((swap i.val p).1)) ≤
      512 / 2^256 := by
    unfold Draw.prob
    rw [← Tape.permutation (swap i.val) (fun p => if edge bad i p.1 then 1 else 0),
      Draw.mean_uniform_fst (fun x => if edge bad i x then 1 else 0)]
    exact step bad c i
  have start : d.prob bad = pairs.prob (fun p => bad p.1) :=
    (Draw.mean_uniform_fst (fun x => if bad x then 1 else 0)).symm
  rw [start]
  refine (pairs.prob_mono (fun p _ => path bad p)).trans
    ((pairs.prob_or_le _ _).trans ((add_le_add both (unionBound pairs _ one)).trans ?_))
  have e : (n:ℝ) ≤ 512 := by exact_mod_cast small
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right e (by positivity))).trans (by norm_num)

end Ironwood.Privacy.RS.Crossing
