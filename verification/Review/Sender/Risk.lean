import Review.Outer.Search

/-! Local calculation in the independent challenge experiment.
A refusal costs one. On success the caller supplies the remaining risk. -/
noncomputable section
namespace Review
open Drift Ironwood.Boundary Finset
open scoped Classical BigOperators

variable {Q A B : Type} {O : Q → Type} [∀ q, Fintype (O q)]

def mean : Algo O A → (A → ℝ) → ℝ
  | .done a, pay => pay a
  | .query _ f, pay => 𝔼 y, mean (f y) pay

def risk (p : Check O A) (pay : A → ℝ) := mean p.run (fun y => y.elim 1 pay)

namespace risk

theorem bind (p : Check O A) (f : A → Check O B) (pay : B → ℝ) :
    risk (p >>= f) pay = risk p (fun a => risk (f a) pay) := by
  have aux (x : Algo O (Option A)) :
      mean (x.bind fun a => match a with
        | none => .done none
        | some y => (f y).run) (fun y => y.elim 1 pay) =
      mean x (fun y => y.elim 1 (fun a => risk (f a) pay)) := by
    induction x with
    | done a => cases a <;> rfl
    | query k g ih => simp only [Algo.bind,mean,ih]
  exact aux p.run

theorem pure (a : A) (pay : A → ℝ) : risk (Pure.pure a : Check O A) pay = pay a := rfl

theorem ask (k : Q) (pay : O k → ℝ) : risk (Check.ask k) pay = 𝔼 y, pay y := rfl

theorem guard (p : Prop) [Decidable p] (ok : p) (pay : Unit → ℝ) :
    risk (Check.require p : Check O Unit) pay = pay () := by
  simp only [risk,Check.require,ok,ite_true,mean,Option.elim_some]

variable [∀ q, Nonempty (O q)] in

theorem le_one (p : Check O A) {pay : A → ℝ} (h : ∀ a, pay a ≤ 1) : risk p pay ≤ 1 := by
  unfold risk
  induction p.run with
  | done a => cases a with
    | none => exact le_rfl
    | some a => exact h a
  | query _ _ ih => exact expect_le univ_nonempty fun y _ => ih y

def miss (m n : ℕ) := (1 - 1 / (m : ℝ)) ^ n

theorem miss_nonneg (m n : ℕ) [NeZero m] : 0 ≤ miss m n := by
  apply pow_nonneg
  exact sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)))

/-- The continuation can depend on the winning nonce as well as its
payload. A common bound on its average suffices at each nonce. -/
theorem find {I : Type} {m : ℕ} [NeZero m] [Fintype A] [Nonempty A]
    (key : I → Q) (decode : ∀ i, O (key i) ≃ Fin m × A) (ids : List I)
    (pay : I × A → ℝ) {b : ℝ} (pos : 0 ≤ b) (step : ∀ i, (𝔼 a, pay (i,a)) ≤ b) :
    risk (Search.find key decode ids) pay ≤ miss m ids.length + b := by
  induction ids with
  | nil => simpa [risk,Search.find,mean,miss]
  | cons i ids ih =>
    let rest := risk (Search.find key decode ids) pay
    unfold risk
    rw [Search.find,mean]
    refine le_trans (Fintype.expect_equiv (decode i) _ (fun y =>
      if y.1 = 0 then pay (i,y.2) else rest) ?_).le ?_
    · intro y
      dsimp only
      split <;> rfl
    rw [Search.splitTag m (fun a => pay (i,a))]
    have h : 0 ≤ 1 - 1 / (m : ℝ) := by simpa [miss] using miss_nonneg m 1
    refine (add_le_add (mul_le_mul_of_nonneg_left (step i) (by positivity))
      (mul_le_mul_of_nonneg_left ih h)).trans ?_
    rw [List.length_cons]
    unfold miss
    rw [pow_succ]
    exact le_of_eq (by ring)

end risk
end Review
