import Review.Challenges.FieldTrace

/-! The structured part of the independent experiment. Each call appends
one entry, even when it repeats a key. Work with a local log until the
caller supplies the online context and the previous history. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary OuterProof Finset
open scoped Classical BigOperators

variable {Q A B : Type} {O : Q → Type} [∀ q, Fintype (O q)]

def logged : Algo O A → (Log O → A → ℝ) → ℝ
  | .done x, pay => pay [] x
  | .query i f, pay => 𝔼 y, logged (f y) fun l x => pay (⟨i,y⟩ :: l) x

theorem structured (c : Online.Context) (yes : branch c ≠ none)
    (p : Algo (Online.Reply c) A) (h : Online.Log) (pay : Online.Log → A → ℝ) :
    independent (scope c p) h pay = logged p fun l x => pay (h ++ liftLog c l) x := by
  induction p generalizing h with
  | done => simp [scope,independent,logged,liftLog]
  | query i f ih =>
    rw [scope,independent,ite_eq_right yes,logged]
    apply expect_congr rfl
    intro y _
    simp only [ih,liftLog,List.map_cons,List.append_assoc,List.singleton_append]

theorem logged_bind (p : Algo O A) (f : A → Algo O B) (pay : Log O → B → ℝ) :
    logged (p.bind f) pay =
      logged p fun l x => logged (f x) fun r y => pay (l ++ r) y := by
  induction p generalizing pay with
  | done => rfl
  | query i g ih => simp only [Algo.bind,logged,ih,List.cons_append]

/-- Integrate only releases. Refusals contribute zero to the joint
observation probability, as in OuterProof.releasedView. -/
def released (p : Check O A) (pay : Log O → A → ℝ) :=
  logged p.run fun l y => y.elim 0 (pay l)

theorem released_bind (p : Check O A) (f : A → Check O B) (pay : Log O → B → ℝ) :
    released (p >>= f) pay =
      released p fun l x => released (f x) fun r y => pay (l ++ r) y := by
  unfold released
  change logged (p.run.bind _) _ = _
  rw [logged_bind]
  congr 1
  funext l x
  cases x <;> rfl

theorem released_ask (i : Q) (pay : Log O → O i → ℝ) :
    released (Check.ask i) pay = 𝔼 y, pay [⟨i,y⟩] y := rfl

theorem released_pure (x : A) (pay : Log O → A → ℝ) :
    released (pure x) pay = pay [] x := rfl

end Review.Fields
