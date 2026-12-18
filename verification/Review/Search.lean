import Boundary.Program
import Mathlib.Tactic.Ring

/-! Honest work search. Each distinct nonce is asked once. Exhaustion
is an observable refusal. The verifier needs only the winning nonce. -/
noncomputable section
namespace Review.Search
open DriftLab Ironwood.Boundary Finset
open scoped Classical BigOperators

variable {Q I A : Type} {O : Q → Type} {m : ℕ} [NeZero m]
  (key : I → Q) (decode : ∀ i, O (key i) ≃ Fin m × A)

def find : List I → Check O (I × A)
  | [] => ⟨.done none⟩
  | i :: rest => ⟨.query (key i) fun y =>
    let (tag,z) := decode i y
    if tag = 0 then .done (some (i,z)) else (find rest).run⟩

variable [DecidableEq Q]

theorem winner (l : Log O) (ids : List I) (j : I) (z : A)
    (pass : Check.Pass l (find key decode ids) (j,z)) :
    l.lookup (key j) = some ((decode j).symm (0,z)) := by
  induction ids with
  | nil => cases pass
  | cons i ids ih =>
    unfold Check.Pass at pass
    rw [find,Algo.replay,Option.bind_eq_some_iff] at pass
    obtain ⟨y,hit,ok⟩ := pass
    dsimp only at ok
    split at ok
    · rename_i tag
      simp only [Algo.replay,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      rw [← tag,Prod.mk.eta,Equiv.symm_apply_apply]
      exact hit
    · exact ih ok

variable [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)] [Fintype A] [Nonempty A]

private theorem splitTag (m : ℕ) [NeZero m] (pay : A → ℝ) (rest : ℝ) :
    (𝔼 y : Fin m × A, if y.1 = 0 then pay y.2 else rest) =
      (1 / (m : ℝ)) * (𝔼 z, pay z) + (1 - 1 / (m : ℝ)) * rest := by
  calc
    _ = 𝔼 y : Fin m × A, ((if y.1 = 0 then pay y.2 - rest else 0) + rest) := by
      apply expect_congr rfl
      intro y _
      split <;> ring
    _ = _ := by
      rw [expect_add_distrib,Ironwood.Outer.tagged (fun z => pay z - rest),
        expect_sub_distrib,Fintype.expect_const,Fintype.expect_const]
      ring

/-- With fresh keys, work search preserves the uniform payload distribution.
The remaining mass is exactly the probability of exhausting every nonce. -/
theorem law (ids : List I) (distinct : (ids.map key).Nodup)
    (l : Log O) (fresh : ∀ i ∈ ids, l.lookup (key i) = none)
    (pay : A → ℝ) (abort : ℝ) :
    (find key decode ids).run.expect l (fun _ r => r.elim abort (fun z => pay z.2)) =
      let fail := (1 - 1 / (m : ℝ)) ^ ids.length
      (1 - fail) * (𝔼 z, pay z) + fail * abort := by
  induction ids generalizing l with
  | nil => simp [find,Algo.expect]
  | cons i ids ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    let fail := (1 - 1 / (m : ℝ)) ^ ids.length
    let rest := (1 - fail) * (𝔼 z, pay z) + fail * abort
    rw [find,Algo.expect,fresh i List.mem_cons_self]
    refine (Fintype.expect_equiv (decode i) _ (fun y =>
      if y.1 = 0 then pay y.2 else rest) ?_).trans ?_
    · intro y
      dsimp only
      split
      · rfl
      · apply ih distinct.2
        intro j mem
        have ne : key i ≠ key j := fun eq => distinct.1 (List.mem_map.mpr ⟨j,mem,eq.symm⟩)
        rw [Log.lookup_append,fresh j (List.mem_cons_of_mem _ mem)]
        simp [Log.lookup,ne]
    · rw [splitTag,List.length_cons,pow_succ]
      unfold rest fail
      ring

end Review.Search
