import Ironwood.Composition.Budget

/-! Count all adversary and verifier calls. The composition theorem
charges the distinct entries in the log, including speculative queries. -/
noncomputable section
namespace Ironwood.Boundary.Reference
open DriftLab Ironwood.Composition Ironwood.Online
open scoped Classical
variable {X : Type}

/-- Longest path in the query tree, including repeated keys. -/
def maxCalls {Q : Type} {O : Q → Type} [∀ i, Fintype (O i)] : Algo O X → ℕ
  | .done _ => 0
  -- Charge this call and the most expensive continuation, even for a repeated key.
  | .query _ next => 1 + Finset.univ.sup (fun a => maxCalls (next a))

private theorem spend (run : Algo Online.Oracle X) (h : Online.Log) :
    run.expect h (fun l _ => ceiling l.length) ≤ ceiling (h.length + maxCalls run) := by
  induction run generalizing h with
  | done => simp [Algo.expect,maxCalls]
  | query i next ih =>
    have cap (a : Online.Oracle i) : maxCalls (next a) + 1 ≤ maxCalls (.query i next) := by
      rw [maxCalls,Nat.add_comm 1]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun x => maxCalls (next x))
        (Finset.mem_univ a)) 1
    rw [Algo.expect]
    split
    · rename_i a _
      exact (ih a h).trans (ceiling_mono (by have := cap a; omega))
    · apply Finset.expect_le Finset.univ_nonempty
      intro a _
      exact (ih a _).trans (ceiling_mono (by simp; have := cap a; omega))

/-- It suffices to turn failure on a safe log into failure of the
composition theorem. The latter already charges unsafe logs. -/
theorem control (f : Adaptive.Policy) (run : Algo Online.Oracle X)
    (bad : Online.Log → X → Prop)
    (cover : ∀ h out, run.replay h = some out → bad h out →
      Commitment.Safe Commitment.LaneCodec.iv (raw h) → hits h < 1 →
      Adaptive.Failure f Setup.standard h) :
    run.prob bad ≤ ceiling (maxCalls run) := by
  let event := fun h => ∃ out, run.replay h = some out ∧ bad h out
  have paid := Adaptive.control f (Setup.valid Setup.standard) (bad := event)
    (fun h safe early ⟨out,seen,miss⟩ => cover h out seen miss safe early) run
  have budget := spend run []
  rw [List.length_nil,zero_add] at budget
  refine le_trans ?_ (paid.trans ((run.expect_mono _ _ _ (fun l _ => bound_le l)).trans budget))
  exact run.prob_le_of_replay fun _ out seen miss => ⟨out,seen,miss⟩

end Ironwood.Boundary.Reference
