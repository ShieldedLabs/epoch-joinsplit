import RankFree.Commitments
import Review.Challenges.Simulation

/-! Single-attempt simulation on a shared compression table. The observer
can adapt to the public basis, the field draws and all three caches. The
release rule itself is public and identical in the two experiments. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Commitment Privacy.RS Privacy.RS.Concrete Finset
open Drift.Probability (Draw)
open Fields (withReal withSim RandomObserver Mixed uniformMean)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 800000

variable (h : History) (c : Claim) (x : Composition.Word) {q : ℕ}

attribute [local irreducible] Finset.expect

private theorem fixedPlan (p : Plan) (f : RandomObserver Concrete.View)
    (ok : ∀ d a b e, Mixed q (f d a b e)) {cost : ℝ}
    (bound : ∀ D, Forest.Limited q D →
      |Forest.masked h p.tape D x - Forest.fromPublic h p.tape D c.dummy| ≤ cost) :
    |(𝔼 m, withReal h p.tape (x + scatter m) f) -
     (𝔼 m, withSim h p.tape (c.dummy + scatter m) f)| ≤ cost := by
  obtain ⟨s,D,cap,law⟩ := Fields.fixObserver (fun _ : Unit => f) (fun _ => ok)
  have real (m) := Fields.withReal_eq h p.tape (x + scatter m) f (fun i => D i ()) (law ())
  have ideal (m) := Fields.withSim_eq h p.tape (c.dummy + scatter m) f (fun i => D i ()) (law ())
  simp only [real,ideal]
  conv_lhs =>
    arg 1
    lhs
    rw [expect_comm]
  conv_lhs =>
    arg 1
    rhs
    rw [expect_comm]
  have step (i) := bound (D i ()) (cap i ())
  simp only [Forest.masked,Forest.fromPublic,uniformMean] at step
  exact (OuterProof.average _ _ _ step).trans (Fintype.expect_const _).le

/-- The exceptional basis costs at most 94 field units. The remaining
unit covers both the fold minors and the compression simulation. -/
theorem rawPrivacy (o : Query.Sender) (abort : ℝ) (f : F → TapeDraw → RandomObserver Concrete.View)
    (valid : ∀ m, c.lhs (x + scatter m) = c.rhs)
    (clean : h.Clean) (safe : Safe LaneCodec.iv h)
    (queries : h.length + q ≤ 2^63) (ok : ∀ a z d t u v, Mixed q (f a z d t u v)) :
    |(𝔼 a, 𝔼 z, if release o z then
       𝔼 m, withReal h (plan o a c z).tape (x + scatter m) (f a z) else abort) -
     (𝔼 a, 𝔼 z, if release o z then
       𝔼 m, withSim h (plan o a c z).tape (c.dummy + scatter m) (f a z) else abort)| ≤
      95 / 2^128 := by
  have clear : c.lhs x = c.rhs := by simpa using valid 0
  have free (m) : c.lhs (scatter m) = 0 := by
    have e := valid m
    rw [map_add,clear] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  refine le_trans (OuterProof.average _ _
    (fun a => 1 / 2^128 + if covers o a then 0 else 1) ?_) ?_
  · intro a
    have exc := exceptionalTape o a c free
    refine le_trans ?_ ((add_le_add_right exc (Forest.error (h.length+q))).trans ?_)
    · rw [← uniformMean, ← uniformMean]
      refine Plan.compareRelease _ _ _ _ _ _ (Forest.positive _) ?_ ?_
      · exact fun z => fixedPlan h c x _ _ (ok a z) fun _ _ => Forest.maskedUnit h _ _ _ _
      intro z good
      refine fixedPlan h c x _ _ (ok a z) fun D cap =>
        Forest.between h _ _ _ _ clean safe good.leaves ?_ cap
      obtain ⟨m,hm⟩ := good.fields (x - c.dummy) (by rw [map_sub,clear,c.solves x clear,sub_self])
      rw [map_sub] at hm
      exact ⟨m,hm⟩
    rw [← add_assoc]
    exact add_le_add_left (Forest.budget queries).le _
  rw [expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_right (failure o.samples _ _) _).trans (by norm_num)

end Review.LinkShear
