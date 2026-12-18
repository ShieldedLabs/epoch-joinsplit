import Boundary.Compression.EntryReady

/-! The ideal policy must recover the public input strictly before the
first inner or bridge trial of a pin. A private trial cannot name a
stamp for which the corresponding first raw input is still missing. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment Outer.Family Composition.Adaptive
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable {d : Digest} {l : History} {h : Online.Log} {c : Codec}
    {s : Online.Stamp} {p : Online.EntryPin} {i : ℕ}

theorem prior_prefix (h : Online.Log) (s : Online.Stamp) (p : Online.EntryPin) :
    prior h s p <+: h := by
  induction h using List.reverseRecOn with
  | nil => simp [prior]
  | append_singleton h e ih =>
    by_cases a : active (h ++ [e]) s p
    · simpa [prior,a] using ih.trans (List.prefix_append h [e])
    · simp [prior,a]

theorem prior_idle (no : ¬active h s p) : prior h s p = h := by
  cases h using List.reverseRecOn with
  | nil => simp [prior]
  | append_singleton => simp [prior,no]

def Available (i : ℕ) (s : Online.Stamp) (p : Online.EntryPin) (h : Online.Log) :=
  i < (Online.raw (prior h s p)).length ∨ ¬active h s p

theorem Available.snoc (old : Available i s p h) {j : Online.Context} {k : Online.Input j}
    (a : Online.Reply j k)
    (ready : j = .inner s p ∨ j = .bridge s p → i < (Online.raw h).length) :
    Available i s p (h ++ [⟨⟨j,k⟩,a⟩]) := by
  by_cases hit : active (h ++ [⟨⟨j,k⟩,a⟩]) s p
  · left
    have eq : prior (h ++ [⟨⟨j,k⟩,a⟩]) s p = prior h s p := by simp [prior,hit]
    rw [eq]
    rcases old with earlier | idle
    · exact earlier
    rw [prior_idle idle]
    apply ready
    by_contra! neither
    unfold active at hit
    rw [other h a neither.1,other h a neither.2] at hit
    exact idle hit
  exact Or.inr hit

variable {plan : Schedule d}

theorem Walk.size (walk : Walk plan.rule l h c) : (Online.raw h).length = l.length := by
  simpa using congrArg List.length walk.projection

theorem Walk.available (walk : Walk plan.rule l h c) (r : Verifier.Recovery.FirstCommitment) (p : Online.EntryPin)
    (fits : i < 2^128) : Available i (stamp r i) p h := by
  induction walk with
  | start => right; simp [active,slice]
  | @pass l h c k prev missing plain a ih => exact ih.snoc (j := .raw) (k := k) a (by simp)
  | @assign l h c k o prev _ picked y a ih =>
    have ok : o.query.1 = .inner (stamp r i) p ∨ o.query.1 = .bridge (stamp r i) p →
        i < (Online.raw h).length := by
      rw [prev.size]
      obtain ⟨b,_,_,act⟩ := plan.routed picked
      cases act with
      | later _ _ ready _ =>
        intro hit
        have seen := ready _ _ hit
        by_contra! le
        rw [prev.free_pin r le fits] at seen
        contradiction
      | header => simp [pinOffer,offer,pinRequest]
      | trial s q reserved _ =>
        simp only [initialOffer,offer,initialRequest,Online.Context.inner.injEq,reduceCtorEq,or_false]
        rintro ⟨rfl,rfl⟩
        by_contra! le
        rw [prev.free_pin r le fits] at reserved
        contradiction
    exact (ih.snoc y ok).snoc (j := .raw) (k := k) a (by simp)

theorem Walk.early (walk : Walk plan.rule l h c) (r : Verifier.Recovery.FirstCommitment) (p : Online.EntryPin)
    (fits : i < 2^128) (used : i < l.length) :
    ∃ t : History, Online.raw h = Online.raw (prior h (stamp r i) p) ++ t ∧
      i < (Online.raw (prior h (stamp r i) p)).length := by
  have eq : Online.raw (prior h (stamp r i) p) <+: Online.raw h := by
    obtain ⟨u,eq⟩ := prior_prefix h (stamp r i) p
    exact ⟨Online.raw u,by simpa [Online.raw,slice] using congrArg Online.raw eq⟩
  obtain ⟨t,eq⟩ := eq
  refine ⟨t,eq.symm,?_⟩
  rcases walk.available r p fits with lt | idle
  · exact lt
  rwa [prior_idle idle,walk.size]

end Ironwood.Boundary.Simulator
