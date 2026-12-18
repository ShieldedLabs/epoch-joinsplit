import Review.Challenges.AttemptPrivacy

/-! The additional public test depends only on the field draws,
positions and folds. Its failure probability is a single constant,
independent of the witness, the inner transcript and the circuit. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 900
set_option maxHeartbeats 180000

theorem projects {s : Schedule} {a b : Concrete.Coins s} {r t : F}
    {fits : s.shape.m ≤ s.logN} {pos : 0 < s.shape.m}
    (h : Query.Sender.projects a r fits pos)
    (code : a.code = b.code) (xs : a.sample = b.sample) (same : r = t) :
    Query.Sender.projects b t fits pos := by
  unfold Query.Sender.projects at *
  rw [← code,← xs,← same]
  exact h

theorem head {a b : Concrete.Coins S₃} (h : Offline.Head a)
    (pins : a.anchors = b.anchors) (fresh : a.fresh = b.fresh) : Offline.Head b := by
  unfold Offline.Head at *
  rw [← pins,← fresh]
  exact h

theorem nontrivial {n : ℕ} {r t : Fin n → F}
    (h : ∀ i, r i ≠ 0 ∧ r i ≠ 1) (same : r = t) : ∀ i, t i ≠ 0 ∧ t i ≠ 1 := same ▸ h

private theorem pass (o : Query.Sender) (parent : Privacy.Trees.Parent) (c d : Concrete.Claim)
    (z : Query.Draws Query.OOD.count) (h : o.Pass c z) :
    Query.Sender.Pass {o with parent} d z := by
  let t := {o with parent}
  refine ⟨h.positions,projects h.middle ?_ ?_ ?_,projects h.last ?_ ?_ ?_,h.alpha,
    ⟨h.points.1,?_⟩,⟨head h.regular.head ?_ ?_,nontrivial h.regular.folds.first ?_,
      nontrivial h.regular.folds.second ?_,nontrivial h.regular.folds.third ?_⟩⟩
  all_goals try (simp only [Query.Sender.plan,Query.prepare,Query.Fold.install,
    Query.Fold.attach,Query.Sender.base,Query.Sender.withCodes,Query.Sender.stage]; done)
  intro i j old
  have eq : (Query.Fold.round i (t.plan d z)).1 = (Query.Fold.round i (o.plan c z)).1 := by
    unfold Query.Fold.round
    split_ifs <;> simp only [Query.Fold.layer,Query.Sender.plan,Query.prepare,Query.Fold.install,
      Query.Fold.attach,Query.Sender.base,Query.Sender.withCodes,Query.Sender.stage,t]
  exact fun e => h.points.2 i j old (e.trans eq)

def testLoss := failure (fun a _ => a) ⟨0,0⟩

theorem independentLoss (parent : Privacy.Trees.Parent) (c : Concrete.Claim) :
    failure parent c = testLoss := by
  unfold testLoss failure loss
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro z _
  let o := (controls parent s).sender y
  let t := (controls (fun a _ => a) s).sender y
  have eq : o.release c z = t.release ⟨0,0⟩ z := by
    unfold Query.Sender.release
    simp only [decide_eq_decide]
    exact ⟨pass o t.parent c ⟨0,0⟩ z,pass t o.parent ⟨0,0⟩ c z⟩
  change (if o.release c z then _ else _) = _
  exact if_congr (by rw [eq]) rfl rfl

end Review.Fields
