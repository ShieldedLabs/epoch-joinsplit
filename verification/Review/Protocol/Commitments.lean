import Review.Protocol.Send
import Review.Protocol.Privacy
import Review.Commitment.RawPrivacy

/-! The forest observer uses precisely the leaves, lane order and
compression queries of the typed sender, including unopened positions. -/
noncomputable section
namespace Review.Protocol.Honest
open Drift Ironwood Commitment Privacy.RS Privacy.RS.Concrete
open OuterProof (commit)
open scoped Classical
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 800000

variable {s : Outer.Schedule} (c : Coins s) (t : Input s) (x : Composition.Word)

theorem leaf (i : s.Position) :
    encoded c.code (t x) i = leaves c.code t x ((addr s.logN).symm i) := by
  funext j
  exact congrArg (c.code.encode (t x j)) ((addr s.logN).apply_symm_apply i).symm

theorem disclosed (j : Fin s.queries) :
    encoded c.code (t x) (c.sample j) = (disclose c t x).1 j :=
  leaf c t x _

theorem realCommit (p : Plan) (project : Concrete.View → Disclosure s)
    (reads : ∀ w, (project (p.view w)).1 = (disclose c t w).1)
    (id : BitVec 16) {n : ℕ} (width : 2^s.shape.depth = n*4) :
    Boundary.scope .raw (Forest.realTree (p.tree c t project reads) x
      (LaneCodec.layout id _ n width)) =
    commit (s := s) id width (encoded c.code (t x)) := by
  have eq : Forest.contents (p.tree c t project reads) x =
      fun j => if h : j < s.positions then encoded c.code (t x) ⟨j,h⟩ else 0 := by
    funext j
    unfold Forest.contents
    by_cases h : j < 2^s.logN
    · rw [dite_eq_left h,dite_eq_left (show j < s.positions from h)]
      exact (leaf c t x _).symm
    · rw [dite_eq_right h,dite_eq_right (show ¬j < s.positions from h)]
  unfold Forest.realTree
  rw [eq]
  rfl

theorem commitments (o : Query.Sender) (d : FiatShamir.Blake3.Digest)
    (claim : Claim) (z : TapeDraw) :
    let a := scalar d
    let p := plan o a claim z
    Boundary.scope .raw (Forest.realTree p.tape.first x LaneCodec.first) = firstTree x d ∧
    Boundary.scope .raw (Forest.realTree p.tape.middle x LaneCodec.second) =
      commit (s := S₂) (n := 4) 1 rfl (encoded (setup a).second (p.middle x)) ∧
    Boundary.scope .raw (Forest.realTree p.tape.last x LaneCodec.third) =
      commit (s := S₃) (n := 8) 2 rfl (OuterProof.encoded S₃ (p.last x)) := by
  intro a p
  exact ⟨realCommit p.first Plan.start x p (fun u => u.2.1) (fun _ => rfl) 0 (n := 4) rfl,
    realCommit p.second p.middle x p (fun u => u.2.2.1) (fun _ => rfl) 1 (n := 4) rfl,
    Forest.realCommit x p p.third p.last (fun u => u.2.2.2.1) (fun _ => rfl)
      (by decide) (by decide) rfl 2 (n := 8) rfl⟩

end Review.Protocol.Honest
