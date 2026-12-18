import Review.Challenges.LinkDraw

/-! Complete a partially drawn plan at either link. A later choice of
sample or weights may change the plan, but cannot change any result or
log already used to make a commitment. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Outer Binary Folding Privacy.RS Privacy.RS.Concrete
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def Controls.pickLeft (k : Controls) (pos : Query.Sample S₁) (v : LinkWeights S₁) :=
  {k with samples := (pos,k.samples.2), left := v}

def Controls.pickRight (k : Controls) (pos : Query.Sample S₂) (v : LinkWeights S₂) :=
  {k with samples := (k.samples.1,pos,k.samples.2.2), right := v}

def Controls.pickEnd (k : Controls) (pos : Query.Sample S₃) :=
  {k with samples := (k.samples.1,k.samples.2.1,pos)}

variable (k : Controls) (c : Concrete.Claim) (m : Masks) (α : F)
  (w : Composition.Word) (x : Three) (u : Attempts S₁) (v : Attempts S₂)

/-- The first stage only needs its own draws and the mixed equation. -/
theorem entryAgree (k' : Controls) (b : StageDraw S₂) (d : StageDraw S₃) :
    let p := entry k' c m α w (x.1,b,d)
    let q := entry k c m α w x
    (p.out Routes.Closed w u).log = (q.out Routes.Closed w u).log ∧
      p.result Routes.Closed w u = q.result Routes.Closed w u :=
  Visit.agree _ _ _ _ _ rfl rfl

theorem leftFamily (pos : Query.Sample S₁) (weights : LinkWeights S₁) (b : StageDraw S₂) :
    Follows (s := S₁) (t := S₂) (Link.splitColumn F 4 12) w
      ((entry k c m α w x).result Routes.Closed w u) pos weights
      (middle (k.pickLeft pos weights) c m α w (x.1,b,x.2.2) u) :=
  leftLink _ _ _ _ _ _ _ _ (entryAgree k c m α w x u (k.pickLeft pos weights) b x.2.2).2

theorem middleAgree (pos : Query.Sample S₂) (weights : LinkWeights S₂) (d : StageDraw S₃)
    (endPos : Query.Sample S₃) :
    let k' := (k.pickRight pos weights).pickEnd endPos
    let p := middle k' c m α w (x.1,x.2.1,d) u
    let q := middle k c m α w x u
    (p.out (Outside S₁ S₂) w v).log = (q.out (Outside S₁ S₂) w v).log ∧
      p.result (Outside S₁ S₂) w v = q.result (Outside S₁ S₂) w v := by
  intro k' p q
  exact Follows.agree
    (leftLink k' c m α w (x.1,x.2.1,d) u _ (entryAgree k c m α w x u k' _ d).2)
    (leftLink k c m α w x u _ rfl) v

theorem rightFamily (pos : Query.Sample S₂) (weights : LinkWeights S₂) (d : StageDraw S₃) :
    Follows (s := S₂) (t := S₃) (Link.splitColumn F 5 7) w
      ((middle k c m α w x u).result (Outside S₁ S₂) w v) pos weights
      (last (k.pickRight pos weights) c m α w (x.1,x.2.1,d) u v) :=
  rightLink _ _ _ _ _ _ _ _ _ (middleAgree k c m α w x u v pos weights d k.samples.2.2).2

theorem lastAgree (jobs : Attempts S₃) (pos : Query.Sample S₃) :
    let p := last (k.pickEnd pos) c m α w x u v
    let q := last k c m α w x u v
    (p.out (Outside S₂ S₃) w jobs).log = (q.out (Outside S₂ S₃) w jobs).log ∧
      p.result (Outside S₂ S₃) w jobs = q.result (Outside S₂ S₃) w jobs :=
  Follows.agree
    (rightLink (k.pickEnd pos) c m α w x u v _
      (middleAgree k c m α w x u v k.samples.2.1 k.right x.2.2 pos).2)
    (rightLink k c m α w x u v _ rfl) jobs

end Review.Fields
