import Review.Protocol.Alignment
import Review.Protocol.LinkDraw
import Review.Protocol.TerminalDraw
import Review.Challenges.AllDraws

/-! The two links use the same basis as the trees. Completing a later
part of the challenge tape preserves each earlier result and its log. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 450000

variable {s t : Schedule}

theorem Follows.agree {code : RS.Code s F} {layout : Sender.Split s t.shape} {w : Composition.Word}
    {r : Sender.Stage s} {pos : Query.Sample s} {weights : LinkWeights s}
    {y : StageDraw t} {p q : Visit t y}
    (a : Follows (t := t) code layout w r pos weights p)
    (b : Follows (t := t) code layout w r pos weights q) (jobs : Attempts t) :
    (p.out (Outside s t) w jobs).log = (q.out (Outside s t) w jobs).log ∧
    p.result (Outside s t) w jobs = q.result (Outside s t) w jobs := by
  obtain ⟨_,hp⟩ := a.input
  obtain ⟨_,hq⟩ := b.input
  exact p.agree q _ w jobs (hp.symm.trans hq) (a.table.trans b.table.symm)

def send {x : StageDraw s} (p : Visit s x) {D : Type} (O : D → Type)
    (w : Composition.Word) (u : Attempts s) (layout : Sender.Split s t.shape) :=
  Fields.link O p.a (Concrete.disclose p.a.c p.a.t w) (p.out O w u) (b := t.shape) layout p.a.c.code.encode

theorem transfer {x : StageDraw s} (p : Visit s x) {D : Type} (O : D → Type)
    (w : Composition.Word) (u : Attempts s) (layout : Sender.Split s t.shape)
    (depth : s.shape.depth = 4) (v : LinkWeights s) (control : p.a.r = Fields.rounds (closing x) v) :
    ∃ cnt : (p.result O w u).exit.count = s.shape.fresh 0,
      carry (t := t) p.a.c.code layout (p.result O w u) p.a.c.sample
        (reindex s _ cnt v) = send (t := t) p O w u layout := by
  obtain ⟨cnt,weights⟩ := weightsAtExit O p.a u p.input (Concrete.disclose p.a.c p.a.t w) (by omega) x v control
  refine ⟨cnt,?_⟩
  unfold send Visit.out Fields.link carry
  rw [linkValues p.a w depth,weights]
  rfl

variable (codes : Online.Setup) (k : Controls) (c : Concrete.Claim) (m : Masks) (α : F)
  (w : Composition.Word) (x : Three) (u : Attempts S₁) (v : Attempts S₂)

def entry : Visit S₁ x.1 :=
  let o := k.sender (winners x)
  let z := points m α x
  ⟨Fields.first o c z codes,Fields.mixed m α w c,by
    rw [← initial_eq k m α w c x]
    exact firstReady _ _ _ _ codes,(Fields.schedule k c m α x codes).1⟩

def middle : Visit S₂ x.2.1 :=
  let o := k.sender (winners x)
  let z := points m α x
  let p := entry codes k c m α w x
  ⟨Fields.second o c z codes,send (t := S₂) p Routes.Closed w u (Link.splitColumn F 4 12),
    secondReadyFor o c z codes codes.first.encode (fun _ _ => rfl) _ p.ready _ u,(Fields.schedule k c m α x codes).2.1⟩

def last : Visit S₃ x.2.2 :=
  let o := k.sender (winners x)
  let z := points m α x
  let p := middle codes k c m α w x u
  ⟨Fields.third o c z codes,send (t := S₃) p (Outside S₁ S₂) w v (Link.splitColumn F 5 7),
    thirdReadyFor o c z codes codes.second.encode (fun _ _ => rfl) _ p.ready _ v,(Fields.schedule k c m α x codes).2.2⟩

theorem leftLink (r : Sender.Stage S₁) (eq : (entry codes k c m α w x).result Routes.Closed w u = r) :
    Follows (s := S₁) (t := S₂) codes.first (Link.splitColumn F 4 12) w r k.samples.1 k.left
      (middle codes k c m α w x u) := by
  subst r
  exact ⟨rfl,transfer (t := S₂) (entry codes k c m α w x) Routes.Closed w u
    (Link.splitColumn F 4 12) rfl k.left rfl⟩

theorem rightLink (r : Sender.Stage S₂)
    (eq : (middle codes k c m α w x u).result (Outside S₁ S₂) w v = r) :
    Follows (s := S₂) (t := S₃) codes.second (Link.splitColumn F 5 7) w r k.samples.2.1 k.right
      (last codes k c m α w x u v) := by
  subst r
  exact ⟨rfl,transfer (t := S₃) (middle codes k c m α w x u) (Outside S₁ S₂) w v
    (Link.splitColumn F 5 7) rfl k.right rfl⟩

/-- The first stage only needs its own draws and the mixed equation. -/
theorem entryAgree (k' : Controls) (b : StageDraw S₂) (d : StageDraw S₃) :
    let p := entry codes k' c m α w (x.1,b,d)
    let q := entry codes k c m α w x
    (p.out Routes.Closed w u).log = (q.out Routes.Closed w u).log ∧
      p.result Routes.Closed w u = q.result Routes.Closed w u :=
  Visit.agree _ _ _ _ _ rfl rfl

theorem leftFamily (pos : Query.Sample S₁) (weights : LinkWeights S₁) (b : StageDraw S₂) :
    Follows (s := S₁) (t := S₂) codes.first (Link.splitColumn F 4 12) w
      ((entry codes k c m α w x).result Routes.Closed w u) pos weights
      (middle codes (k.pickLeft pos weights) c m α w (x.1,b,x.2.2) u) :=
  leftLink codes _ _ _ _ _ _ _ _ (entryAgree codes k c m α w x u (k.pickLeft pos weights) b x.2.2).2

theorem middleAgree (pos : Query.Sample S₂) (weights : LinkWeights S₂) (d : StageDraw S₃)
    (endPos : Query.Sample S₃) :
    let k' := (k.pickRight pos weights).pickEnd endPos
    let p := middle codes k' c m α w (x.1,x.2.1,d) u
    let q := middle codes k c m α w x u
    (p.out (Outside S₁ S₂) w v).log = (q.out (Outside S₁ S₂) w v).log ∧
      p.result (Outside S₁ S₂) w v = q.result (Outside S₁ S₂) w v := by
  intro k' p q
  exact Follows.agree
    (leftLink codes k' c m α w (x.1,x.2.1,d) u _ (entryAgree codes k c m α w x u k' _ d).2)
    (leftLink codes k c m α w x u _ rfl) v

theorem rightFamily (pos : Query.Sample S₂) (weights : LinkWeights S₂) (d : StageDraw S₃) :
    Follows (s := S₂) (t := S₃) codes.second (Link.splitColumn F 5 7) w
      ((middle codes k c m α w x u).result (Outside S₁ S₂) w v) pos weights
      (last codes (k.pickRight pos weights) c m α w (x.1,x.2.1,d) u v) :=
  rightLink codes _ _ _ _ _ _ _ _ _ (middleAgree codes k c m α w x u v pos weights d k.samples.2.2).2

end Review.Protocol.Transcript
