import Review.Challenges.Stability

/-! Compare two completions of a partial field draw. At each stage the
sender has already seen its own pins and rolls. Changing anything later
preserves both its reply and its entire local query log. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Outer Binary Folding Privacy.RS Privacy.RS.Concrete
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {s t : Schedule} {D : Type}

abbrev Mix (s : Schedule) (r : Sender.Stage s) := Link.Index r.exit s.queries → F

def carried (layout : Sender.Split s t.shape) (r : Sender.Stage s)
    (pos : Query.Sample s) (v : Mix s r) :=
  Boundary.carry (s := s) (b := t.shape) (fun u i => Boundary.encode u i.val) layout.symm
    r.exit pos (Sender.values s r pos) v

/-- A stage of a plan with the equation that enters it. -/
structure Visit (s : Schedule) (x : StageDraw s) where
  a : Stage s
  input : Binary.Sum F s.shape.m s.shape.depth
  ready : Ready a input
  fit : Matches x a

namespace Visit
variable {x : StageDraw s} (p q : Visit s x) (O : D → Type)
  (w : Composition.Word) (u : Attempts s)

def out := render O p.a p.input (disclose p.a.c p.a.t w) u
def result := (p.out O w u).result p.a w
def send (layout : Sender.Split s t.shape) :=
  link O p.a (disclose p.a.c p.a.t w) (p.out O w u) (b := t.shape) layout

theorem agree (input : p.input = q.input) (table : p.a.t w = q.a.t w) :
    (p.out O w u).log = (q.out O w u).log ∧ p.result O w u = q.result O w u := by
  rcases p with ⟨a,i,ha,ma⟩
  rcases q with ⟨b,j,hb,mb⟩
  change i = j at input
  subst j
  exact stable O w a b u i ha hb (ma.1.trans mb.1.symm) (ma.2.trans mb.2.symm) table

theorem transfer (layout : Sender.Split s t.shape)
    (depth : s.shape.depth = 4)
    (code : ∀ y i, Boundary.encode y i.val = p.a.c.code.encode y i)
    (v : LinkWeights s) (control : p.a.r = rounds (closing x) v)
    (r : Sender.Stage s) (eq : p.result O w u = r) :
    ∃ cnt : r.exit.count = s.shape.fresh 0,
      carried (t := t) layout r p.a.c.sample (reindex s r.exit cnt v) =
        p.send (t := t) O w u layout := by
  subst r
  let d := disclose p.a.c p.a.t w
  obtain ⟨cnt,weights⟩ := weightsAtExit O p.a u p.input d (by omega) x v control
  have positions : values p.a d = Sender.values s (p.result O w u) p.a.c.sample :=
    values_eq p.a w depth code
  refine ⟨cnt,?_⟩
  unfold send out link carried
  rw [positions,weights]
  rfl

end Visit

variable (k : Controls) (c : Concrete.Claim) (m : Masks) (α : F)
  (w : Composition.Word) (x : Three) (u : Attempts S₁) (v : Attempts S₂)

def entry : Visit S₁ x.1 :=
  let o := k.sender (winners x)
  let z := points m α x
  ⟨first o c z,mixed m α w c,by
    rw [← initial_eq k m α w c x]
    exact firstReady _ _ _ _,(schedule k c m α x).1⟩

def middle : Visit S₂ x.2.1 :=
  let o := k.sender (winners x)
  let z := points m α x
  let p := entry k c m α w x
  ⟨second o c z,p.send (t := S₂) Routes.Closed w u (Link.splitColumn F 4 12),
    secondReady o c z _ p.ready _ u,(schedule k c m α x).2.1⟩

def last : Visit S₃ x.2.2 :=
  let o := k.sender (winners x)
  let z := points m α x
  let p := middle k c m α w x u
  ⟨third o c z,p.send (t := S₃) (Outside S₁ S₂) w v (Link.splitColumn F 5 7),
    thirdReady o c z _ p.ready _ v,(schedule k c m α x).2.2⟩

/-- The column and equation in the next plan are the ones obtained
from the actual sender result, sampled positions and link weights. -/
structure Follows (layout : Sender.Split s t.shape) (w : Composition.Word)
    (r : Sender.Stage s) (pos : Query.Sample s) (weights : LinkWeights s)
    {y : StageDraw t} (p : Visit t y) : Prop where
  table : p.a.t w = layout r.column
  input : ∃ cnt : r.exit.count = s.shape.fresh 0,
    carried (t := t) layout r pos (reindex s r.exit cnt weights) = p.input

theorem Follows.agree {layout : Sender.Split s t.shape} {w : Composition.Word}
    {r : Sender.Stage s} {pos : Query.Sample s} {weights : LinkWeights s}
    {y : StageDraw t} {p q : Visit t y}
    (a : Follows (t := t) layout w r pos weights p)
    (b : Follows (t := t) layout w r pos weights q) (jobs : Attempts t) :
    (p.out (Outside s t) w jobs).log = (q.out (Outside s t) w jobs).log ∧
    p.result (Outside s t) w jobs = q.result (Outside s t) w jobs := by
  obtain ⟨_,hp⟩ := a.input
  obtain ⟨_,hq⟩ := b.input
  exact p.agree q _ w jobs (hp.symm.trans hq) (a.table.trans b.table.symm)

theorem leftLink (r : Sender.Stage S₁) (eq : (entry k c m α w x).result Routes.Closed w u = r) :
    Follows (s := S₁) (t := S₂) (Link.splitColumn F 4 12) w r k.samples.1 k.left
      (middle k c m α w x u) := by
  subst r
  exact ⟨rfl,(entry k c m α w x).transfer (t := S₂) Routes.Closed w u
    (Link.splitColumn F 4 12) rfl (Boundary.encode_eq (s := S₁) (by decide) (by decide))
    k.left rfl _ rfl⟩

theorem rightLink (r : Sender.Stage S₂)
    (eq : (middle k c m α w x u).result (Outside S₁ S₂) w v = r) :
    Follows (s := S₂) (t := S₃) (Link.splitColumn F 5 7) w r k.samples.2.1 k.right
      (last k c m α w x u v) := by
  subst r
  exact ⟨rfl,(middle k c m α w x u).transfer (t := S₃) (Outside S₁ S₂) w v
    (Link.splitColumn F 5 7) rfl (Boundary.encode_eq (s := S₂) (by decide) (by decide))
    k.right rfl _ rfl⟩

end Review.Fields
