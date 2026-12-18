import Privacy.Carry
import Privacy.Running

/-! Recovery in the ideal challenge experiment. The field tape feeds the
sender and the local fold matrices. Each stage starts from the preceding
claim and the public draws determine every coefficient. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete Offline
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {s : Ironwood.Outer.Schedule}

abbrev Sample (s : Ironwood.Outer.Schedule) := Fin s.queries ↪ s.Position

/-- Fix the query positions, folds and mixing scalars. The independent
draws left to average over are the OOD points, mask weights and multiplier. -/
structure Sender where
  parent : Trees.Parent
  samples : Sample S₁ × Sample S₂ × Sample S₃
  first : Rounds S₁
  second : Rounds S₂
  third : Rounds S₃

namespace Sender
variable (o : Sender)

/-- A band is complete when every address with the same highest bit
is among the next openings. Zero forms its own band. -/
def incoming {u : Ironwood.Outer.Schedule} (old : Sample s) (next : Sample u) : Incoming s :=
  let seen := fun k => ∃ j, (next j).val = k
  ⟨old, Finset.univ.filter fun q =>
    let b := (old q).val / 2^u.shape.depth
    if b = 0 then seen 0 else
      let h := 2^b.log2
      ∀ j : Fin h, seen (h + j.val)⟩

def pattern : Pattern :=
  ⟨incoming o.samples.1 o.samples.2.1, incoming o.samples.2.1 o.samples.2.2⟩

def stage (x : Crossing.Input OOD.count) (start : ℕ) (code : Ironwood.Outer.RS.Code s F)
    (sample : Sample s) (r : Rounds s) (q : Running.Form s.shape.m s.shape.depth) : Coins s :=
  let t := OOD.stream x
  let fresh := OOD.freshPoints s t start
  ⟨code,sample,OOD.entryPoints s t start,r.r,fresh,
    fun i => Running.vector (Running.run r fresh q (i.val+1) i.isLt)⟩

open Ironwood.Outer (Link)
variable (c : Claim)

def base (x : Crossing.Input OOD.count) : Plan :=
  let a := stage x 0 Ironwood.Outer.RS.primary o.samples.1 o.first c.form
  let middle := Running.transfer o.first c.form a (Link.splitColumn F 4 12)
  let b := stage x 4 Ironwood.Outer.RS.secondary o.samples.2.1 o.second middle
  let last := Running.transfer o.second middle b (Link.splitColumn F 5 7)
  let d := stage x 8 Ironwood.Outer.RS.exitCode o.samples.2.2 o.third last
  ⟨o.parent,0,a,b,d⟩

abbrev plan := prepare (o.base c)

/-- Nonvanishing of the old reading on the odd endpoint at fixed exit.
Rust skips the comparison outside the small field. Round indices in
the mathematical sender count remaining folds. -/
def projects {u : Ironwood.Outer.Schedule} (old : Coins s) (next : Coins u)
    (fits : s.shape.m ≤ s.logN) (width : u.shape.depth ≤ s.shape.m) :=
  ∀ j (i : Fin u.shape.depth),
    let bit := Fin.castLE width i.rev
    let poly := Ironwood.Outer.RS.Additive.factor old.code.points fits bit
    let x := poly.eval (old.code.points (old.sample j))
    (1+x) * next.r i ≠ x

structure Pass (z : Draws OOD.count) : Prop where
  closed : o.pattern.Closed
  middle : projects (o.plan c z).first (o.plan c z).second (by decide) (by decide)
  last : projects (o.plan c z).second (o.plan c z).third (by decide) (by decide)
  alpha : Draws.alpha z ≠ 0
  points : OOD.Regular z (o.plan c z)
  regular : Offline.Regular (o.plan c z)

def release (z : Draws OOD.count) := decide (o.Pass c z)

def sample (i : Fin 13) : Sample (Fold.stage i) := by
  unfold Fold.stage
  split
  · exact o.samples.1
  split
  · exact o.samples.2.1
  · exact o.samples.2.2

/-- Insert the odd prefix into the old coefficient basis with the
consumed bits cleared. Every other coefficient is zero. -/
def embed (i : Fin 13) (stride : ℕ) (s : Ironwood.Outer.Schedule) :
    Fold.Grid i →ₗ[F] s.Column F :=
  LinearMap.pi fun j =>
    let b := (Ironwood.Coding.index _ j).val
    if h : b % stride = 0 ∧ b / stride < (Fold.recovery i).prefixSize then
      let address := (Fold.addressOf i).symm ⟨b / stride,h.2⟩
      (LinearMap.proj address.1 : (Fin (Fold.Height i) → F) →ₗ[F] F).comp (LinearMap.proj address.2)
    else 0

/-- Restore the same cleared bits on each surviving address. This is
the old RS reading restricted to the unconsumed suffix. -/
def inherited (i : Fin 13) (code : Ironwood.Outer.RS.Code s F) (k : ℕ) (a : ℕ) :
    Fold.Grid i →ₗ[F] F :=
  if h : a * 2^k < s.positions then
    (LinearMap.proj ⟨a * 2^k,h⟩).comp (code.encode.comp (embed i (2^k) s))
  else 0

def old (i : Fin 13) : Fold.Grid i →ₗ[F] (Fin (o.pattern.carried i) → F) :=
  LinearMap.pi fun j =>
    let x := (o.pattern.remaining i).orderEmbOfFin rfl j
    if i.val < 8 then inherited i Ironwood.Outer.RS.primary (i.val-4+1) x
    else inherited i Ironwood.Outer.RS.secondary (i.val-8+1) x

def PositionTest := ∀ i, Fold.PositionTest ⟨(Fold.profile i).val,o.sample i⟩ (o.old i)

def fold (ok : o.PositionTest) (i : Fin 13) : Block OOD.count i :=
  OOD.block i ⟨o.sample i,o.pattern.carried i,o.old i,ok i⟩

theorem sources (ok : o.PositionTest) {z : Draws OOD.count} (pass : o.Pass c z) (i : Fin 13) :
    (o.fold ok i).Sources (o.plan c z) z := by
  apply OOD.sources _ _ pass.points
  intro s d c t a
  cases a <;> exact ⟨rfl,rfl⟩

theorem ordered (z : Draws OOD.count) : Bases (o.plan c z) :=
  ⟨additive_ordered _ _,additive_ordered _ _,additive_ordered _ _⟩

/-- The flat weight propagation is exactly the folded public mask word. -/
private theorem installed {p : Plan} {d : ℕ} {coins : Coins s} {t : Input s}
    (a : AtStage p d coins t) (α : F) (w : Masks) (last : ℕ) (i : Fin s.shape.depth)
    (order : last-i.val = Fold.depth (s := s) d i) :
    (Fold.attach p α w last coins).coeff i =
      coins.coeff i + α • atDepth t coins.r (i.val+1) i.isLt (scatter w) := by
  funext x y
  simp only [Fold.attach,Pi.add_apply,Pi.smul_apply,smul_eq_mul,order,Fold.current a w i x y]

/-- Recover the announcement from the public claim and the three
disclosures, starting at the terminal word and working backwards. -/
theorem equations {z : Draws OOD.count} (pass : o.Pass c z) : Equations (o.plan c z) c := by
  refine ⟨pass.regular,?_⟩
  intro v valid first second third terminal
  let x := Draws.ordinary z
  let p := o.plan c z
  let b := o.base c x
  let w := Draws.weights z
  let α := Draws.alpha z
  let middle := Running.transfer o.first c.form p.first (Link.splitColumn F 4 12)
  let last := Running.transfer o.second middle p.second (Link.splitColumn F 5 7)
  suffices start : Running.score c.form α (scatter w) v = 0 by
    rw [Running.score,valid,zero_add] at start
    exact (mul_eq_zero.mp start).resolve_left pass.alpha
  apply Running.reverse (p := p) (w := w) o.first c.form .first rfl
    (fun i => installed (p := b) .first α w 3 i (by fin_cases i <;> rfl))
    (fun i => (pass.regular.first i).1) first
  apply Running.boundary (p := p) (w := w) o.first c.form .first rfl first
    (Link.splitColumn F 4 12) (Running.split_dot (n := 4) (m := 12))
  apply Running.reverse (p := p) (w := w) o.second middle .second rfl
    (fun i => installed (p := b) .second α w 7 i (by fin_cases i <;> rfl))
    (fun i => (pass.regular.second i).1) second
  apply Running.boundary (p := p) (w := w) o.second middle .second rfl second
    (Link.splitColumn F 5 7) (Running.split_dot (n := 5) (m := 7))
  apply Running.reverse (p := p) (w := w) o.third last .third rfl
    (fun i => installed (p := b) .third α w 12 i (by fin_cases i <;> rfl))
    (fun i => (pass.regular.third i).1) third
  change Running.score _ _ _ (p.terminal v) = 0
  simp only [Running.score,show p.terminal v = 0 from terminal,map_zero,mul_zero,add_zero]
  exact map_zero (Running.run o.third p.third.fresh last 0 (Nat.zero_le _))

end Sender
end Ironwood.Privacy.RS.Query
