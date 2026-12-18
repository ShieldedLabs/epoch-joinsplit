import Privacy.Carry
import Privacy.Points

/-! Recovery in the ideal challenge experiment. The field tape feeds the
sender and the local fold matrices. Only the running claim coefficients
and fold challenges are still parameters of the three stages. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete Offline
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {s : Ironwood.Outer.Schedule}

/-- Public fold challenges and the running claim before adding mask weights. -/
structure Rounds (s : Ironwood.Outer.Schedule) where
  r : Fin s.shape.depth → F
  coeff : ∀ i : Fin s.shape.depth, DriftLab.Binary.Table F s.shape.m (i.val + 1)

abbrev Sample (s : Ironwood.Outer.Schedule) := Fin s.queries ↪ s.Position

/-- The positions are fixed before averaging over the ordinary field draws.
The running claim may depend on those draws and the public inner response.
The subfield projection check can refuse on public data alone. -/
structure Sender (n : ℕ) where
  parent : Trees.Parent
  samples : Sample S₁ × Sample S₂ × Sample S₃
  ood : Fin OOD.count ↪ Fin n
  first : Crossing.Input n → Rounds S₁
  second : Crossing.Input n → Rounds S₂
  third : Crossing.Input n → Rounds S₃

namespace Sender
variable (o : Sender n)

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

def stage (x : Crossing.Input n) (start : ℕ) (code : Ironwood.Outer.RS.Code s F)
    (sample : Sample s) (r : Rounds s) : Coins s :=
  let t := OOD.stream o.ood x
  ⟨code,sample,OOD.entryPoints s t start,r.r,OOD.freshPoints s t start,r.coeff⟩

def base (x : Crossing.Input n) : Plan where
  parent := o.parent
  weights := 0
  first := o.stage x 0 Ironwood.Outer.RS.primary o.samples.1 (o.first x)
  second := o.stage x 4 Ironwood.Outer.RS.secondary o.samples.2.1 (o.second x)
  third := o.stage x 8 Ironwood.Outer.RS.exitCode o.samples.2.2 (o.third x)

abbrev plan := prepare o.base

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

structure Pass (z : Draws n) : Prop where
  closed : o.pattern.Closed
  middle : projects (o.plan z).first (o.plan z).second (by decide) (by decide)
  last : projects (o.plan z).second (o.plan z).third (by decide) (by decide)
  alpha : Draws.alpha z ≠ 0
  points : OOD.Regular o.ood z (o.plan z)
  regular : Offline.Regular (o.plan z)

def release (z : Draws n) := decide (o.Pass z)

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

def fold (ok : o.PositionTest) (i : Fin 13) : Block n i :=
  OOD.block i o.ood ⟨o.sample i,o.pattern.carried i,o.old i,ok i⟩

theorem sources (ok : o.PositionTest) {z : Draws n} (pass : o.Pass z) (i : Fin 13) :
    (o.fold ok i).Sources (o.plan z) z := by
  apply OOD.sources _ _ _ pass.points
  intro s d c t a
  cases a <;> exact ⟨rfl,rfl⟩

theorem ordered (z : Draws n) : Bases (o.plan z) :=
  ⟨additive_ordered _ _,additive_ordered _ _,additive_ordered _ _⟩

end Sender

end Ironwood.Privacy.RS.Query
