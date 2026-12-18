import Privacy.Positions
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

abbrev Positions := Sample S₁ × Sample S₂ × Sample S₃

/-- Fix the query positions, folds and mixing scalars. The independent
draws left to average over are the OOD points, mask weights and multiplier. -/
structure Sender where
  parent : Trees.Parent
  samples : Positions
  first : Rounds S₁
  second : Rounds S₂
  third : Rounds S₃

namespace Sender
variable (o : Sender)

def stage (x : Crossing.Input OOD.count) (start : ℕ) (code : Ironwood.Outer.RS.Code s F)
    (sample : Sample s) (r : Rounds s) (q : Running.Form s.shape.m s.shape.depth) : Coins s :=
  let t := OOD.stream x
  let fresh := OOD.freshPoints s t start
  ⟨code,sample,OOD.entryPoints s t start,r.r,fresh,
    fun i => Running.vector (Running.run r fresh q (i.val+1) i.isLt)⟩

open Ironwood.Outer (Link)
variable (c : Claim)

def withCodes (one : Outer.RS.Code S₁ F) (two : Outer.RS.Code S₂ F) (x : Crossing.Input OOD.count) : Plan :=
  let a := stage x 0 one o.samples.1 o.first c.lhs
  let middle := Running.transfer o.first c.lhs a (Link.splitColumn F 4 12)
  let b := stage x 4 two o.samples.2.1 o.second middle
  let last := Running.transfer o.second middle b (Link.splitColumn F 5 7)
  let d := stage x 8 Ironwood.Outer.RS.exitCode o.samples.2.2 o.third last
  ⟨o.parent,0,a,b,d⟩

def base := o.withCodes c Outer.RS.primary Outer.RS.secondary

abbrev plan := prepare (o.base c)

/-- Nonvanishing of the old reading on the odd endpoint at fixed exit.
Rust skips the comparison outside the small field. Round indices in
the mathematical sender count remaining folds. -/
def projects (old : Coins s) (r : F) (fits : s.shape.m ≤ s.logN) (pos : 0 < s.shape.m) :=
  ∀ j, let poly := Ironwood.Outer.RS.Additive.factor old.code.points fits ⟨0,pos⟩
       let x := poly.eval (old.code.points (old.sample j))
       (1+x) * r ≠ x

def atFold (xs : Positions) (i : Fin 13) : Sample (Fold.stage i) := by
  unfold Fold.stage
  split_ifs
  · exact xs.1
  · exact xs.2.1
  · exact xs.2.2

/-- Embed the odd prefix in the even slots. In the additive RS basis
this reads the suffix with the low bit removed. -/
def embed (i : Fin 13) (s : Ironwood.Outer.Schedule) :
    Fold.Grid i →ₗ[F] s.Column F :=
  LinearMap.pi fun j =>
    let b := (Ironwood.Coding.index _ j).val
    if h : b % 2 = 0 ∧ b / 2 < (Fold.recovery i).prefixSize then
      let address := (Fold.addressOf i).symm ⟨b / 2,h.2⟩
      (LinearMap.proj address.1 : (Fin (Fold.Height i) → F) →ₗ[F] F).comp (LinearMap.proj address.2)
    else 0

def suffix (i : Fin 13) (code : Outer.RS.Code s F) (xs : Sample s) :
    Fold.Grid i →ₗ[F] (Fin s.queries → F) :=
  LinearMap.pi fun j => (LinearMap.proj (xs j)).comp (code.encode.comp (embed i s))

def inheritedAt (xs : Positions) : (i : Fin 13) → Fold.Grid i →ₗ[F] (Fin (Fold.inherited i) → F)
  | ⟨4,_⟩ => suffix 4 Outer.RS.primary xs.1
  | ⟨8,_⟩ => suffix 8 Outer.RS.secondary xs.2.1
  | _ => 0

/-- Can the masks realize every inherited reading without changing
the new openings? Only the two boundary folds have inherited readings. -/
def Eligible (xs : Positions) : Prop :=
  Fold.PositionTest (i := 4) ⟨Outer.RS.secondary,xs.2.1⟩ (suffix 4 Outer.RS.primary xs.1) ∧
  Fold.PositionTest (i := 8) ⟨Outer.RS.exitCode,xs.2.2⟩ (suffix 8 Outer.RS.secondary xs.2.1)

theorem eligible_iff (xs : Positions) :
    Eligible xs ↔ ∀ i, Fold.PositionTest ⟨(Fold.profile i).val,atFold xs i⟩ (inheritedAt xs i) := by
  refine ⟨?_,fun h => ⟨h 4,h 8⟩⟩
  intro ok i
  by_cases hit : i = 4
  · subst i; exact ok.1
  by_cases last : i = 8
  · subst i; exact ok.2
  have empty : Fold.inherited i = 0 := by
    rw [Fold.inherited,ite_eq_right (show i.val ≠ 4 from fun e => hit (Fin.ext e)),
      ite_eq_right (show i.val ≠ 8 from fun e => last (Fin.ext e))]
  let : IsEmpty (Fin (Fold.inherited i)) := by rw [empty]; infer_instance
  intro y
  refine ⟨0,fun _ _ _ => rfl,?_,funext fun j => isEmptyElim j⟩
  exact add_left_cancel (by rw [← Fold.openings_add _ 0 0,add_zero,add_zero])

abbrev sample := atFold o.samples
abbrev old := inheritedAt o.samples
abbrev FullRank := Eligible o.samples

structure Pass (z : Draws OOD.count) : Prop where
  positions : Eligible o.samples
  middle : projects (o.plan c z).first ((o.plan c z).second.r ⟨3,by decide⟩) (by decide) (by decide)
  last : projects (o.plan c z).second ((o.plan c z).third.r ⟨4,by decide⟩) (by decide) (by decide)
  alpha : Draws.alpha z ≠ 0
  points : OOD.Regular z (o.plan c z)
  regular : Offline.Regular (o.plan c z)

def release (z : Draws OOD.count) := decide (o.Pass c z)

def fold (ok : o.FullRank) (i : Fin 13) : Block OOD.count i :=
  OOD.block i ⟨o.sample i,o.old i,(eligible_iff _).mp ok i⟩

theorem sources (ok : o.FullRank) {z : Draws OOD.count} (pass : o.Pass c z) (i : Fin 13) :
    (o.fold ok i).Sources (o.plan c z) z := by
  apply OOD.sources _ _ pass.points
  intro s d c t a
  cases a <;> exact ⟨rfl,rfl⟩

theorem ordered (z : Draws OOD.count) : Bases (o.plan c z) :=
  ⟨additive_ordered _ _,additive_ordered _ _,additive_ordered _ _⟩

/-- The flat weight propagation is exactly the folded public mask word. -/
theorem installed {p : Plan} {d : ℕ} {coins : Coins s} {t : Input s}
    (a : AtStage p d coins t) (α : F) (w : Masks) (last : ℕ) (i : Fin s.shape.depth)
    (order : last-i.val = Fold.depth (s := s) d i) :
    (Fold.attach p α w last coins).coeff i =
      coins.coeff i + α • atDepth t coins.r (i.val+1) i.isLt (scatter w) := by
  funext x y
  simp only [Fold.attach,Pi.add_apply,Pi.smul_apply,smul_eq_mul,order,Fold.current a w i x y]

/-- Recover the announcement from the public claim and the three
disclosures, starting at the terminal word and working backwards. -/
theorem equationsFor (one : Outer.RS.Code S₁ F) (two : Outer.RS.Code S₂ F)
    {z : Draws OOD.count} (reg : FoldChecks (prepare (o.withCodes c one two) z))
    (nz : Draws.alpha z ≠ 0) : Equations (prepare (o.withCodes c one two) z) c := by
  refine ⟨reg,?_⟩
  intro v valid first second third terminal
  let x := Draws.ordinary z
  let p := prepare (o.withCodes c one two) z
  let b := o.withCodes c one two x
  let w := Draws.weights z
  let α := Draws.alpha z
  let middle := Running.transfer o.first c.lhs p.first (Link.splitColumn F 4 12)
  let last := Running.transfer o.second middle p.second (Link.splitColumn F 5 7)
  suffices start : Running.score c.lhs α (scatter w) v = 0 by
    rw [Running.score,valid,zero_add] at start
    exact (mul_eq_zero.mp start).resolve_left nz
  apply Running.reverse (p := p) (w := w) o.first c.lhs .first rfl
    (fun i => installed (p := b) .first α w 3 i (by fin_cases i <;> rfl))
    (fun i => (reg.first i).1) first
  apply Running.boundary (p := p) (w := w) o.first c.lhs .first rfl first
    (Link.splitColumn F 4 12) (Running.split_dot (n := 4) (m := 12))
  apply Running.reverse (p := p) (w := w) o.second middle .second rfl
    (fun i => installed (p := b) .second α w 7 i (by fin_cases i <;> rfl))
    (fun i => (reg.second i).1) second
  apply Running.boundary (p := p) (w := w) o.second middle .second rfl second
    (Link.splitColumn F 5 7) (Running.split_dot (n := 5) (m := 7))
  apply Running.reverse (p := p) (w := w) o.third last .third rfl
    (fun i => installed (p := b) .third α w 12 i (by fin_cases i <;> rfl))
    (fun i => (reg.third i).1) third
  change Running.score _ _ _ (p.terminal v) = 0
  simp only [Running.score,show p.terminal v = 0 from terminal,map_zero,mul_zero,add_zero]
  exact map_zero (Running.run o.third p.third.fresh last 0 (Nat.zero_le _))

theorem equations {z : Draws OOD.count} (pass : o.Pass c z) : Equations (o.plan c z) c :=
  o.equationsFor c Outer.RS.primary Outer.RS.secondary pass.regular.folds pass.alpha

end Sender
end Ironwood.Privacy.RS.Query
