module
public import Ironwood.Outer.Backward
public import Drift.Decoding.Proofs.Reader

/-! Replace the reduction's proof-only candidate tests by three batches of
scalar decodes. Replay collects the public paths once. Each batch computes
one support and shares its interpolation plan across all lanes. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open Drift Binary Folding
open scoped Classical

variable {F D : Type} [Field F] {a b : Schedule}

abbrev Scalar (s : Schedule) (F : Type) := Drift.Coding.Decode.Reader F s.Position s.shape.m

/-- Successful ideal reads are preserved. Outside the correction radius the
implementation can return any value. -/
def Block.Implements (z : Block a F) (read : Scalar a F) :=
  ∀ x h t, recover (s := a.shape) z.view z.decode x h = some t →
    Drift.Coding.Decode.batch (s := a.shape) z.view read (State.path (s := a.shape) x) h = t

theorem Block.direct (z : Block a F) (read : Scalar a F)
    (eq : z.decode = Drift.Coding.Decode.single read) : z.Implements read := by
  intro x h t hit
  unfold recover at hit
  obtain ⟨w,found,check⟩ := Option.bind_eq_some_iff.mp hit
  split at check
  · cases check
    rw [eq,Drift.Coding.Decode.batch_eq (s := a.shape)] at found
    exact Option.some.inj found
  · contradiction

theorem Block.restricted (z : Block a F) (read : Scalar a F)
    (ok : Drift.Coding.Decode.Correct z.encode read (a.cutoff + 1))
    {source} (eq : z.decode = Distance.restrict (s := a.shape) z.view (a.cutoff + 1) source) :
    z.Implements read := by
  intro x h t hit
  rw [eq] at hit
  have found := Distance.columns z.view _ (Drift.Coding.Decode.disclosure (s := a.shape) z.view read ok) hit
  rw [Drift.Coding.Decode.batch_eq (s := a.shape)] at found
  exact Option.some.inj found

namespace Chain

structure Readers (a b : Schedule) (F : Type) where
  first : Scalar a F
  second : Scalar b F
  third : Scalar Third.schedule F

variable (c : Chain a b F) (r : Readers a b F)

structure Implements : Prop where
  first : c.start.Implements r.first
  second : c.middle.Implements r.second
  third : c.last.Implements r.third

def backward (x : Path F a.shape.depth 0) (y : Path F b.shape.depth 0)
    (z : Path F Third.schedule.shape.depth 0) (column : Terminal.Column F) :=
  let t₃ := Drift.Coding.Decode.batch (s := Third.schedule.shape) c.last.view r.third z column
  let t₂ := Drift.Coding.Decode.batch (s := b.shape) c.middle.view r.second y (c.right.symm t₃)
  Drift.Coding.Decode.batch (s := a.shape) c.start.view r.first x (c.left.symm t₂)

theorem backward_eq (ok : c.Implements r) {x y z col t₁ t₂ t₃}
    (first : recover (s := a.shape) c.start.view c.start.decode x (c.left.symm t₂) = some t₁)
    (second : recover (s := b.shape) c.middle.view c.middle.decode y (c.right.symm t₃) = some t₂)
    (last : recover (s := Third.schedule.shape) c.last.view c.last.decode z col = some t₃) :
    c.backward r x.path y.path z.path col = t₁ := by
  simp only [backward,ok.third _ _ _ last,ok.second _ _ _ second,ok.first _ _ _ first]

abbrev LinkMessage (s : Shape) (F : Type) :=
  ((Fin s.anchors → F) × Link.Trial × Link.Trial × Unit) × Wire.Rounds F s s.depth

abbrev Message (a b : Schedule) (F : Type) :=
  ((Fin a.shape.anchors → F) × Wire.Rounds F a.shape a.shape.depth) ×
    LinkMessage b.shape F × LinkMessage Third.schedule.shape F × Terminal.Message F

variable [Fintype F] (O : D → Type)
set_option synthInstance.maxSize 2048

def extract (l : Log (Routes.oracle O F a b)) (claim : Binary.Sum F a.shape.m a.shape.depth)
    (m : Message a b F) := do
  let x ← ((c.first O).reduce claim m.1).replay l
  let y ← ((c.second O).reduce x m.2.1).replay l
  let z ← ((c.third O).reduce y m.2.2.1).replay l
  let col ← Terminal.reconstruct z m.2.2.2.1
  return c.backward r x.path y.path z.path col

theorem extract_eq (ok : c.Implements r) {l x m w}
    (found : (c.protocol O).extract l x m () = some w) :
    c.extract r O l x m = some w := by
  obtain ⟨s₁,e₁,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨t₁,h₁,h₀⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s₂,e₂,h⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨t₂,h₂,left⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s₃,e₃,h⟩ := Option.bind_eq_some_iff.mp h₂
  obtain ⟨t₃,h₃,right⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨col,e₄,last⟩ := Option.bind_eq_some_iff.mp h₃
  have same := stage_back (Routes.rest₁ O F a b) c.start.view
    (a.ambiguous c.start.encode c.start.word) h₀
  have hit₁ := Link.through_back (Routes.rest₂ O F a b) (c.start.link c.middle c.left) left
  have hit₂ := Link.through_back (Routes.rest₃ O F a b) (c.middle.link c.last c.right) right
  have read := c.backward_eq r ok (x := s₁) (y := s₂) (z := s₃)
    (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (col := col) hit₁ hit₂ last
  simp only [extract,e₁,e₂,e₃,e₄,bind,Option.bind_some,pure,read,same]

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
  [Nonempty (Fin a.queries ↪ a.Position)] [Nonempty (Fin b.queries ↪ b.Position)]

theorem extraction (card : Fintype.card F = Schedule.Q) (valid : c.Valid)
    (ok : c.Implements r) :
    KnowledgeSound c.start.view.valid (c.protocol O).verify (c.extract r O)
      (fun l => (Routes.attempts O F a b l : ℝ) / 2^128) := by
  rw [← funext (Routes.total O F a b card)]
  apply (c.sound O card valid).knowledge
  exact fun _ _ _ w found h => ⟨w,c.extract_eq r O ok found,h⟩

end Chain
end Ironwood.Outer
