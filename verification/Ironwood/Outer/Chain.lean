module
public import Ironwood.Outer.Routes

/-! Compose two links and a terminal disclosure on a single oracle.
The schedules, words and column readers may differ at each stage. Both
profiles end with the same 128-element terminal reconstruction. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding
open scoped Classical

/-- All data used in the forward reductions and backward extraction.
The layout equivalences explain how an exit column becomes the next table. -/
structure Chain (a b : Schedule) (F : Type) [Field F] where
  start : Block a F
  middle : Block b F
  last : Block Third.schedule F
  left : Block.Layout a b F
  right : Block.Layout b Third.schedule F

namespace Chain
variable {a b : Schedule} {F D : Type} [Field F] [Fintype F]
    (c : Chain a b F) (O : D → Type)
set_option synthInstance.maxSize 2048

def first := (Routes.first O F a b).move
  (a.stage c.start.encode c.start.word (Routes.rest₁ O F a b))

def second := (Routes.second O F a b).move
  ((c.start.link c.middle c.left).through (Routes.rest₂ O F a b))

def third := (Routes.third O F a b).move
  ((c.middle.link c.last c.right).through (Routes.rest₃ O F a b))

def terminal := (Routes.terminal O F a b).move
  (Terminal.finish (Routes.rest₄ O F a b) c.last.view c.last.decode)

def protocol := (c.first O).compose ((c.second O).compose
  ((c.third O).compose (c.terminal O)))

/-- The decoder contracts live in the blocks. Numerical certificates and
list bounds are only needed for the security theorem. -/
structure Valid : Prop where
  first : a.Valid
  second : b.Valid
  firstPrice : Disclosure.Price a.positions a.cutoff a.width a.queries Schedule.Q
  secondPrice : Disclosure.Price b.positions b.cutoff b.width b.queries Schedule.Q
  start : c.start.Bounds
  middle : c.middle.Bounds
  last : c.last.Bounds

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
  (card : Fintype.card F = Schedule.Q)

include card in
theorem finish_account [DecidableEq D] (z : Block Third.schedule F) :
    Accounted (Terminal.finish O z.view z.decode) (Log.weightedCount Terminal.rate) := by
  apply Terminal.sound O _ _ z.correct
  change Disclosure.Price (Fintype.card Third.schedule.Position) Third.schedule.cutoff
    Third.schedule.width Third.schedule.queries (q F)
  unfold q
  rw [card,Fintype.card_fin]
  exact Disclosure.third

variable [Nonempty (Fin a.queries ↪ a.Position)] [Nonempty (Fin b.queries ↪ b.Position)]
include card

theorem sound (ok : c.Valid) : Sound (c.protocol O)
    (Log.weightedCount (Routes.rate F a b)) := by
  have one := (Routes.first O F a b).sound _
    (Schedule.sound c.start.encode c.start.word (Routes.rest₁ O F a b)
      ok.first card ok.start).weighted (Routes.first_cost O F a b)
  have two := (Routes.second O F a b).sound _
    (c.start.through_sound c.middle (Routes.rest₂ O F a b) c.left card
      ok.second ok.middle ok.firstPrice).weighted (Routes.second_cost O F a b)
  have three := (Routes.third O F a b).sound _
    (c.middle.through_sound c.last (Routes.rest₃ O F a b) c.right card
      Third.certificate ok.last ok.secondPrice).weighted (Routes.third_cost O F a b)
  have four := (Routes.terminal O F a b).sound _
    (finish_account (Routes.rest₄ O F a b) card c.last).weighted (Routes.terminal_cost O F a b)
  have chain := one.composeRates (two.composeRates (three.composeRates four))
  simp only [Routes.accounting] at chain
  exact chain

/-- For fixed partial words the claim and proof may be chosen adaptively.
Each distinct outer key costs one field guess, including abandoned trials. -/
theorem knowledge (ok : c.Valid) :
    let r := c.protocol O
    KnowledgeSound c.start.view.valid r.verify (fun l x m => r.extract l x m ())
      (fun l => (Routes.attempts O F a b l : ℝ) / 2^128) := by
  rw [← funext (Routes.total O F a b card)]
  apply (c.sound O card ok).knowledge
  exact fun _ _ _ w h v => ⟨w,h,v⟩

end Chain
end Ironwood.Outer
