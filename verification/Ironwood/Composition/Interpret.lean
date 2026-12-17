module
public import Ironwood.Composition.Requests

/-! A simulator can reuse its existing parsers for the reduction's trial
types. The conversion to the flat oracle answer is confined to the public
draw. Every pad recovers exactly what its own parser would have read. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open Ironwood.Inner

variable {S C : Type} (question : S → Question) (label : Attempts.Label)
    (parse : ∀ s, C ≃ Trial ((question s).localKey,label))

def encodeDraw (s : S) : C ≃ (question s).sample :=
  (parse s).trans (Equiv.cast ((question s).trial label).symm)

def interpret (s : S) (atPad : Pads → S) : Masked where
  publicKey := (question s,label)
  atPad p := (question (atPad p),label)
  identify p := (encodeDraw question label parse s).symm.trans (encodeDraw question label parse (atPad p))

theorem read_interpret (s : S) (atPad : Pads → S) (p : Pads) (coins : C) :
    (interpret question label parse s atPad).read p (encodeDraw question label parse s coins) =
      parse (atPad p) coins := by
  change Equiv.cast ((question (atPad p)).trial label)
    (encodeDraw question label parse (atPad p)
      ((encodeDraw question label parse s).symm (encodeDraw question label parse s coins))) = _
  rw [Equiv.symm_apply_apply]
  simp [encodeDraw]

end Ironwood.Composition
