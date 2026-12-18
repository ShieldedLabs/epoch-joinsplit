import Ironwood.Composition.Budget
import Security.Experiment
import Review.Protocol.Basis
namespace Ironwood.Boundary
open Online
/-- The first family stamp keeps the raw query index in the low half
and the submitted basis word in the high half. Both are fixed before
the entry challenges. No uniformity of the submitted word is needed. -/
noncomputable def basisSetup (z : BitVec 128) :=
  Review.Protocol.setup (Commitment.LaneCodec.bits.symm z)

noncomputable def setup (_ : Security.Setup) : Codes := fun a => basisSetup a.state.2
structure Ready (u : Security.Setup) : Prop where
  valid : ∀ a, Valid (setup u a)
theorem always_ready (u : Security.Setup) : Ready u := ⟨fun _ => Setup.valid _⟩
end Ironwood.Boundary
