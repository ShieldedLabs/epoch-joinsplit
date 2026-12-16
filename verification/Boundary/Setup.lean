import Ironwood.Composition.Budget
import Security.Experiment
namespace Ironwood.Boundary
open Online
noncomputable def setup (_ : Security.Setup) := Setup.standard
structure Ready (u : Security.Setup) : Prop where
  valid : Valid (setup u)
theorem always_ready (u : Security.Setup) : Ready u := ⟨Setup.valid _⟩
end Ironwood.Boundary
