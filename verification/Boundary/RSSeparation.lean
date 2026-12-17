import Ironwood.Privacy.Simulation.Plain
import Ironwood.Privacy.Algebra.Order

/-! The bridge observes only slots outside the RS mask support. -/
noncomputable section
namespace Ironwood.Privacy.Bridge
open Ironwood.Composition Ironwood.Commitment.Address

def Available (profile : Mask.Profile) (j : Slot) := ¬Mask.marked profile 13 (flat j.1 j.2)

/-- A property of the public placement, independent of the challenge.
All reads in the bridge must ignore reserved positions. -/
structure Separated (profile : Mask.Profile) (L : Layout) : Prop where
  witness : ∀ i j, L.privateAt i = some j → Available profile j
  pads : ∀ t z, (∀ j, Available profile j → get t j = get z j) → L.readPads t = L.readPads z
  r : Available profile L.r
  s : Available profile L.s
  c : Available profile L.c

end Ironwood.Privacy.Bridge
