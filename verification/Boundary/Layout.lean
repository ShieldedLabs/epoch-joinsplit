import Boundary.Placement

/-! Circuit addresses shared by the typed protocol, byte verifier and privacy proof. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab

namespace Simulator.Flow.Tagged
def messages {A : Type} : (n : ℕ) → (Fin n → A) → Messages A n
  | 0,_ => ()
  | n+1,w => (w 0,messages n (Fin.tail w))

end Simulator.Flow.Tagged

namespace Placement.Checked
open Ironwood.Composition Ironwood.Privacy Simulator.Flow.Tagged

variable {z : Ironwood.Privacy.Mask.Profile} (p : Checked z)

/-- Only used at occupied indices. The bound below rules out wraparound. -/
def slot (i : ℕ) : Slot := (Mask.address 16 4).symm (Fin.ofNat _ (p.entry i))

def layout : Layout where
  privateAt i := if p.entry i.val = N then none else some (p.slot i.val)
  pads := {
    a := p.slot N
    b := p.slot (N+1)
    frob := messages 7 fun i => p.slot (N+2+i.val)
    skip := fun i => p.slot (N+12+i.val)
    rounds := messages 21 fun i => (p.slot (N+75+2*i.val), p.slot (N+75+2*i.val+1))
  }
  r := p.slot (N+9)
  s := p.slot (N+10)
  c := p.slot (N+11)

theorem address {i : ℕ} (hi : i < size) (used : p.entry i ≠ N) :
    Commitment.Address.flat (p.slot i).1 (p.slot i).2 = p.entry i := by
  rw [← Mask.address_val,Prod.mk.eta,slot,Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt (p.occupied hi used).1.2.2

theorem prefix_empty (i : Fin N) (h : i.val < 13) : p.layout.privateAt i = none := by
  have e : p.entry i.val = N := by
    by_contra used
    exact h.not_ge (p.occupied (i.isLt.trans_le (Nat.le_add_right ..)) used).1.1
  exact ite_eq_left e

end Placement.Checked
end Ironwood.Boundary
