import Boundary.Placement
import Boundary.IndexedDecoder
import Boundary.OuterSimulation

/-! A single placement drives the claim, the verifier and the decoder.
The public statement changes only the public prefix of the witness. -/
noncomputable section
namespace Ironwood.Boundary.Placement.Checked
open Ironwood.Composition Ironwood.Privacy Simulator.Flow.Tagged
open Security Simulator.Flow.Pipe

variable (p : Checked)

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

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (seed : Setup → Digest)

def verify : Verify := verifier (fun _ => p.layout) seed kernel.dimensions

def recover := Index.decoder kernel.dimensions kernel.certificate p.layout.privateAt
  (reader (fun _ => p.layout) seed kernel.dimensions)

/-- The reference decoder uses full verifier replay. -/
theorem reference : Verification Ready (p.verify kernel seed) (p.recover kernel seed) := by
  unfold recover
  rw [Index.decoder_eq]
  exact Simulator.Flow.Pipe.verified (fun _ => p.layout) seed kernel.dimensions
    kernel.certificate p.layout.privateAt (fun _ => rfl)

end Ironwood.Boundary.Placement.Checked
