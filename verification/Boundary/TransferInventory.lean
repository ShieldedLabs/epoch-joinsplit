import Boundary.Packed
import Proofs.Recovery.TransferWords

/-! Gather only the requested logical words. The transfer conversion sees
a cache with zero elsewhere, so it cannot consult the decoded table again. -/
noncomputable section
namespace Ironwood.Boundary.Inventory
open R1CS R1CS.Circuit.JoinSplit Ironwood.Composition

variable {C : ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)

def gather (w : Packed) (xs : List ℕ) :=
  xs.map fun i => (i,if h : i < C.numWords then
    half (Commitment.LaneCodec.bits (w ⟨i/2,by have := d.words; unfold N; omega⟩)) i else 0)

def cached : List (ℕ × BitVec 64) → ℕ → BitVec 64
  | [],_ => 0
  | (k,v)::xs,i => if i = k then v else cached xs i

theorem agrees (w : Packed) (xs : List ℕ) :
    TransferWords.Same (fun i => cached (gather d w xs) i.val) (words d (bits w)) xs := by
  intro i mem
  induction xs with
  | nil => contradiction
  | cons k xs ih =>
    simp only [gather,List.map_cons,cached]
    by_cases eq : i.val = k
    · subst k
      rw [ite_eq_left rfl,dite_eq_left i.isLt,unpack_half]
    · rw [ite_eq_right eq]
      exact ih ((List.mem_cons.mp mem).resolve_left eq)

def finish (x : Security.Public) (w : Packed) :=
  let data := gather d w (TransferWords.needed cert.root.groups)
  ((Recovery.extract cert x (fun i => cached data i.val)).map Prod.snd,data.length)

theorem finish_eq (x : Security.Public) (w : Packed) :
    finish d cert x w = (decode d cert x w,342) := by
  unfold finish decode Recovery.extract TransferProof.decode
  dsimp only
  rw [TransferWords.transfer cert.root.groups (agrees d w _)]
  simp only [gather,List.length_map,TransferWords.length]

end Ironwood.Boundary.Inventory
