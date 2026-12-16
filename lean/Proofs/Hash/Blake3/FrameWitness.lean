import Proofs.Arithmetic.Binary.LinearGates
import Proofs.Hash.Blake3.Aligned
import Proofs.Hash.Blake3.Complete

namespace Ironwood.R1CS.Circuit.Blake3.Aligned
open HashBased.BLAKE3 HashBased.BLAKE3.Pins
open JoinSplit PackedAdder

def checkWitness (b : ChipBody) := Forward.checkPivots b 0 897 11008 &&
  (List.range (64*b.packets-11008)).all fun j => gateAt b (11008+j) [] [] []

/-- The whole deployed aligned BLAKE3 frame, including the 5,376 padding
gates, is satisfiable for every 896-bit input. Its declared 256 bits return
the independent compression digest on those same inputs. -/
theorem complete {d : ChipDef} (abi : checkChip d) (writer : checkWitness d.body)
    (w : Nat → Bool) (unit : w 0=true) :
    ∃ v, JoinSplit.Reduction.Agree 897 w v ∧ d.body.LocalHolds v ∧
      ∀ k : Fin 256, ((d.output[k.val]?.getD #[]).foldl (fun acc pin => acc ^^ v pin) false) =
        digestBit w k := by
  obtain ⟨pivot,pad⟩ := Bool.and_eq_true_iff.mp writer
  obtain ⟨v,keep,run⟩ := Forward.completePivots pivot w unit (by decide)
  have sat : d.body.LocalHolds v := by
    intro e
    by_cases small : e.val<11008
    · change HoldsAt d.body v e.val
      simpa only [Nat.zero_add] using run v (fun _ _ => rfl) e.val small
    · have g := List.all_eq_true.mp pad (e.val-11008) (List.mem_range.mpr (by have := e.isLt;omega))
      rw [show 11008+(e.val-11008)=e.val by omega] at g
      exact (gateAt_iff g v).mpr rfl
  refine ⟨v,keep,sat,fun k => ?_⟩
  have ret := returned_bit abi sat ((keep 0 (by decide)).symm.trans unit) k
  obtain ⟨cv,msg,md⟩ := bindInputs w v keep
  rw [cv,msg,md 0 (by decide),md 1 (by decide),md 2 (by decide),md 3 (by decide)] at ret
  exact ret

end Ironwood.R1CS.Circuit.Blake3.Aligned
