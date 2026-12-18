import Proofs.Curve.VariableBase.Placement
import Proofs.Transaction.Assembly.OpeningTransport

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PoseidonProof TransferInputs RecoveryBlake2 RecoveryJoinSplit

/-- The input frame sends the two coordinates and selected viewing key,
then receives the diversified public key on the next 510 pins. -/
private theorem seed_input {p t i w} (h : InputValues p t i w) {k : Nat} (hk : k < 765) :
    seed t i (1+k) = w (sourcePin k) := by
  unfold seed sourcePin
  split_ifs <;> try omega
  · rw [Nat.add_sub_cancel_left]
    exact
      (h 2 k (by change k < 512; omega)).symm
  · have bit := h 2 (256+(k-255)) (by change _ < 512; omega)
    rw [show 1+k-256=k-255 by omega,show 1025+(k-255)=769+(256+(k-255)) by omega]
    exact bit.symm
  · rw [show 1+k-511=k-510 by omega]
    exact (h 6 (k-510) (by change _ < 255; omega)).symm

variable {C : ChipCircuit} (a : Batch C) (g : RootGroups) (ix : PortIndex)

def Batch.checkRecipient := 1275 ≤ 64*a.caller.group.body.usedWords ∧
  ∀ i : Fin 2,
    (∀ k : Fin 765, bound C ix (a.caller.group.pinRef i.val (1+k.val))
      (wire g.input i.val (sourcePin k.val)) = true) ∧
    (∀ k : Fin 510, bound C ix (g.input.pinRef i.val (4928+k.val))
      (wire a.caller.group i.val (766+k.val)) = true)

instance : Decidable (a.checkRecipient g ix) := by unfold Batch.checkRecipient; infer_instance

structure Batch.RecipientCopies (W : Witness C.numWords) : Prop where
  arguments : ∀ (i : Fin 2) (k : Fin 765), Path.ZeroLane W (ix (equation
    (a.caller.group.pinRef i.val (1+k.val)) (wire g.input i.val (sourcePin k.val))))
  returns : ∀ (i : Fin 2) (k : Fin 510), Path.ZeroLane W (ix (equation
    (g.input.pinRef i.val (4928+k.val)) (wire a.caller.group i.val (766+k.val))))

variable {a g ix}
theorem Batch.Placed.recipient {s t W} {valid : transferRules Orchard.parameters s t}
    (placed : a.Placed valid W) (inputs : TransferInputs.Placed g s t W)
    (checked : a.checkRecipient g ix) : a.RecipientCopies g ix W := by
  obtain ⟨raw,ready,read⟩ := placed
  obtain ⟨space,wiring⟩ := checked
  have same (i : Fin 2) (n : Nat) (hn : n < 1276) :
      a.caller.group.pinVal W i.val n = seed t i n :=
    (read (i,.caller) n (by change n ≤ 64*a.caller.group.body.usedWords; omega)).trans
      ((ready i).early n hn).symm
  constructor
  · intro i k
    apply NoteParent.copied ((wiring i).1 k)
    have eq := (same i (1+k.val) (by omega)).trans (seed_input (inputs.inputs i) k.isLt)
    simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using eq
  · intro i k
    apply NoteParent.copied ((wiring i).2 k)
    have bit : g.input.pinVal W i.val (4928+k.val) = inputData t i 7 k.val :=
      inputs.inputs i 7 k.val k.isLt
    have eq := same i (766+k.val) (by omega)
    simp only [seed,ite_eq_right (show ¬766+k.val=0 by omega),ite_eq_right (show ¬766+k.val<256 by omega),
      ite_eq_right (show ¬766+k.val<511 by omega),ite_eq_right (show ¬766+k.val<766 by omega),Nat.add_sub_cancel_left] at eq
    simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using bit.trans eq.symm

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
