import Proofs.Transaction.Inputs.Commitment

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open ParameterCheck RecoveryJoinSplit
open HashBased (le)
open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩

private def firstPin : Message → Nat
  | .keys ak _ => ak
  | .note _ => 1

private def secondPin : Message → Nat
  | .keys _ nk => nk
  | .note psi => psi

private def firstWidth : Message → Nat
  | .keys .. => 255
  | .note _ => 831

def Message.ordered (m : Message) := 0<firstPin m ∧ firstPin m+firstWidth m≤secondPin m

instance (m : Message) : Decidable m.ordered := by unfold Message.ordered;infer_instance

/-- Write the independent hash message to the two actual operand spans of
the caller. Other pins can still carry values for unrelated operations. -/
def Message.install (m : Message) (msg : List Bool) (old : Nat → Bool) (p : Nat) : Bool :=
  if firstPin m≤p ∧ p<firstPin m+firstWidth m then msg[p-firstPin m]?.getD false
  else if secondPin m≤p ∧ p<secondPin m+(m.width-firstWidth m) then
    msg[firstWidth m+(p-secondPin m)]?.getD false else old p

theorem Message.installedBits {m : Message} (layout : m.ordered) {msg : List Bool}
    (size : msg.length=m.width) (old : Nat → Bool) : m.bits (m.install msg old)=msg := by
  apply List.ext_getElem?
  intro i
  simp only [Message.bits,List.getElem?_map]
  by_cases inside : i<m.width
  · have back : msg[i]?=some (msg[i]?.getD false) := by
      rw [List.getElem?_eq_getElem (size ▸ inside)]
      rfl
    rw [List.getElem?_range inside,Option.map_some,Message.bit,ite_eq_left inside,back]
    congr 1
    have address (a b n width : Nat) (ord : a+n≤b) (valid : i<width) :
        let p := if i<n then a+i else b+(i-n)
        (if a≤p ∧ p<a+n then msg[p-a]?.getD false else
          if b≤p ∧ p<b+(width-n) then msg[n+(p-b)]?.getD false else old p)=msg[i]?.getD false := by
      by_cases hi : i<n
      · simp only [ite_eq_left hi,ite_eq_left (show a≤a+i ∧ a+i<a+n by omega),Nat.add_sub_cancel_left]
      · simp only [ite_eq_right hi,ite_eq_right (show ¬(a≤b+(i-n) ∧ b+(i-n)<a+n) by omega),
          ite_eq_left (show b≤b+(i-n) ∧ b+(i-n)<b+(width-n) by omega),Nat.add_sub_cancel_left,
          show n+(i-n)=i by omega]
    cases m <;> exact address _ _ _ _ layout.2 inside
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside),Option.map_none,
      List.getElem?_eq_none (by omega)]

namespace TransferHash

def preimage (s : Statement) (t : Transfer) : TransferHash → List Bool
  | .key => keyMessage (keys Orchard.parameters t.spendingKey)
  | .input j =>
    let i := t.inputs j
    noteMessage i.toOpening (NoteInput.recipient (keys Orchard.parameters t.spendingKey) i.toInputNote) i.rho
  | .output j => noteMessage (t.outputs j).toOpening (t.outputs j).pk (s.nullifier j)

attribute [local irreducible] Orchard.parameters keys expandSeed openInput

theorem size (s : Statement) (t : Transfer) (q : TransferHash) (ak nk psi) :
    (preimage s t q).length=(site ak nk psi q).width := by
  cases q <;> simp [preimage,keyMessage,noteMessage,bits,site,Message.width]

/-- Under an opening, each output note includes the nullifier computed from
its corresponding input. This is the rho used by the independent relation. -/
theorem outputPreimage {s : Statement} {t : Transfer} (h : transferRules Orchard.parameters s t) (j : Fin 2) :
    preimage s t (.output j)=noteMessage (t.outputs j).toOpening (t.outputs j).pk
      (openInput Orchard.parameters (keys Orchard.parameters t.spendingKey) (t.inputs j).toInputNote).nf := by
  change noteMessage _ _ (s.nullifier j)=_
  rw [(h.2.2 j).2.2.2.1]

end TransferHash
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
