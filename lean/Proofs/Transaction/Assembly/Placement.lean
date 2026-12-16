import Spec.Recovery.Orchard
import Proofs.Compiler.Witness.Assembly
import Proofs.Transaction.Balance.Witness
import Proofs.Transaction.Public.Packing

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferProof
open CompiledWitness RecoveryJoinSplit PackedAdder

/-- Public values are constructed directly from the independent statement's
200 bytes. The first word supplies the affine unit. -/
theorem statementUnit {C : ChipCircuit} (size : C.publicWords=26) (s : Statement) :
    (Public.packFor size s.encode).bit 0 0=true := by
  have pos : 0<C.publicWords := size ▸ (by decide : 0<26)
  simp [Public.packFor,Public.pack,Witness.bit,pos]

theorem assembleStatement {C : ChipCircuit} (size : C.publicWords=26) (s : Statement) (v : Values)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (packets : checkFramePlacement C.numPackets 0 C.groups.toList)
    (bounds : ∀ g∈C.groups.toList, g.body.checkPinBounds=true)
    (frames : ∀ g∈C.groups.toList, ∀ i<g.invocations, v g i 0=true ∧ g.body.LocalHolds (v g i))
    (copies : Compatible C (Public.packFor size s.encode) v) :
    C.Satisfies (Public.packFor size s.encode) (assemble C (Public.packFor size s.encode) v) :=
  satisfies C _ v words packets bounds (by omega) (statementUnit size s) frames copies

private def blockBase (g : ChipGroup) (i : Nat) := g.wordBase+i*g.body.wordStride

private theorem distinctBlocks {C : ChipCircuit} (words : checkWords C.numWords C.publicWords C.groups.toList)
    {g h : ChipGroup} (gm : g∈C.groups.toList) (hm : h∈C.groups.toList) {i j : Nat}
    (gi : i<g.invocations) (hj : j<h.invocations) (eqn : blockBase g i=blockBase h j) : g=h ∧ i=j := by
  have x := locateWord words gm gi (off:=0) (Nat.two_pow_pos _)
  have y := locateWord words hm hj (off:=0) (Nat.two_pow_pos _)
  change locate (blockBase g i+0) C.groups.toList=_ at x
  change locate (blockBase h j+0) C.groups.toList=_ at y
  rw [eqn] at x
  have pair := Option.some.inj (x.symm.trans y)
  exact ⟨congrArg Prod.fst pair,congrArg (fun t => t.2.1) pair⟩

/-- Install the balance invocation for this particular transfer in the actual
compiled witness. Every active pin of every other supplied frame keeps its
original value. No implementation of the remaining frames is required here. -/
theorem installTransferBalance {C : ChipCircuit} (size : C.publicWords=26)
    (layout : checkWords C.numWords C.publicWords C.groups.toList) {g : ChipGroup}
    (placed : g∈C.groups.toList) (active : 0<g.invocations) (space : 320≤64*g.body.usedWords)
    (bounds : g.body.checkPinBounds) (check : checkBalanceBody g.body) (pad : checkBalancePadding g.body)
    {s : Statement} {t : Transfer} (opening : transferRules Orchard.parameters s t)
    (others : Values) (units : ∀ h∈C.groups.toList, ∀ i<h.invocations, others h i 0=true) :
    ∃ W : Witness C.numWords,
      C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧
      g.body.LocalHolds (g.pinVal W 0) ∧
      (∀ j : Fin 2, balanceInput (g.pinVal W 0) (1+64*j.val)=(t.inputs j).value ∧
        balanceInput (g.pinVal W 0) (129+64*j.val)=(t.outputs j).value) ∧
      balanceInput (g.pinVal W 0) 257=s.net ∧
      ∀ h∈C.groups.toList, ∀ i<h.invocations, h≠g ∨ i≠0 → ∀ p≤64*h.body.usedWords, h.pinVal W i p=others h i p := by
  obtain ⟨z,sat,one,amounts,net⟩ := transferBalance_complete check pad opening
  let v : Values := fun h i => if blockBase h i=blockBase g 0 then z else others h i
  let pub := Public.packFor size s.encode
  let W := assemble C pub v
  have pos : 0<C.publicWords := by omega
  have unit : pub.bit 0 0=true := statementUnit size s
  have here : v g 0=z := by simp [v]
  have ext (p : Nat) (small : p≤64*g.body.usedWords) : g.pinVal W 0 p=z p := by
    have value := pin (v:=v) layout unit pos placed active small (here ▸ one)
    rwa [here] at value
  have word (p : Nat) (small : p+63≤320) : balanceInput (g.pinVal W 0) p=balanceInput z p := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [balanceInput_bit _ _ _ hj,balanceInput_bit _ _ _ hj]
    exact ext _ (by omega)
  refine ⟨W,publicHolds _ _ pos (cursorBound layout) unit,?_,?_,(word _ (by decide)).trans net,?_⟩
  · intro e
    rw [localEq bounds ext .a, localEq bounds ext .b, localEq bounds ext .c]
    exact sat e
  · intro j
    exact ⟨(word _ (by omega)).trans (amounts j).1,(word _ (by omega)).trans (amounts j).2⟩
  · intro h hm i hi other p small
    have diff : blockBase h i≠blockBase g 0 := by
      intro same
      have ⟨a,b⟩ := distinctBlocks layout hm placed hi active same
      exact other.elim (· a) (· b)
    have val : v h i=others h i := by simp [v,diff]
    exact (pin layout unit pos hm hi small (val ▸ units _ hm _ hi)).trans (congrFun val _)

end Ironwood.R1CS.Circuit.JoinSplit.TransferProof
