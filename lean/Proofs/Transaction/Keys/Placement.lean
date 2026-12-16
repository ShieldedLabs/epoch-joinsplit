import Proofs.Transaction.Keys.PrfCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyParent
open RecoveryJoinSplit HashBased TransferPrf PoseidonProof CompiledWitness

structure Placed {C : ChipCircuit} (key : ChipGroup) (l : Layout) (d : ChipDef)
    (s : Statement) (t : Transfer) (W : Witness C.numWords) : Prop where
  holds : key.body.LocalHolds (key.pinVal W 0)
  fields : Values l s t (key.pinVal W 0)
  result : ∀ (i : Fin 4) (k : Fin 255), PackedAdder.parity (key.pinVal W 0) (d.output[255*i.val+k.val]?.getD #[]).toList =
    (keyWord (keys Orchard.parameters t.spendingKey) i).val.testBit k.val

theorem install {C : ChipCircuit} (g : GroupMember C) (l : Layout) (d : ChipDef)
    (ck : Checked {d with body:=g.group.body} l) (active : 0<g.group.invocations) (bounded : g.group.body.checkPinBounds)
    (size : C.publicWords=26) (words : checkWords C.numWords C.publicWords C.groups.toList)
    {s : Statement} {t : Transfer} (opening : transferRules Orchard.parameters s t)
    (old : Witness C.numWords) (original : C.toInstance.PublicHolds (Public.packFor size s.encode) old) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧
      Placed g.group l d s t W ∧ ∀ h∈C.groups.toList, h.wordBase≠g.group.wordBase → Preserved old W h := by
  obtain ⟨z,unitZ,good,fields⟩ := complete ck opening (g.group.pinVal old 0) original.2.2.1
  let v : CompiledWitness.Values := fun h i => if h.wordBase=g.group.wordBase ∧ i=0 then z else h.pinVal old i
  let W := assemble C (Public.packFor size s.encode) v
  have pos : 0<C.publicWords := by omega
  have unit := TransferProof.statementUnit size s
  have here : v g.group 0=z := by simp [v]
  have atPin : Same g.group.body (g.group.pinVal W 0) z := fun p hp =>
    (pin (v:=v) words unit pos g.member active hp (here ▸ unitZ)).trans (congrFun here _)
  have args : Values l s t (g.group.pinVal W 0) := fun i k hk =>
    (atPin _ (BusWriter.address ck.dataBounds i hk)).trans (fields i k hk)
  refine ⟨W,publicHolds _ _ pos (cursorBound words) unit,⟨?_,args,fun i k => args.returned ck i k⟩,?_⟩
  · intro e
    rw [localEq bounded atPin .a,localEq bounded atPin .b,localEq bounded atPin .c]
    exact good e
  · intro h hm different i hi p hp
    have keep : v h i=h.pinVal old i := by simp [v,different]
    exact (pin (v:=v) words unit pos hm hi hp (keep ▸ original.2.2.1)).trans (congrFun keep _)

end Ironwood.R1CS.Circuit.JoinSplit.KeyParent
