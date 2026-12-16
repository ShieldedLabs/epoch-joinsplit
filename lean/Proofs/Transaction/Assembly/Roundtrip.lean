import Proofs.Transaction.Assembly.Raw

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof TransferPrf

private theorem pathPosition {w cmx i a} (v : Path.PathValues w cmx i a) : Path.position w=i.position := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simpa only [Path.position,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left hk,Option.getD_some] using v.dir ⟨k,hk⟩

private theorem pathSiblings {w cmx i a} (v : Path.PathValues w cmx i a) : Path.neighbor w=i.siblings := by
  funext j
  apply Path.bytesEq
  intro k hk
  rw [Path.neighbor,Path.readBit _ _ _ _ hk]
  exact v.adjacent j ⟨k,hk⟩

attribute [local irreducible] keys openInput Orchard.parameters Statement.encode

/-- Decoding the very same packed assignment recovers every field of the
original transfer, including both private spending paths. -/
theorem roundtrip {C : ChipCircuit} {g : RootGroups} {hash ports constants} {path : Path.CertifiedPaths C g hash ports constants}
    {prf note nd kd cm l ix s t W} (frames : KeyParent.Combined path prf note g.keys nd kd cm l ix s t W)
    (placed : Placed g s t W) (opening : transferRules Orchard.parameters s t) : TransferProof.decode g s.encode W=some (s,t) := by
  have sk : KeyDerivation.spendingKey (g.keys.pinVal W 0)=t.spendingKey := by
    apply Path.bytesEq
    intro k hk
    rw [KeyDerivation.spendingKey,Path.readBit _ _ _ _ hk]
    exact frames.keyFrame.fields 0 k hk
  have inp (j : Fin 2) : (⟨NoteInput.inputNote (g.input.pinVal W j.val),
      Path.position (g.path.pinVal W j.val),Path.neighbor (g.path.pinVal W j.val)⟩ : Input)=t.inputs j := by
    have h := frames.rest.membership.data j
    rw [path.pathGroup] at h
    rw [(placed.inputs j).decode (opening.2.2 j).1.1,pathPosition h,pathSiblings h]
  have out (j : Fin 2) := (placed.outputs j).decode (opening.2.2 j).2.1.1 (opening.2.2 j).2.2.1
  have x : TransferProof.transfer g W=t := by
    unfold TransferProof.transfer
    rw [sk,funext inp,funext out]
  simp [TransferProof.decode,Statement.decode_encode,x]

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
