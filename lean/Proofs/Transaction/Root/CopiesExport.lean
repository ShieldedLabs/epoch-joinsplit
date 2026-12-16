import Proofs.Transaction.Root.FlowCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof

/-- Each bit of a root flow has two physical copy equations. The published
coordinates add the public input copies and all 255-bit child returns. -/
structure RootCopies {C : ChipCircuit} (g : RootGroups) (ix : Copies) (W : Witness C.numWords) : Prop where
  flows : ∀ (c : Connection) (k : Fin (c.flow g).width),
    let f := c.flow g
    Path.ZeroLane W (ix (f.source k.val) (f.relay k.val)) ∧
    Path.ZeroLane W (ix (f.relay k.val) (f.target k.val))
  publicBits : ∀ (f : Published) (j : Fin 2) (k : Fin 256),
    Path.ZeroLane W (ix (publicBus (f.start j) k.val) (groupBus g.root 0 (1+f.start j) k.val))
  producerBits : ∀ (f : Published) (j : Fin 2) (k : Fin 255),
    Path.ZeroLane W (ix (f.producer g j k.val) (groupBus g.root 0 (f.resultPin j) k.val))

theorem rootCopies {C : ChipCircuit} {g : RootGroups} {hash ports constants} {path : Path.CertifiedPaths C g hash ports constants}
    {prf note nd kd cm l ix s t W} (frames : KeyParent.Combined path prf note g.keys nd kd cm l ix s t W)
    (placed : Placed g s t W) (opening : transferRules Orchard.parameters s t) (abi : rootABI g kd)
    (slots : Copies) (flows : verifyRootFlows C slots g) (published : checkPublished C slots g) : RootCopies g slots W := by
  have both (f : Published) (j : Fin 2) (k : Fin 256) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp published f (by cases f <;> simp)) j (List.mem_finRange j))
      k.val (List.mem_range.mpr k.isLt))
  constructor
  · intro c k
    have mem : c∈Connection.all := by cases c <;> simp [Connection.all]
    have atBit := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp flows c mem) k.val (List.mem_range.mpr k.isLt))
    have agree := valueAgreement frames placed opening abi c k.val k.isLt
    exact ⟨zeroPair W atBit.1 agree.1,zeroPair W atBit.2 agree.2⟩
  · intro f j k
    have pos : f.start j+k.val<1600 := by cases f <;> simp [Published.start] <;> omega
    apply zeroPair W (Bool.and_eq_true_iff.mp (both f j k).1).1
    change BitRefValue W (publicBus (f.start j) k.val)=g.root.pinVal W 0 (1+f.start j+k.val)
    rw [Nat.add_assoc,placed.rootFields.publicBit _ pos]
    exact prefixValue frames.rest.publicBytes _ _ pos
  · intro f j k
    let bit : Fin 256 := ⟨k.val,by omega⟩
    have ck := (both f j bit).2
    simp only [show bit.val<255 from k.isLt,ite_true] at ck
    apply zeroPair W ck
    cases f with
    | nullifier =>
      have read := placed.rootFields.input j (574+k.val) (by omega)
      simp only [RootWitness.inputBits,ite_eq_right (by omega : ¬574+k.val<255),ite_eq_right (by omega : ¬574+k.val<510),
        ite_eq_right (by omega : ¬574+k.val<574),Nat.add_sub_cancel_left,←Nat.add_assoc] at read
      exact (placed.inputs j 9 k.val k.isLt).trans read.symm
    | commitment =>
      have read := placed.rootFields.output j k.val (by omega)
      rw [RootWitness.outputBits,ite_eq_left k.isLt] at read
      exact (outputCommitmentBit (g:=g) (placed.outputs j) opening k).trans read.symm

/-- All 10,084 named root copy checks for the deployed ABI hold on the same
assignment that the production transfer decoder round-trips. -/
theorem withRootCopies {C : ChipCircuit} {g : RootGroups} {hash ports constants} {path : Path.CertifiedPaths C g hash ports constants}
    {prf note nd kd cm l ix} (prior : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
      KeyParent.Combined path prf note g.keys nd kd cm l ix s t W ∧ Placed g s t W ∧ TransferProof.decode g s.encode W=some (s,t))
    (abi : rootABI g kd) (slots : Copies) (flows : verifyRootFlows C slots g) (published : checkPublished C slots g)
    {s t} (opening : transferRules Orchard.parameters s t) :
    ∃ W : Witness C.numWords, KeyParent.Combined path prf note g.keys nd kd cm l ix s t W ∧ Placed g s t W ∧
      TransferProof.decode g s.encode W=some (s,t) ∧ RootCopies g slots W := by
  obtain ⟨W,frames,raw,decoded⟩ := prior opening
  exact ⟨W,frames,raw,decoded,rootCopies frames raw opening abi slots flows published⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
