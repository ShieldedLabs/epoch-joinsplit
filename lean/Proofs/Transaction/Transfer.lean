import Proofs.Transaction.Inputs.Result

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferProof
open HashBased RecoveryJoinSplit NoteInput KeyDerivation PoseidonProof PositionalPorts

/-- Recover both branches and both private authentication paths from the
same assignment addressed by the verifier's compiled layout. -/
def transfer {n : Nat} (g : RootGroups) (W : Witness n) : Transfer :=
  ⟨spendingKey (g.keys.pinVal W 0),fun j =>
    ⟨inputNote (g.input.pinVal W j.val),Path.position (g.path.pinVal W j.val),Path.neighbor (g.path.pinVal W j.val)⟩,
   fun j => outputNote (g.output.pinVal W j.val)⟩

def decode {n : Nat} (g : RootGroups) (bytes : Bytes 200) (W : Witness n) : Option (Statement × Transfer) :=
  (Statement.decode bytes).map (fun s => (s,transfer g W))

def Paths (C : ChipCircuit) (g : RootGroups) := ∀ {pub W}, C.Satisfies pub W →
  checkFramePlacement C.numPackets 0 C.groups.toList → ∀ j : Fin 2,
    let w := g.input.pinVal W j.val
    let p := g.path.pinVal W j.val
    balanceInput w g.pins.inputAmount = 0 ∨ Path.climb p (deriveKey (treeContext 0)
      (Path.coordinate w g.pins.inputCmx ++ Path.coordinate w g.pins.rho).toArray) = Path.publicAnchor pub

structure RootFacts (C : ChipCircuit) (g : RootGroups) where
  size : C.publicWords = 26
  placed : checkFramePlacement C.numPackets 0 C.groups.toList
  copies : Copies
  flows : verifyRootFlows C copies g
  published : checkPublished C copies g
  root : g.root ∈ C.groups.toList
  rootActive : 0 < g.root.invocations
  balance : checkBalanceBody g.balance.body
  balanceMember : g.balance ∈ C.groups.toList
  balanceActive : 0 < g.balance.invocations
  paths : Paths C g

private theorem producer {n} (W : Witness n) (g : RootGroups) (f : Published) (j : Fin 2) :
    (Public.producerValue W g f j).toNat = match f with
      | .nullifier => natAt (g.input.pinVal W j.val) g.pins.nf
      | .commitment => natAt (g.output.pinVal W j.val) g.pins.outputCmx := by
  cases f <;> apply congrArg BitVec.toNat <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [Public.producerValue,Canonical.value,PackedAdder.decode_bit _ _ hi,PackedAdder.consecutive,
      PackedAdder.parity,Bool.xor_false,Nat.zero_add] <;> rfl

attribute [local irreducible] Orchard.parameters openInput outputCommitment keys membershipRoot Statement.encode

/-- Every satisfying packed witness deterministically opens the submitted
bytes once both input and output frame certificates have been discharged. -/
theorem correct {C : ChipCircuit} {g : RootGroups} (root : RootFacts C g)
    (key : KeyDerivation.Result C g) (inputs : ∀ j, RootInputResult C g j)
    (outputs : ∀ j : Fin 2, OutputResult C g.output j.val g.pins.outputCmx g.pins.outputAmount)
    (bytes : Bytes 200) (W : Witness C.numWords) (sat : C.Satisfies (Public.packFor root.size bytes) W) :
    ∃ s t, decode g bytes W = some (s,t) ∧ s.encode = bytes ∧ transferRules Orchard.parameters s t := by
  let t := transfer g W
  let k := fromWitness g W
  let opened (j : Fin 2) := openInput Orchard.parameters k (t.inputs j).toInputNote
  have old (j : Fin 2) := inputs j sat root.placed
  have fresh (j : Fin 2) := outputs j sat root.placed
  have outputRho (j : Fin 2) : natAt (g.output.pinVal W j.val) output.rho = (opened j).nf.val := by
    apply readsOfBits
    intro i hi
    have link := verifiedFlow_sound root.flows sat (.outputRho j) (k := i) hi
    exact link.symm.trans (PointFrame.readBit (a := (opened j).nf) (old j).nf hi)
  have cm (j : Fin 2) := ((fresh j).2.2.2 (opened j).nf (outputRho j)).1
  have ranges (f : Published) (j : Fin 2) : (Public.producerValue W g f j).toNat < baseModulus := by
    rw [producer]
    cases f with
    | nullifier => rw [(old j).nf]; exact Fin.isLt _
    | commitment => rw [cm]; exact Fin.isLt _
  obtain ⟨s,ds,same,nfs,cms⟩ := Public.decodedFromProducers root.size bytes sat root.placed
    root.published root.root root.rootActive ranges
  refine ⟨s,t,by simp [decode,ds,t],same,?_⟩
  have typed : C.Satisfies (Public.packFor root.size s.encode) W := same ▸ sat
  have nk := key sat root.placed
  refine ⟨nk.valid,?_,?_⟩
  · have eqn := recoveryValues_balance root.placed root.flows root.balance root.balanceMember root.balanceActive
      (by rw [root.size]; decide) typed
    have a (j : Fin 2) : balanceInput (g.input.pinVal W j.val) g.pins.inputAmount = (t.inputs j).value :=
      (old j).amountWord
    have b (j : Fin 2) : balanceInput (g.output.pinVal W j.val) g.pins.outputAmount = (t.outputs j).value :=
      (fresh j).2.2.1
    unfold Transfer.balanced
    rw [← a 0,← a 1,← b 0,← b 1,← Public.netWord s root.size]
    exact eqn
  intro j
  have nf : s.nullifier j = (opened j).nf :=
    Fin.ext ((nfs j).trans ((producer W g .nullifier j).trans (old j).nf))
  have cx : s.commitmentX j = outputCommitment Orchard.parameters (t.outputs j) (opened j).nf :=
    Fin.ext ((cms j).trans ((producer W g .commitment j).trans (cm j)))
  refine ⟨(old j).valid,(fresh j).1,(fresh j).2.1,nf,?_,cx⟩
  have path := root.paths typed root.placed j
  rcases path with zero | member
  · left
    exact (old j).amountWord.symm.trans zero
  · right
    let w := g.input.pinVal W j.val
    have x : Path.coordinate w g.pins.inputCmx = le 32 (opened j).cmx.val :=
      (Path.coordinateLE w _).trans (congrArg (le 32) (old j).cmx)
    have r : Path.coordinate w g.pins.rho = le 32 (t.inputs j).rho.val :=
      (Path.coordinateLE w _).trans (congrArg (le 32) (old j).rho)
    rw [x,r,leaf_domain,Public.anchor] at member
    change membershipRoot (opened j).cmx (t.inputs j).rho (Path.position (g.path.pinVal W j.val))
      (Path.neighbor (g.path.pinVal W j.val)) = s.anchor
    simpa only [membershipRoot,Path.climb] using member

end Ironwood.R1CS.Circuit.JoinSplit.TransferProof
