import Proofs.Transaction.Assembly.CombinedTransport
import Proofs.Transaction.Assembly.PrivateValues

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit CompiledWitness PoseidonProof TransferPrf

/-- The three top-level physical groups written here have distinct word ranges.
The input and output frames have their data buses populated at both invocations. -/
structure Layout (C : ChipCircuit) (g : RootGroups) : Prop where
  rootMember : g.root∈C.groups.toList
  inputMember : g.input∈C.groups.toList
  outputMember : g.output∈C.groups.toList
  rootInput : g.input.wordBase≠g.root.wordBase
  rootOutput : g.output.wordBase≠g.root.wordBase
  inputOutput : g.output.wordBase≠g.input.wordBase
  rootCount : 0<g.root.invocations
  inputCount : 2≤g.input.invocations
  outputCount : 2≤g.output.invocations
  rootBounds : BusWriter.valid RootWitness.region (64*g.root.body.usedWords)
  inputBounds : BusWriter.valid (inputRegion g.pins) (64*g.input.body.usedWords)
  outputBounds : BusWriter.valid (outputRegion g.pins) (64*g.output.body.usedWords)
  rootGate : RootWitness.check g.root
  rootPins : g.root.body.checkPinBounds

structure Placed {C : ChipCircuit} (g : RootGroups) (s : Statement) (t : Transfer) (W : Witness C.numWords) : Prop where
  rootHolds : g.root.body.LocalHolds (g.root.pinVal W 0)
  rootFields : RootWitness.Values s t (g.root.pinVal W 0)
  inputs : ∀ j : Fin 2, InputValues g.pins t j (g.input.pinVal W j.val)
  outputs : ∀ j : Fin 2, OutputValues g.pins s t j (g.output.pinVal W j.val)

def apart (g : RootGroups) (h : ChipGroup) := h.wordBase≠g.root.wordBase ∧ h.wordBase≠g.input.wordBase ∧ h.wordBase≠g.output.wordBase
instance (g : RootGroups) (h : ChipGroup) : Decidable (apart g h) := by unfold apart;infer_instance

theorem installWith {C : ChipCircuit} {g} (layout : Layout C g) (size : C.publicWords=26)
    (words : checkWords C.numWords C.publicWords C.groups.toList) {s t} (opening : transferRules Orchard.parameters s t)
    (old : Witness C.numWords) (prefixOK : C.toInstance.PublicHolds (Public.packFor size s.encode) old)
    {I O : Fin 2 → (Nat → Bool) → Prop}
    (prepareI : ∀ j : Fin 2, ∃ z : Nat → Bool, z 0=true ∧ ∀ u, Same g.input.body u z → InputValues g.pins t j u ∧ I j u)
    (prepareO : ∀ j : Fin 2, ∃ z : Nat → Bool, z 0=true ∧ ∀ u, Same g.output.body u z → OutputValues g.pins s t j u ∧ O j u) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧ Placed g s t W ∧
      (∀ j : Fin 2, I j (g.input.pinVal W j.val)) ∧ (∀ j : Fin 2, O j (g.output.pinVal W j.val)) ∧
      ∀ h∈C.groups.toList, apart g h → Preserved old W h := by
  obtain ⟨root,unitR,good,rf⟩ := RootWitness.complete layout.rootGate layout.rootBounds opening (g.root.pinVal old 0) prefixOK.2.2.1
  let input (j : Fin 2) := (prepareI j).choose
  let output (j : Fin 2) := (prepareO j).choose
  let v : CompiledWitness.Values := fun h i =>
    if h.wordBase=g.root.wordBase ∧ i=0 then root
    else if h.wordBase=g.input.wordBase ∧ i<2 then input (Fin.ofNat 2 i)
    else if h.wordBase=g.output.wordBase ∧ i<2 then output (Fin.ofNat 2 i)
    else h.pinVal old i
  let W := assemble C (Public.packFor size s.encode) v
  have unit := TransferProof.statementUnit size s
  have pos : 0<C.publicWords := by omega
  have read {h : ChipGroup} {i : Nat} {z : Nat → Bool} (m : h∈C.groups.toList) (active : i<h.invocations)
      (eqn : v h i=z) (u : z 0=true) : Same h.body (h.pinVal W i) z := fun p hp =>
    (pin (v:=v) words unit pos m active hp (eqn ▸ u)).trans (congrFun eqn _)
  have rootRead := read layout.rootMember layout.rootCount (z:=root) (by simp [v]) unitR
  have inputRead (j : Fin 2) := read layout.inputMember (j.isLt.trans_le layout.inputCount) (z:=input j)
    (by simp only [v,layout.rootInput,false_and,ite_false,true_and,ite_eq_left j.isLt,Fin.ofNat_val_eq_self,eq_self]) (prepareI j).choose_spec.1
  have outputRead (j : Fin 2) := read layout.outputMember (j.isLt.trans_le layout.outputCount) (z:=output j)
    (by simp only [v,layout.rootOutput,layout.inputOutput,false_and,ite_false,true_and,ite_eq_left j.isLt,Fin.ofNat_val_eq_self,eq_self]) (prepareO j).choose_spec.1
  have inputs (j : Fin 2) := (prepareI j).choose_spec.2 _ (inputRead j)
  have outputs (j : Fin 2) := (prepareO j).choose_spec.2 _ (outputRead j)
  refine ⟨W,publicHolds _ _ pos (cursorBound words) unit,⟨?_,?_,fun j => (inputs j).1,fun j => (outputs j).1⟩,
    fun j => (inputs j).2,fun j => (outputs j).2,?_⟩
  · intro e
    rw [localEq layout.rootPins rootRead .a,localEq layout.rootPins rootRead .b,localEq layout.rootPins rootRead .c]
    exact good e
  · intro i k hk
    exact (rootRead _ (BusWriter.address layout.rootBounds i hk)).trans (rf i k hk)
  · intro h hm sep i hi
    exact read hm hi (by simp [v,sep.1,sep.2.1,sep.2.2]) prefixOK.2.2.1

theorem install {C : ChipCircuit} {g} (layout : Layout C g) (size : C.publicWords=26)
    (words : checkWords C.numWords C.publicWords C.groups.toList) {s t} (opening : transferRules Orchard.parameters s t)
    (old : Witness C.numWords) (prefixOK : C.toInstance.PublicHolds (Public.packFor size s.encode) old) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧ Placed g s t W ∧
      ∀ h∈C.groups.toList, apart g h → Preserved old W h := by
  let input (j : Fin 2) := BusWriter.write (inputRegion g.pins) (inputData t j) (g.input.pinVal old j.val)
  let output (j : Fin 2) := BusWriter.write (outputRegion g.pins) (outputData s t j) (g.output.pinVal old j.val)
  have fromI (j : Fin 2) : ∃ z : Nat → Bool, z 0=true ∧ ∀ u, Same g.input.body u z → InputValues g.pins t j u ∧ True :=
    ⟨input j,(BusWriter.unit layout.inputBounds ..).trans prefixOK.2.2.1,fun _ same => ⟨fun i k hk =>
      (same _ (BusWriter.address layout.inputBounds i hk)).trans (BusWriter.atBit layout.inputBounds _ _ i k hk),trivial⟩⟩
  have fromO (j : Fin 2) : ∃ z : Nat → Bool, z 0=true ∧ ∀ u, Same g.output.body u z → OutputValues g.pins s t j u ∧ True :=
    ⟨output j,(BusWriter.unit layout.outputBounds ..).trans prefixOK.2.2.1,fun _ same => ⟨fun i k hk =>
      (same _ (BusWriter.address layout.outputBounds i hk)).trans (BusWriter.atBit layout.outputBounds _ _ i k hk),trivial⟩⟩
  obtain ⟨W,pub,placed,_,_,keep⟩ := installWith layout size words opening old prefixOK (I:=fun _ _ => True) (O:=fun _ _ => True) fromI fromO
  exact ⟨W,pub,placed,keep⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
