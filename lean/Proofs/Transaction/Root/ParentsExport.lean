import Proofs.Transaction.Inputs.ParentWitness
import Proofs.Transaction.Outputs.ParentWitness
import Proofs.Transaction.Root.CopiesExport

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof TransferPrf CompiledWitness PointFrame Reduction

private theorem moveGates {b : ChipBody} {w z} (bounds : b.checkPinBounds) (keep : Same b z w)
    (sat : b.LocalHolds w) : b.LocalHolds z := by
  intro e
  rw [localEq bounds keep .a,localEq bounds keep .b,localEq bounds keep .c]
  exact sat e

private theorem moveWord {b : ChipBody} {w z pin x} (keep : Same b z w) (endPin : pin+255≤64*b.usedWords+1)
    (v : Reads w pin x) : Reads z pin x :=
  (congrArg BitVec.toNat (FieldAdd.read_keep (x:=pin) (width:=255)
    (show Agree (64*b.usedWords+1) z w from fun p hp => keep p (by omega)) endPin)).trans v

private theorem moveProducts {b : ChipBody} {w z} {s : PrivatePoint.Site} {p} (keep : Same b z w)
    (space : s.x+3066≤64*b.usedWords+1) (a : PrivatePoint.Products s p w) : PrivatePoint.Products s p z :=
  ⟨moveWord keep (by dsimp [PrivatePoint.Site.xx];omega) a.xx,moveWord keep (by dsimp [PrivatePoint.Site.cube];omega) a.cube,
   moveWord keep (by dsimp [PrivatePoint.Site.yy];omega) a.yy⟩

structure Parents {C : ChipCircuit} (g : RootGroups) (t : Transfer) (W : Witness C.numWords) : Prop where
  inputs : ∀ j : Fin 2, let w := g.input.pinVal W j.val
    g.input.body.LocalHolds w ∧ InputProducts t j w
  outputs : ∀ j : Fin 2, let w := g.output.pinVal W j.val
    g.output.body.LocalHolds w ∧ PrivatePoint.Products NoteInput.outputGd (t.outputs j).gd w ∧
      PrivatePoint.Products NoteInput.outputPk (t.outputs j).pk w

theorem Parents.transport {C : ChipCircuit} {g : RootGroups} {t : Transfer} {W U : Witness C.numWords}
    (old : Parents g t W) (layout : Layout C g) (ib : g.input.body.checkPinBounds)
    (ob : g.output.body.checkPinBounds) (inputSpace : 7226≤64*g.input.body.usedWords+1)
    (outputSpace : 6395≤64*g.output.body.usedWords+1)
    (inputs : Preserved W U g.input) (outputs : Preserved W U g.output) : Parents g t U := by
  constructor
  · intro j
    have same := inputs j.val (j.isLt.trans_le layout.inputCount)
    obtain ⟨sat,products⟩ := old.inputs j
    refine ⟨moveGates ib same sat,⟨moveProducts same ?_ products.coordinates,
      moveWord same ?_ products.poseidon,moveWord same inputSpace products.scalar⟩⟩
    · change 3835≤64*g.input.body.usedWords+1;omega
    · omega
  · intro j
    have same := outputs j.val (j.isLt.trans_le layout.outputCount)
    obtain ⟨sat,gd,pk⟩ := old.outputs j
    refine ⟨moveGates ob same sat,moveProducts same ?_ gd,moveProducts same outputSpace pk⟩
    change 3323≤64*g.output.body.usedWords+1
    omega

/-- All four note callers join the 103 existing frame invocations. This keeps
the original transaction decoder result and the physical root/PRF copies. -/
def certifyParents {C : ChipCircuit} (m : Members C) {hash ports constants}
    (path : Path.CertifiedPaths C m.groups hash ports constants) (prf : Groups C) (note : GroupMember C)
    (nd kd : ChipDef) (cm : Nat) (l : KeyParent.Layout) (ix : RecoveryBlake2.PortIndex)
    (prior : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
      KeyParent.Combined path prf note.group m.groups.keys nd kd cm l ix s t W)
    (abi : rootABI m.groups kd) (slots : Copies) (flows : verifyRootFlows C slots m.groups) (published : checkPublished C slots m.groups) :
    Option (PLift (∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
      KeyParent.Combined path prf note.group m.groups.keys nd kd cm l ix s t W ∧ Placed m.groups s t W ∧
      Parents m.groups t W ∧ TransferProof.decode m.groups s.encode W=some (s,t) ∧ RootCopies m.groups slots W)) := do
  let g := m.groups
  let ck ← checkedLayout m path prf note
  let motion ← KeyParent.motion? path prf note.group g.keys nd kd cm l ix
  let iw ← inputWriter? g.input.body g.pins
  let ow ← outputWriter? g.output.body g.pins
  if ok : g.input.body.checkPinBounds ∧ g.output.body.checkPinBounds ∧
      7226≤64*g.input.body.usedWords+1 ∧ 6395≤64*g.output.body.usedWords+1 then
    return ⟨by
      obtain ⟨layout,words,others⟩ := ck.down
      intro s t opening
      obtain ⟨old,orig⟩ := prior opening
      let I := fun (j : Fin 2) w => g.input.body.LocalHolds w ∧ InputProducts t j w
      let O := fun (j : Fin 2) w => g.output.body.LocalHolds w ∧ PrivatePoint.Products NoteInput.outputGd (t.outputs j).gd w ∧
        PrivatePoint.Products NoteInput.outputPk (t.outputs j).pk w
      have input (j : Fin 2) : ∃ z : Nat → Bool, z 0=true ∧ ∀ u, Same g.input.body u z → InputValues g.pins t j u ∧ I j u := by
        let w := BusWriter.write (inputRegion g.pins) (inputData t j) (g.input.pinVal old j.val)
        have unit : w 0=true := (BusWriter.unit layout.inputBounds ..).trans orig.rest.publicBytes.2.2.1
        obtain ⟨z,uz,sat,raw,products⟩ := completeInput (g:=g) iw opening w unit (fun i k hk => BusWriter.atBit layout.inputBounds _ _ i k hk)
        refine ⟨z,uz,fun u eqn => ⟨fun i k hk => (eqn _ (BusWriter.address layout.inputBounds i hk)).trans (raw i k hk),
          moveGates ok.1 eqn sat,⟨moveProducts eqn ?_ products.coordinates,moveWord eqn ?_ products.poseidon,moveWord eqn ?_ products.scalar⟩⟩⟩
        all_goals have space := ok.2.2.1; first | exact space | change 3835≤64*g.input.body.usedWords+1;omega | omega
      have output (j : Fin 2) : ∃ z : Nat → Bool, z 0=true ∧ ∀ u, Same g.output.body u z → OutputValues g.pins s t j u ∧ O j u := by
        let w := BusWriter.write (outputRegion g.pins) (outputData s t j) (g.output.pinVal old j.val)
        have unit : w 0=true := (BusWriter.unit layout.outputBounds ..).trans orig.rest.publicBytes.2.2.1
        obtain ⟨z,uz,sat,raw,gd,pk⟩ := completeOutput (g:=g) ow opening w unit (fun i k hk => BusWriter.atBit layout.outputBounds _ _ i k hk)
        refine ⟨z,uz,fun _ eqn => ⟨fun i k hk => (eqn _ (BusWriter.address layout.outputBounds i hk)).trans (raw i k hk),
          moveGates ok.2.1 eqn sat,moveProducts eqn ?_ gd,moveProducts eqn ok.2.2.2 pk⟩⟩
        have space := ok.2.2.2;change 3323≤64*g.output.body.usedWords+1;omega
      obtain ⟨W,prefixOK,placed,i,o,keep⟩ := installWith layout path.size words opening old orig.rest.publicBytes (I:=I) (O:=O) input output
      have now := motion.down orig prefixOK (fun h hm => keep h (others h hm).1 (others h hm).2)
      exact ⟨W,now,placed,⟨i,o⟩,roundtrip now placed opening,rootCopies now placed opening abi slots flows published⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
