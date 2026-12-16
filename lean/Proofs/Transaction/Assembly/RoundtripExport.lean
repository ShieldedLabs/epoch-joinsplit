import Proofs.Transaction.Assembly.Roundtrip

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof TransferPrf CompiledWitness

structure Members (C : ChipCircuit) extends TransferProof.Members C where
  keyMember : groups.keys∈C.groups.toList
  inputMember : groups.input∈C.groups.toList
  outputMember : groups.output∈C.groups.toList

def checkedLayout {C : ChipCircuit} (m : Members C) {hash ports constants}
    (path : Path.CertifiedPaths C m.groups hash ports constants) (prf : Groups C) (note : GroupMember C)
    : Option (PLift (Layout C m.groups ∧ checkWords C.numWords C.publicWords C.groups.toList=true ∧
      ∀ h∈KeyParent.carriers path prf note.group m.groups.keys, h∈C.groups.toList ∧ apart m.groups h)) := do
  let g := m.groups
  if ok : g.input.wordBase≠g.root.wordBase ∧ g.output.wordBase≠g.root.wordBase ∧ g.output.wordBase≠g.input.wordBase ∧
      0<g.root.invocations ∧ 2≤g.input.invocations ∧ 2≤g.output.invocations ∧
      BusWriter.valid RootWitness.region (64*g.root.body.usedWords)=true ∧
      BusWriter.valid (inputRegion g.pins) (64*g.input.body.usedWords)=true ∧
      BusWriter.valid (outputRegion g.pins) (64*g.output.body.usedWords)=true ∧
      RootWitness.check g.root=true ∧ g.root.body.checkPinBounds=true ∧
      checkWords C.numWords C.publicWords C.groups.toList=true ∧
      (KeyParent.carriers path prf note.group g.keys).all (fun h => decide (apart g h))=true then
    return ⟨by
      obtain ⟨ri,ro,io,r,i,o,rb,ib,ob,rg,rp,words,separate⟩ := ok
      have layout : Layout C g := ⟨m.root,m.inputMember,m.outputMember,ri,ro,io,r,i,o,rb,ib,ob,rg,rp⟩
      refine ⟨layout,words,fun h hm => ⟨?_,of_decide_eq_true (List.all_eq_true.mp separate h hm)⟩⟩
      simp only [KeyParent.carriers,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with h|h|h|h|h|h|h|h <;> subst_vars
      exacts [path.placement.pathMember,path.placement.hashMember,m.balance,prf.hash.member,
        prf.base.member,prf.scalar.member,note.member,m.keyMember]⟩
  else none

def certify {C : ChipCircuit} (m : Members C) {hash ports constants}
    (path : Path.CertifiedPaths C m.groups hash ports constants) (prf : Groups C) (note : GroupMember C)
    (nd kd : ChipDef) (cm : Nat) (l : KeyParent.Layout) (ix : RecoveryBlake2.PortIndex)
    (prior : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
      KeyParent.Combined path prf note.group m.groups.keys nd kd cm l ix s t W) :
    Option (PLift (∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
      KeyParent.Combined path prf note.group m.groups.keys nd kd cm l ix s t W ∧
      Placed m.groups s t W ∧ TransferProof.decode m.groups s.encode W=some (s,t))) := do
  let ck ← checkedLayout m path prf note
  let motion ← KeyParent.motion? path prf note.group m.groups.keys nd kd cm l ix
  return ⟨by
    obtain ⟨layout,words,others⟩ := ck.down
    intro s t opening
    obtain ⟨old,orig⟩ := prior opening
    obtain ⟨W,prefixOK,placed,keep⟩ := install layout path.size words opening old orig.rest.publicBytes
    have now := motion.down orig prefixOK (fun h hm => keep h (others h hm).1 (others h hm).2)
    exact ⟨W,now,placed,roundtrip now placed opening⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
