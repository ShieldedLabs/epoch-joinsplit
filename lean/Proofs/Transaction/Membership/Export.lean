import Proofs.Transaction.Membership.PlacedPorts
import Proofs.Transaction.TransferExport

namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open RecoveryJoinSplit PoseidonProof CompiledWitness

def ZeroLane {C : ChipCircuit} (W : Witness C.numWords) (lane : CopyLane) : Prop :=
  lane.port<C.numPorts ∧ evalBitForm W ((C.ports[lane.port]?.getD default).toPacketRow lane.lane)=false

/-- All physical copy lanes used by both membership paths, including
the control words of the 66 compression invocations. -/
def Wired {C : ChipCircuit} (path hash : ChipGroup) (ports : PathPortIndex)
    (constants : ConstantPorts) (W : Witness C.numWords) : Prop :=
    (∀ (side : Fin 2) (sig : BusBit), ZeroLane W (ports (sig.refs ⟨path,hash⟩ side.val))) ∧
    (∀ (side : Fin 2) (j : Fin 33) (ctl : Fin 12) (k : Fin 32), ZeroLane W (constants
      (hash.pinRef (hashInvocation side.val j) ((fixedControl (treeContext j) ctl).address+k.val))))

/-- A native receipt specializing the joint constructive result to the groups
and actual copy-lane indices in one compiled Recovery JoinSplit export. -/
structure CertifiedPaths (C : ChipCircuit) (groups : RootGroups) (hash : ChipGroup)
    (ports : PathPortIndex) (constants : ConstantPorts) where
  size : C.publicWords=26
  placement : Placement C
  pathGroup : placement.path=groups.path
  hashGroup : placement.hash=hash
  build : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords,
    C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧ Placed C placement s t W ∧
    groups.balance.body.LocalHolds (groups.balance.pinVal W 0) ∧
    (∀ i : Fin 2, balanceInput (groups.balance.pinVal W 0) (1+64*i.val)=(t.inputs i).value ∧
      balanceInput (groups.balance.pinVal W 0) (129+64*i.val)=(t.outputs i).value) ∧
    balanceInput (groups.balance.pinVal W 0) 257=s.net
  copies : ∀ {s t W}, Placed C placement s t W → W.bit 0 0=true →
    Wired groups.path hash ports constants W

def certifyPaths {C : ChipCircuit} (m : TransferProof.Members C) (hash : GroupMember C) (d : ChipDef)
    (ports : PathPortIndex) (constants : ConstantPorts) : Option (CertifiedPaths C m.groups hash.group ports constants) := do
  let g := m.groups
  let parent ← parentWriter? g.path.body
  if facts : C.publicWords=26 ∧ checkWords C.numWords C.publicWords C.groups.toList=true ∧
      g.path.wordBase≠hash.group.wordBase ∧ 2≤g.path.invocations ∧ 66≤hash.group.invocations ∧
      25729≤64*g.path.body.usedWords ∧ 11904≤64*hash.group.body.usedWords ∧
      g.path.body.checkPinBounds=true ∧ hash.group.body.checkPinBounds=true ∧
      Blake3.Aligned.checkChip {d with body := hash.group.body}=true ∧ Blake3.Aligned.checkWitness hash.group.body=true ∧
      0<g.balance.invocations ∧ 320≤64*g.balance.body.usedWords ∧ g.balance.body.checkPinBounds=true ∧
      checkBalanceBody g.balance.body=true ∧ checkBalancePadding g.balance.body=true ∧
      g.path.wordBase≠g.balance.wordBase ∧ hash.group.wordBase≠g.balance.wordBase ∧
      (List.finRange 2).all (fun j => checkPorts C ⟨g.path,hash.group⟩ j.val ports &&
        (List.finRange 33).all (fun h => checkTreePorts C hash.group (hashInvocation j.val h) (treeContext h) constants))=true then
    let ⟨size,words,diff,count,hs,ps,hsz,pb,hb,abi,write,act,space,bb,bal,pad,first,last,all⟩ := facts
    let p : Placement C := ⟨g.path,hash.group,m.path,hash.member,diff,count,hs,ps,hsz,pb,hb⟩
    return ⟨size,p,rfl,rfl,by
      intro s t h
      obtain ⟨W,pub,tree,good,amounts,net⟩ := installPathsAndBalance p size words parent d abi write m.balance act
        space bb bal pad ⟨fun eq => first (congrArg ChipGroup.wordBase eq),fun eq => last (congrArg ChipGroup.wordBase eq)⟩ h
      exact ⟨W,pub,tree,good,amounts,net⟩,by
      intro s t W tree unit
      constructor
      · intro side sig
        exact tree.copyLane side ports (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all side (List.mem_finRange _))).1 sig
      · intro side j ctl k
        exact tree.fixedLane side j constants (List.all_eq_true.mp
          (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all side (List.mem_finRange _))).2 j (List.mem_finRange _))
          unit ctl k⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.Path
