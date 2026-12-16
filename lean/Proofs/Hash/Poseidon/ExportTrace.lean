import Proofs.Hash.Poseidon.Receipts
import Proofs.Hash.Poseidon.Permutation

/-! Construct logical evidence for each exported permutation directly from
the checked physical gates and copy lanes. Proof fields erase at runtime. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 Matrix

structure GroupMember (C : ChipCircuit) where
  group : ChipGroup
  member : group ∈ C.groups.toList

def groupByName (C : ChipCircuit) (name : String) : Option (GroupMember C) := do
  let i ← C.groups.findIdx? (fun g => g.body.name == name)
  if h : i<C.groups.size then return ⟨C.groups[i],Array.getElem_mem_toList h⟩ else none

structure FusedMember (C : ChipCircuit) extends GroupMember C where
  fused : Fused
  valid : fused.check group.body = true

def registerFused (C : ChipCircuit) (f : Fused) (name : String) : Option (FusedMember C) := do
  let group ← groupByName C name
  if h : f.check group.group.body then return ⟨group,f,h⟩ else none

structure Phase (C : ChipCircuit) (s : Schedule) (rx ix : PortIndex) where
  site : RoundSite
  wire : site.check s C rx = true
  member : site.group ∈ C.groups.toList
  callerMember : site.caller ∈ C.groups.toList
  active : site.instanceIndex < site.group.invocations
  frame : FrameEvidence C s site ix

private def phase {C : ChipCircuit} {s : Schedule} {rx ix : PortIndex}
    (a : RoundSite) (mem : a.group ∈ C.groups.toList) (caller : a.caller ∈ C.groups.toList) (frame : FrameEvidence C s a ix) :
    Option (Phase C s rx ix) :=
  if active : a.instanceIndex < a.group.invocations then
    if h : a.check s C rx then some ⟨a,h,mem,caller,active,frame⟩ else none
  else none

def certifyRound (C : ChipCircuit) (s : Schedule) (rx ix : PortIndex) (raw : RoundSite)
    (caller : GroupMember C) (idx : Fin 64) (families : Array (Registered C)) (uses : Array ChildUse)
    (fused : Option (FusedMember C)) : Option (Phase C s rx ix) := do
  if fullRound : isFull idx then
    let grp ← groupByName C raw.group.body.name
    let a := {raw with index := idx,group := grp.group,caller := caller.group}
    let p := full (s.round idx).mix fused.isSome
    let table := candidates families uses a.definition a.group a.instanceIndex
    let slots := fun i => table[i]?.join
    if h : p.check {a.definition with body := a.group.body} then
      if c : programCheck ix a.group a.instanceIndex slots p.ops (Cursor.begin 6) then
        if r : a.returns p.resultPin then
          return ← phase a grp.member caller.member (.full fused.isSome fullRound _ h (programCheck_sound _ _ c) r)
    return ← none
  else
    have partialRound := Bool.eq_false_iff.mpr fullRound
    if let some f := fused then
      let a := {raw with index := idx,group := f.group,caller := caller.group}
      if m : f.fused.m=(s.round idx).mix then
        if r : a.returns fusedOutput then
          return ← phase a f.member caller.member (.fused partialRound f.fused m f.valid r)
      return ← none
    let grp ← groupByName C raw.group.body.name
    let a := {raw with index := idx,group := grp.group,caller := caller.group}
    let m := (s.round idx).mix
    let p := sparseRound (m 0 0)
    let table := candidates families uses a.definition a.group a.instanceIndex
    let slots := fun i => table[i]?.join
    if sp : a.sparse then
      if matrix : sparseMix m = m then
        if h : p.check {a.definition with body := a.group.body} then
          if c : programCheck ix a.group a.instanceIndex slots p.ops (Cursor.begin 10) then
            if r : a.returns p.resultPin then
              return ← phase a grp.member caller.member (.sparse partialRound sp _ matrix h (programCheck_sound _ _ c) r)
    return ← none

private def asBasis (m : M) : Basis := ⟨m 0 0,m 1 1,m 1 2,m 2 1,m 2 2⟩

def certifyStep {C : ChipCircuit} (s : Schedule) (ix : PortIndex) (families : Array (Registered C))
    (uses : Array ChildUse) (perm : ChipDef) (prior next : RoundSite)
    (parent : prior.caller ∈ C.groups.toList) : Option (PLift (StepEvidence C s prior next ix)) := do
  let matrix := (s.round next.index).enter
  if id : matrix = 1 then
    if link : next.reads prior.caller prior.side (previousSources prior) then return ⟨.forward id link⟩
    return ← none
  let basis := asBasis matrix
  let gateOffset := if next.index.val == 4 then 0 else 1536
  let child ← perm.calls.findIdx? (fun x => x.retPin == prior.resultPin+765)
  let start := changeCursor prior gateOffset child
  let table := candidates families uses perm prior.caller prior.side
  let slots := fun i => table[i]?.join
  if rel : basis.matrix = matrix then
    if active : prior.side < prior.caller.invocations then
      if prog : checkedOps {perm with body := prior.caller.body} (changeOps basis) start then
        if children : programCheck ix prior.caller prior.side slots (changeOps basis) start then
          if sources : next.reads prior.caller prior.side (changes basis prior gateOffset child) then
            return ⟨.change basis rel gateOffset child perm _ parent active
              ⟨prog,programCheck_sound _ _ children,sources⟩⟩
  return ← none

private def allFin {n : Nat} {P : Fin n → Prop} (attempt : ∀ i, Option (PLift (P i))) :
    Option (PLift (∀ i, P i)) :=
  if ok : (List.finRange n).all (fun i => (attempt i).isSome) then
    some ⟨fun i => ((attempt i).get (List.all_eq_true.mp ok i (List.mem_finRange i))).down⟩
  else none

structure VerifiedPermutation (C : ChipCircuit) (s : Schedule) (rx ix : PortIndex) where
  sites : Fin 64 → RoundSite
  evidence : PermutationEvidence C s sites rx ix

def verifyPermutation (C : ChipCircuit) (s : Schedule) (rx ix : PortIndex) (side : Nat)
    (rounds : Array RoundSite) (perm : ChipDef) (families : Array (Registered C))
    (uses : Array ChildUse) (fused : Option (FusedMember C)) : Option (VerifiedPermutation C s rx ix) := do
  let caller ← groupByName C "jsPoseidon"
  let mut phases := #[]
  for i in List.finRange 64 do
    let raw ← rounds.find? (fun r => r.side==side && r.index==i)
    let stage ← certifyRound C s rx ix raw caller i families uses fused
    phases := phases.push stage
  let first ← phases[0]?
  let stage := fun i : Fin 64 => phases[i.val]?.getD first
  let a := fun i => (stage i).site
  if id : ∀ i, (a i).index = i then
    if h0 : (s.round 0).enter = 1 then
      if initial : (a 0).reads (a 0).caller (a 0).side initialSources then
        let edges ← allFin (n := 63) (P := fun i => StepEvidence C s (a i.castSucc) (a i.succ) ix) (fun i =>
          certifyStep s ix families uses perm (a i.castSucc) (a i.succ) (stage i.castSucc).callerMember)
        return ⟨a,⟨id,fun i => (stage i).wire,fun i => (stage i).member,fun i => (stage i).active,
          fun i => (stage i).frame,h0,initial,edges.down⟩⟩
  return ← none

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
