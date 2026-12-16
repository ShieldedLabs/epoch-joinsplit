import Proofs.Transaction.Transfer

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferProof
open PoseidonProof NoteInput RecoveryJoinSplit
set_option maxRecDepth 8192

structure Members (C : ChipCircuit) where
  groups : RootGroups
  root : groups.root ∈ C.groups.toList
  path : groups.path ∈ C.groups.toList
  balance : groups.balance ∈ C.groups.toList

def verifyRoot {C : ChipCircuit} (m : Members C) (hash : GroupMember C) (copies : Copies)
    (flows : verifyRootFlows C copies m.groups) (constants : ConstantPorts) (ports : Path.PathPortIndex) :
    Option { r : RootFacts C m.groups // r.copies = copies } := do
  let g := m.groups
  if ok : C.publicWords = 26 ∧ checkFramePlacement C.numPackets 0 C.groups.toList = true ∧
      checkPublished C copies g = true ∧ 0<g.root.invocations ∧
      checkBalanceBody g.balance.body = true ∧ 0<g.balance.invocations ∧
      2≤g.path.invocations ∧ 66≤hash.group.invocations ∧ Blake3.Aligned.check hash.group.body = true ∧
      Path.checkSwaps g.path.body = true ∧ Path.checkGuard g.path.body = true ∧
      (List.finRange 2).all (fun j => Path.checkPorts C ⟨g.path,hash.group⟩ j.val ports &&
        (List.finRange 33).all (fun h => checkTreePorts C hash.group (Path.hashInvocation j.val h) (treeContext h) constants)) = true then
    return ⟨⟨ok.1,ok.2.1,copies,flows,ok.2.2.1,m.root,ok.2.2.2.1,ok.2.2.2.2.1,m.balance,ok.2.2.2.2.2.1,by
      intro pub W sat placed j
      obtain ⟨size,_,_,_,_,_,pathActive,hashActive,body,swaps,guard,all⟩ := ok
      have side := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all j (List.mem_finRange _))
      exact Path.inputMembership j sat placed (by omega) flows m.path (by change j.val < g.path.invocations; have := j.isLt; omega)
        hash.member (by intro h; unfold Path.hashInvocation; have := h.isLt; have := j.isLt; omega)
        body constants (fun h => List.all_eq_true.mp side.2 h (List.mem_finRange _)) side.1 swaps guard⟩,rfl⟩
  else none

structure ProductProof (C : ChipCircuit) where
  group : ChipGroup
  index : Nat
  bus : Bus
  cert : VariableBase.Result C group index bus

def ProductProof.forCaller {C : ChipCircuit} (p : ProductProof C) (src : InputSource C) :
    Option (PLift src.variable) := do
  let v := src.variableUse
  if ok : startWord v.child v.childIndex = startWord p.group p.index ∧ v.definition.output = p.bus then
    return ⟨by
      intro pub W sat placed
      change ∀ q : Point, q.onCurve → q ≠ .identity → PositionalPorts.PointAt (v.child.pinVal W v.childIndex) 1 q →
        ∀ k : Fin 510, PackedAdder.parity (v.child.pinVal W v.childIndex) (v.definition.output[k.val]?.getD #[]).toList =
          PointFrame.coordBit (PointAddition.coordinates (q.scale (RecoveryJoinSplit.scalar
            (natAt (v.child.pinVal W v.childIndex) 511)))) k
      rw [samePins ok.1 W,ok.2]
      exact p.cert sat placed⟩
  else none

structure AtSide (P : Fin 2 → Prop) where
  side : Fin 2
  cert : P side

def both {P : Fin 2 → Prop} (a : Array (AtSide P)) : Option (PLift (∀ j, P j)) := do
  let get := fun (j : Fin 2) => a.findSome? (fun x => if h : x.side=j then some (PLift.up (h ▸ x.cert) : PLift (P j)) else none)
  let left ← get 0
  let right ← get 1
  return ⟨by intro j; fin_cases j <;> first | exact left.down | exact right.down⟩

/-- Native checks construct this receipt for the compiled transfer decoder. -/
structure Certified (C : ChipCircuit) where
  groups : RootGroups
  size : C.publicWords = 26
  sound : ∀ bytes W, C.Satisfies (Public.packFor size bytes) W →
    ∃ s t, decode groups bytes W = some (s,t) ∧ s.encode = bytes ∧ transferRules Orchard.parameters s t

def certify {C : ChipCircuit} {g : RootGroups} (root : RootFacts C g) (key : KeyDerivation.Result C g)
    (inputs : Array (AtSide (RootInputResult C g)))
    (outputs : Array (AtSide (fun j => OutputResult C g.output j.val g.pins.outputCmx g.pins.outputAmount))) :
    Option (Certified C) := do
  let i ← both inputs
  let o ← both outputs
  return ⟨g,root.size,correct root key i.down o.down⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferProof
