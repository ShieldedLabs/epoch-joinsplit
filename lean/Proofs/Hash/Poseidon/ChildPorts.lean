import Proofs.Hash.Poseidon.Frames
import Circuit.Compile

/-! Physical operands and results of arithmetic callees used by an ordinary
Poseidon round or by the tuned permutation's two coordinate changes. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 PackedAdder

structure ChildUse where
  parent : ChipGroup
  parentIndex : Nat
  site : CallSite
  child : ChipGroup
  childIndex : Nat
  definition : ChipDef

def ChildUse.source (a : ChildUse) (k : Nat) : Refs :=
  match a.site.args[k]? with
  | some (.bound xs) => xs.toList.map (a.parent.pinRef a.parentIndex)
  | _ => []

def ChildUse.result (a : ChildUse) (k : Nat) : Refs :=
  (a.definition.output[k]?.getD #[]).toList.map (a.child.pinRef a.childIndex)

def ChildUse.check (a : ChildUse) (C : ChipCircuit) (ix : PortIndex) : Bool :=
  a.site.args.all (fun arg => match arg with | .bound _ => true | _ => false) &&
    (List.range a.site.args.size).all (fun k =>
      bound C ix (a.child.pinRef a.childIndex (1+k)) (a.source k)) &&
    (List.range a.site.retBits).all (fun k =>
      bound C ix (a.parent.pinRef a.parentIndex (a.site.retPin+k)) (a.result k))

def ChildUse.requests (a : ChildUse) : Array Refs := Id.run do
  let mut req := #[]
  for k in [:a.site.args.size] do req := req.push (equation (a.child.pinRef a.childIndex (1+k)) (a.source k))
  for k in [:a.site.retBits] do req := req.push (equation (a.parent.pinRef a.parentIndex (a.site.retPin+k)) (a.result k))
  return req

theorem arithmeticInput {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : ChildUse} {ix} (valid : a.check C ix) {i : Nat} (hi : i < a.site.args.size) :
    a.child.pinVal W a.childIndex (1+i) = eval W (a.source i) :=
  bound_sound sat (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2 i (List.mem_range.mpr hi))

theorem arithmeticReturn {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : ChildUse} {ix} (valid : a.check C ix) {i : Nat} (hi : i < a.site.retBits) :
    a.parent.pinVal W a.parentIndex (a.site.retPin+i) = eval W (a.result i) :=
  bound_sound sat (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 i (List.mem_range.mpr hi))

def collectCalls (l : CircuitLayout) (parentMatches calleeMatches : String → Bool) : Option (Array ChildUse) := do
  let mut children := #[]
  for node in l.nodes do
    let d ← l.defs[node.chipIdx]?
    if !parentMatches d.body.name then continue
    let some gi ← l.groupOfChip[node.chipIdx]? | none
    let parent ← l.circuit.groups[gi]?
    guard (parent.body.name == d.body.name && node.invIdx < parent.invocations && d.calls.size == node.childNodes.size)
    for j in [:d.calls.size] do
      let site := d.calls[j]!
      if !calleeMatches site.callee then continue
      let childNode ← l.nodes[node.childNodes[j]!]?
      let cd ← l.defs[childNode.chipIdx]?
      let some gi ← l.groupOfChip[childNode.chipIdx]? | none
      let child ← l.circuit.groups[gi]?
      guard (cd.body.name == site.callee && child.body.name == cd.body.name &&
        childNode.invIdx < child.invocations && cd.output.size == site.retBits && cd.inputBits == site.args.size && site.retPin > 0)
      children := children.push ⟨parent,node.invIdx,site,child,childNode.invIdx,cd⟩
  return children

def arithmeticCalls (l : CircuitLayout) (parentMatches : String → Bool := (·.startsWith "jsPoseidon")) :=
  collectCalls l parentMatches (["pallasMul","pallasSquare","pallasMds"].contains ·)

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
