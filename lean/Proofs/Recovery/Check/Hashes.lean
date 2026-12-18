import Proofs.Recovery.Certificate
import Proofs.Recovery.Check.Layout

/-! Check the actual hash callers and pass their certified results into
the layout checker for key derivation, the two inputs and the two outputs. -/
open Ironwood.R1CS Ironwood.R1CS.Circuit Ironwood.R1CS.Circuit.JoinSplit
namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PoseidonProof TransferHash

private def indices (l : CircuitLayout) (name : String) (i : Nat) : Option (Array Nat) := do
  let node ← l.nodes.find? (fun node => node.invIdx == i && l.defs[node.chipIdx]?.any (·.body.name == name))
  let mut ids := #[]
  for k in node.childNodes do
    let child ← l.nodes[k]?
    let d ← l.defs[child.chipIdx]?
    if d.body.name.startsWith "jsSinsemilla" || d.body.name == "jsPositional" then
      ids := ids.push child.invIdx
  return ids

/-- Invocation numbers are hints. Missing addresses fail the range check.
The layout checker separately verifies every physical connection. -/
private def hashBatch (l : CircuitLayout) (f : Family l.circuit) : IO (Batch l.circuit) := do
  let calls ← TransferHash.all.mapM fun q => do
    let name := if q = .key then "jsKeys" else "jsNote"
    let (m,pin) ← RecoveryLayout.hashPorts l name
    unless m = Shape q ∧ pin = resultPin q do throw (IO.userError s!"unexpected {name} hash pins")
    let some ids := indices l name (index q) | throw (IO.userError "missing call indices")
    unless ids.size == 1+3*(m.count-1) do throw (IO.userError "wrong number of hash calls")
    return (q,ids)
  let some arithmetic := arithmeticCalls l (· == "jsPositional")
    | throw (IO.userError "missing Sinsemilla arithmetic calls")
  let products := arithmetic.foldl (fun (a : Std.HashMap (Nat × Nat) Nat) c =>
    a.insert (c.parentIndex,c.site.retPin) c.childIndex) {}
  let inv := fun (u : Task) =>
    let ⟨q,j⟩ := u
    let ids := (calls.lookup q).getD #[]
    let missing := (owner f (Shape q) j).group.invocations
    match j with
    | none => ids.getD 0 missing
    | some (i,k) =>
      let n := 3*i.val
      let prod := fun pin => (ids[n+3]?.bind fun a => products[(a,pin)]?).getD missing
      match k with
      | .low => ids.getD (n+1) missing
      | .high => ids.getD (n+2) missing
      | .add => ids.getD (n+3) missing
      | .denominator => prod 3826
      | .difference => prod 30269
  let some batch := Batch.check? f inv | throw (IO.userError "inactive or overlapping hash invocations")
  return batch

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble

namespace Ironwood.Recovery
open PositionalPorts.CachedDouble

def certify (l : CircuitLayout) : IO (Certificate l.circuit) := do
  let C := l.circuit
  unless C.wordLog == 21 && C.packetLog == 21 && C.portLog == 17 do throw (IO.userError "unexpected dimensions")
  let ranges : PLift (PackedPorts.fits C = true) ← if h : PackedPorts.fits C then pure ⟨h⟩
    else throw (IO.userError "invalid packed port")
  let raw ← loadParameters "circuits/joinsplit-parameters-8.bin" 8
  let params ← IO.ofExcept raw.withPositions
  let ok : PLift (ParameterCheck.check params 8 true = true) ←
    if h : ParameterCheck.check params 8 true then pure ⟨h⟩ else throw (IO.userError "wrong Orchard parameters")
  let some ts := tables? C l.defs params ok.down | throw (IO.userError "incorrect position or start table")
  IO.println "Certified all 109 position tables and both start tables."
  let ports := RecoveryLayout.copyIndex C
  let some family := family? l ts ports.find
    | throw (IO.userError "invalid positional or multiplication frame")
  unless family.member.group.invocations == 482 do throw (IO.userError "unexpected positional invocation count")
  let batch ← hashBatch l family
  IO.println s!"Checked {batch.writes.length} distinct active Sinsemilla frame invocations."
  let root ← RecoveryLayout.verify l params ok.down ports batch
  IO.println "Certified extraction from every satisfying witness against RecoveryJoinSplit.opens."
  return ⟨root.val,ranges.down,batch,root.property⟩

end Ironwood.Recovery
