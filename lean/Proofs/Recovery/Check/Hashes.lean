import Proofs.Recovery.Certificate
import Proofs.Recovery.Check.Layout
import Proofs.Hash.Sinsemilla.DomainEquivalence

/-! Check the actual hash callers and pass their certified results into
the layout checker for key derivation, the two inputs and the two outputs. -/
open Ironwood.R1CS Ironwood.R1CS.Circuit Ironwood.R1CS.Circuit.JoinSplit
namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PoseidonProof RecoveryJoinSplit.Orchard TransferHash
attribute [local irreducible] parameters

open Ironwood.Recovery

structure HashReceipt (C : ChipCircuit) (q : TransferHash) where
  ids : Array Nat
  caller : GroupMember C
  active : index q < caller.group.invocations
  correct : Global C fun W =>
    let message := Shape q
    let w := caller.group.pinVal W (index q)
    let p := RecoveryJoinSplit.sinsemillaHash parameters message.initial (message.bits w)
    PointAt w (resultPin q) p ∧ RecoveryJoinSplit.Sequential.hash parameters message.initial (message.bits w) = some p

private def certify? {C} (f : Family C) (g : GroupMember C) (q : TransferHash)
    (active : index q < g.group.invocations) (ids : Array Nat) : Option (HashReceipt C q) := do
  let m := Shape q
  let i := index q
  let pin := resultPin q
  have lt : m.count-1 < m.count := by
    have pos (z : Message) : z.count-1 < z.count := by cases z <;> simp [Message.count]
    exact pos m
  let last ← run f g.group i m ids (m.count-1) lt
  let dest : Site := ⟨g.group,i,pin⟩
  if h : last.loc.link dest C f.ix then
    return ⟨ids,g,active,by
      intro pub W sat place
      let w := g.group.pinVal W i
      have e : m.count-1+1=m.count := by omega
      have state := last.result sat place
      change last.loc.At W (RecoveryJoinSplit.PallasGroup.forget (Domain.before m w (m.count-1+1))) ∧ Valid m w (m.count-1+1) at state
      have result := Site.move sat h state.1
      rw [e] at result
      have partialHash := definedHash m w (e ▸ state.2)
      have total := (RecoveryJoinSplit.Sequential.hash_value ..).mp
        (Option.isSome_iff_exists.mpr ⟨_,partialHash⟩)
      rw [Option.some.inj (partialHash.symm.trans total)] at result
      exact ⟨result,total⟩⟩
  else none

private def indices (l : CircuitLayout) (name : String) (i : Nat) : Option (Array Nat) := do
  let node ← l.nodes.find? (fun node => node.invIdx == i && l.defs[node.chipIdx]?.any (·.body.name == name))
  let mut ids := #[]
  for k in node.childNodes do
    let child ← l.nodes[k]?
    let d ← l.defs[child.chipIdx]?
    if d.body.name.startsWith "jsSinsemilla" || d.body.name == "jsPositional" then
      ids := ids.push child.invIdx
  return ids

def HashReceipt.asHash {C q} (h : HashReceipt C q) : NoteInput.Hash C :=
  ⟨h.caller.group,index q,Shape q,resultPin q,fun sat place => (h.correct sat place).1,by
    intro pub W sat place
    exact Option.isSome_iff_exists.mpr ⟨_,(h.correct sat place).2⟩⟩

private def checkOne (l : CircuitLayout) (family : Family l.circuit) (q : TransferHash) :
    IO (HashReceipt l.circuit q) := do
  let name := if q = .key then "jsKeys" else "jsNote"
  let some g := groupByName l.circuit name | throw (IO.userError s!"missing {name}")
  let (m,pin) ← RecoveryLayout.hashPorts l name
  unless m = Shape q ∧ pin = resultPin q do throw (IO.userError s!"unexpected {name} hash pins")
  unless g.group.invocations == (if q = .key then 1 else 4) do throw (IO.userError "wrong invocation count")
  let i := index q
  if hi : i < g.group.invocations then
    let some ids := indices l name i | throw (IO.userError "missing call indices")
    unless ids.size == 1+3*(m.count-1) do throw (IO.userError "wrong number of hash calls")
    let some proof := certify? family g q hi ids | throw (IO.userError s!"invalid {name} hash at {i}")
    IO.println s!"Certified {name} hash {i}, {m.count} digits, result pin {pin}."
    return proof
  else throw (IO.userError "inactive hash caller")

/-- Use the child indices already traversed by the hash checker. Missing
addresses are out of range, so the batch check rejects them. -/
private def batch? {C} (f : Family C) (receipts : ∀ q, HashReceipt C q) : Option (Batch C) :=
  let products := f.calls.foldl (fun (a : Std.HashMap (Nat × Nat) Nat) c =>
    a.insert (c.parentIndex,c.site.retPin) c.childIndex) {}
  Batch.check? f fun ⟨q,j⟩ =>
    let ids := (receipts q).ids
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

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble

namespace Ironwood.Recovery
open PositionalPorts PositionalPorts.CachedDouble PositionalPorts.TransferHash
open PoseidonProof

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
  let key ← checkOne l family .key
  let input ← checkOne l family (.input 0)
  let output ← checkOne l family (.output 0)
  let input' ← checkOne l family (.input 1)
  let output' ← checkOne l family (.output 1)
  let results : ∀ q, HashReceipt C q
    | .key => key
    | .input ⟨0,_⟩ => input
    | .input ⟨1,_⟩ => input'
    | .output ⟨0,_⟩ => output
    | .output ⟨1,_⟩ => output'
  let receipts := (TransferHash.all.map fun q => (results q).asHash).toArray
  let some batch := batch? family results | throw (IO.userError "inactive or overlapping hash invocations")
  IO.println s!"Checked {batch.writes.length} distinct active Sinsemilla frame invocations."
  let root ← RecoveryLayout.verify l params ok.down ports receipts batch
  IO.println "Certified extraction from every satisfying witness against RecoveryJoinSplit.opens."
  return ⟨root.val,ranges.down,batch,root.property⟩

end Ironwood.Recovery
