import Proofs.Transaction.Membership.TreePorts
import Proofs.Hash.Blake2b.Ports

/-! Build the lookup index once. Entries select candidate lanes. Each
consumer still proves its equation against the matching physical port. -/
open Ironwood.R1CS Ironwood.R1CS.Circuit Ironwood.R1CS.Circuit.JoinSplit

/-- Each witness word has a short list of its incidences in packed ports.
The index only proposes candidates. Every caller checks the complete equation
against the actual layout before using the candidate in a proof. -/
private structure Incidence where
  port : Nat
  src : Nat
  dst : Nat
  len : Nat

private def incidences (C : ChipCircuit) : Array (List Incidence) := Id.run do
  let mut byWord := Array.replicate C.numWords []
  for h : p in [:C.ports.size] do
    let port := C.ports[p]
    for w in port.words do
      byWord := byWord.modify w (⟨p,0,0,64⟩ :: ·)
    for r in port.runs do
      byWord := byWord.modify r.word (⟨p,r.srcBit,r.dstLane,r.len⟩ :: ·)
  return byWord

/-- A unique incidence is already a candidate. For a shared word, use
the full equation to disambiguate multiple uses of the requested bit. -/
private def chooseLane (r : BitRef) (matchesLane : CopyLane → Bool) : List Incidence → CopyLane
  | [] => default
  | a::rest =>
    let k := a.dst + (r.bit - a.src)
    if h : a.src ≤ r.bit ∧ r.bit < a.src+a.len ∧ k < 64 then
      let l : CopyLane := ⟨a.port,k,h.2.2⟩
      if rest.isEmpty || matchesLane l then l else chooseLane r matchesLane rest
    else chooseLane r matchesLane rest

private def portIndex (C : ChipCircuit) (byWord : Array (List Incidence)) : RecoveryBlake2.PortIndex
  | [] => default
  | r::rs => chooseLane r (fun l => Path.portHolds C l (r::rs)) (byWord[r.word]?.getD [])

/-- Bundle the function to build the incidence index once, before applying
it to individual bit equations. -/
structure RecoveryLayout.CopyIndex where
  find : RecoveryBlake2.PortIndex
  constants : ConstantPorts

private def constantPorts (C : ChipCircuit) (byWord : Array (List Incidence)) : ConstantPorts :=
  fun r => chooseLane r (fun l =>
    let form := (C.ports[l.port]?.getD default).toPacketRow l.lane
    form == #[r] || form == #[⟨0,0⟩,r]) (byWord[r.word]?.getD [])

def RecoveryLayout.copyIndex (C : ChipCircuit) : RecoveryLayout.CopyIndex :=
  let byWord := incidences C
  ⟨portIndex C byWord,constantPorts C byWord⟩
