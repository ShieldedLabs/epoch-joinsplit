import Proofs.Arithmetic.Reduction.Ports
import Proofs.Hash.Blake2b.ExportCheck
import Proofs.Hash.Poseidon.ExportTrace

namespace Ironwood.R1CS.Circuit.JoinSplit.PrfExport
open RecoveryBlake2 PoseidonProof PackedAdder
open Epoch.Certified.Action (readBytes)
open RecoveryJoinSplit (expandSeed)

def seedBytes {n} (r : Record) (w : Witness n) := readBytes (fun j => eval w (r.seed j)) 0 32
def dataBytes {n} (r : Record) (w : Witness n) := readBytes (fun j => eval w (r.data j)) 0 r.size

def Result (C : ChipCircuit) (r : Record) (p : Nat) (g : ChipGroup) (inv pin : Nat) :=
  ∀ {pub W}, C.Satisfies pub W → checkFramePlacement C.numPackets 0 C.groups.toList →
    natAt (g.pinVal W inv) pin = expandSeed (seedBytes r W) r.tag (dataBytes r W).toArray % p

structure Body (C : ChipCircuit) (test : ChipDef → Bool) where
  group : GroupMember C
  defn : ChipDef
  equal : group.group.body = defn.body
  checked : test defn

def register (C : ChipCircuit) (defs : Array ChipDef) (name : String) (test : ChipDef → Bool) :
    Option (Body C test) := do
  let g ← groupByName C name
  let d ← defs.find? (fun d => d.body.name == name)
  let chip := {d with body := g.group.body}
  if ok : test chip then return ⟨g,chip,rfl,ok⟩ else none

/-- Rebuild the compression and reduction use from the expected message,
modulus, and caller. Candidate addresses supply locations for the copy checks. -/
def verify {C : ChipCircuit} {p : Nat} (hash : Body C RecoveryBlake2.check)
    (red : Body C (fun d => Reduction.check d p)) (small : p ≤ 2^255) (ix : PortIndex)
    (r : Record) (g : ChipGroup) (inv pin first digestPin reducerInv : Nat) :
    Option (PLift (Result C r p g inv pin)) := do
  let h : Calls := ⟨hash.defn,hash.group.group,first,r⟩
  let d : Reducer := ⟨g,inv,digestPin,red.group.group,reducerInv,pin⟩
  if ok : first+h.lastIndex < hash.group.group.invocations && h.checkCalls C ix &&
      reducerInv < red.group.group.invocations && d.check h C ix && Reduction.resultCheck d C ix then
    return ⟨by
      intro pub W sat layout
      simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
      exact Reduction.callerExpandSeedMod sat layout h hash.group.member hash.equal hash.checked ok.1
        ok.2.1 d ok.2.2.2.1 ok.2.2.2.2 red.defn p red.equal red.group.member ok.2.2.1 red.checked small⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.PrfExport
