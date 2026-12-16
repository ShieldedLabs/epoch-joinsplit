import Proofs.Hash.Poseidon.ExportTrace
import Proofs.Hash.Poseidon.Boundary

/-! The scalar physically consumed by each fixed nullifier multiplication is
the Orchard Poseidon hash of the input's nk and rho plus the note's psi. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 FieldAdd
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

structure ScalarSite where
  input : ChipGroup
  side : Nat
  rho : Nat
  psi : Coordinate
  result : Coordinate
  addGate : Nat
  x : Nat
  y : Nat
  z : Nat

def ScalarSite.ports (s : ScalarSite) (a : Fin 64 → RoundSite) (i : Fin 5) : Coordinate × Coordinate :=
  match i.val with
  | 0 => (⟨s.input,s.side,1⟩,⟨(a 0).caller,(a 0).side,1⟩)
  | 1 => (⟨s.input,s.side,s.rho⟩,⟨(a 0).caller,(a 0).side,256⟩)
  | 2 => (⟨(a (Fin.last 63)).caller,(a (Fin.last 63)).side,(a (Fin.last 63)).resultPin⟩,⟨s.input,s.side,s.x⟩)
  | 3 => (s.psi,⟨s.input,s.side,s.y⟩)
  | _ => (⟨s.input,s.side,s.z⟩,s.result)

def ScalarSite.requests (s : ScalarSite) (a : Fin 64 → RoundSite) := (List.finRange 5).flatMap fun j =>
  let (x,y) := s.ports a j
  (List.range 255).map fun k => (x.ref k,y.ref k)

def ScalarSite.Spec (s : ScalarSite) (C : ChipCircuit) := ∀
    {pub : Witness C.publicWords} {W : Witness C.numWords}, C.Satisfies pub W →
    checkFramePlacement C.numPackets 0 C.groups.toList → ∀ nk rho psi : RecoveryJoinSplit.Base,
    natAt (s.input.pinVal W s.side) 1 = nk.val →
    natAt (s.input.pinVal W s.side) s.rho = rho.val →
    (s.psi.read W).toNat=psi.val →
    (s.result.read W).toNat=(RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters nk rho+psi).val

attribute [local irreducible] PackedAdder.decode Canonical.value RecoveryJoinSplit.poseidon FieldAdd.copied
set_option maxRecDepth 2048

def certifyScalar {C : ChipCircuit} {sch : Schedule} {rx ix : PortIndex}
    (model : sch.check RecoveryJoinSplit.Orchard.parameters) (trace : VerifiedPermutation C sch rx ix) (s : ScalarSite)
    (mem : s.input ∈ C.groups.toList) (lane : BitRef → BitRef → CopyLane) : Option (PLift (s.Spec C)) := do
  if active : s.side < s.input.invocations then
    if gate : FieldAdd.check s.input.body s.addGate s.x s.y (s.z-513) (s.z-257) s.z RecoveryJoinSplit.baseModulus then
      if ports : (List.finRange 5).all fun i => FieldAdd.copied C lane (s.ports trace.sites i).1 (s.ports trace.sites i).2 then
        return ⟨by
          intro pub W sat placed nk rho psi nkSource rhoSource psiSource
          let a := trace.sites
          have connected (i : Fin 5) := List.all_eq_true.mp ports i (List.mem_finRange _)
          have first := congrArg BitVec.toNat (copied_sound sat (connected 0))
          have second := congrArg BitVec.toNat (copied_sound sat (connected 1))
          change natAt (s.input.pinVal W s.side) 1 = natAt ((a 0).caller.pinVal W (a 0).side) 1 at first
          change natAt (s.input.pinVal W s.side) s.rho = natAt ((a 0).caller.pinVal W (a 0).side) 256 at second
          have hash := permutation_sound sat placed model trace.evidence nk rho (first.symm.trans nkSource)
            (second.symm.trans rhoSource)
          exact nullifierScalar sat placed mem active gate (connected 2) (connected 3) (connected 4)
            (RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters nk rho) psi hash psiSource⟩
      else none
    else none
  else none

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
