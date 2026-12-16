import Proofs.Hash.Sinsemilla.Sequential.Hash
import Proofs.Hash.Sinsemilla.DomainEquivalence

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open RecoveryJoinSplit TransferHash
attribute [local irreducible] Orchard.parameters keys expandSeed sinsemillaHash

/-- Field assignments for all five key and note hashes, with outputs fixed
to the complete specification values used by RecoveryJoinSplit.opens. -/
def assignments (s : Statement) (t : Transfer) : Prop :=
  ∀ q : TransferHash, let bits := preimage s t q
    withStart (Shape q) (bits.toChunks 10)
      (PointAddition.coordinates (sinsemillaHash Orchard.parameters (Shape q).initial bits))

theorem assignments_iff (s : Statement) (t : Transfer) :
    assignments s t ↔ Sequential.defined Orchard.parameters s t := by
  have single (q : TransferHash) :
      let bits := preimage s t q
      withStart (Shape q) (bits.toChunks 10)
          (PointAddition.coordinates (sinsemillaHash Orchard.parameters (Shape q).initial bits)) ↔
        (Sequential.hash Orchard.parameters (Shape q).initial bits).isSome := by
    dsimp only
    rw [hashExact]
    constructor
    · intro eq
      cases h : Sequential.hash Orchard.parameters (Shape q).initial (preimage s t q) with
      | none => rw [h] at eq; cases eq
      | some => rfl
    · intro h
      rw [(Sequential.hash_value ..).mp h]; rfl
  rw [←Sequential.sequential_iff,Sequential.passesSequential,List.all_eq_true]
  constructor
  · intro a q _
    exact (single q).mp (a q)
  · intro test q
    apply (single q).mpr
    apply test
    cases q with
    | key => simp [TransferHash.all]
    | input j | output j => fin_cases j <;> decide

/-- Exact equivalence of the five optimized field traces and the Recovery
opening relation, with the rest of the transfer at specification level. -/
theorem opening_iff (s : Statement) (t : Transfer) :
    transferRules Orchard.parameters s t ∧ assignments s t ↔ RecoveryJoinSplit.opens Orchard.parameters s t := by
  rw [assignments_iff,RecoveryJoinSplit.opens]

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
