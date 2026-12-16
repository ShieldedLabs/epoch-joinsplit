import Proofs.Curve.Addition.BatchPorts

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase
open PackedAdder PoseidonProof PositionalPorts
open RecoveryJoinSplit (Point)

/-- The mathematical contract for a deployed variable-base invocation. Joins
that supply a diversifier establish its point and nonidentity precondition. -/
def Result (C : ChipCircuit) (g : ChipGroup) (inv : Nat) (out : Bus) : Prop :=
  Global C fun W => ∀ p : Point, p.onCurve → p ≠ .identity → PointAt (g.pinVal W inv) 1 p →
    ∀ k : Fin 510, parity (g.pinVal W inv) (out[k.val]?.getD #[]).toList =
      PointFrame.coordBit (RecoveryJoinSplit.PointAddition.coordinates
        (p.scale (RecoveryJoinSplit.scalar (natAt (g.pinVal W inv) 511)))) k

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase
