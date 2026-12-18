import Checks
import Ironwood.BinaryR1CS.Proofs.ToPacked
import Boundary.InnerSoundness

/-! Audit the Recovery soundness chain without a commitment or continuation. -/
section
open Ironwood.BinaryR1CS
example : Security := verified
example : Knowledge := knowledge
example : ToPacked.Security := ToPacked.verified
example : ToPacked.Knowledge := ToPacked.knowledge
end

run_cmd auditAxioms [
  ``Ironwood.BinaryR1CS.contraction,
  ``Ironwood.BinaryR1CS.public_reduction,
  ``Ironwood.BinaryR1CS.verified,
  ``Ironwood.BinaryR1CS.knowledge,
  ``Ironwood.BinaryR1CS.ToPacked.public_reduction,
  ``Ironwood.BinaryR1CS.ToPacked.switch_rate,
  ``Ironwood.BinaryR1CS.ToPacked.later_rate,
  ``Ironwood.BinaryR1CS.ToPacked.verified,
  ``Ironwood.BinaryR1CS.ToPacked.knowledge,
  ``Drift.Scope.sound,
  ``Drift.Reduction.compose_eq_invoke,
  ``Ironwood.Inner.tagged_sound,
  ``Ironwood.Inner.price_eq,
  ``Ironwood.Boundary.satisfies,
  ``Ironwood.Recovery.transferOfWitness_opens,
  ``Ironwood.Boundary.RecoveryInner.public_eq,
  ``Ironwood.Boundary.RecoveryInner.extract_eq,
  ``Ironwood.Boundary.RecoveryInner.caller_bounds,
  ``Ironwood.Boundary.RecoveryInner.reduction_sound,
  ``Ironwood.Boundary.RecoveryInner.sound,
  ``Ironwood.Boundary.RecoveryInner.trial_bound,
  ``Ironwood.Boundary.RecoveryInner.log_bound]
