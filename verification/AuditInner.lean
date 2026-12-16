import Checks
import Boundary.InnerSoundness

/-! Audit the Recovery soundness chain without a commitment or continuation. -/
run_cmd auditAxioms [
  ``DriftLab.Scope.sound,
  ``DriftLab.Reduction.compose_eq_invoke,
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
