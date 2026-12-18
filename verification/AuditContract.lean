import Lean
import Review.Contract

/-! The contract can be read and elaborated without importing the loaders
or the supporting Review subdirectories, even through indirect imports. -/
run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if (`Review).isPrefixOf m &&
        (m.getPrefix != `Review || m == `Review.Load || m == `Review.System) then
      throwError "Review.Contract depends on {m}"
