import Checks
import Ironwood.Outer.ReedSolomon

-- Keep the port list exact. Inspect the compiled import graph, including
-- private imports, without importing the application or other profiles.
run_cmd do
  let expected ← IO.FS.lines "rs-modules.txt"
  let mut actual : Array String := #[]
  for n in (← Lean.getEnv).header.moduleNames do
    if (`Ironwood).isPrefixOf n then
      actual := actual.push (n.toString.replace "." "/" ++ ".lean")
  for file in actual do
    unless expected.contains file do
      throwError "Unexpected RS dependency {file}"
  for file in expected do
    unless actual.contains file do
      throwError "Unused RS dependency {file}"

-- Both techniques bound the same agreement-set problem. The encoder
-- supplies the intersection bound once for all three stages.
#print Drift.Coding.ListBound
#check Ironwood.Outer.RS.Code.bounds
run_cmd auditAxioms [
  ``Drift.Coding.ListBound.johnson,
  ``Drift.Coding.ListBound.packing,
  ``Ironwood.Outer.Block.through_sound,
  ``Ironwood.Outer.Chain.honest,
  ``Ironwood.Outer.Chain.sound,
  ``Ironwood.Outer.Chain.knowledge,
  ``Ironwood.Outer.Chain.backward_eq,
  ``Ironwood.Outer.Chain.extract_eq,
  ``Ironwood.Outer.Chain.extraction,
  ``Ironwood.Outer.RS.Code.correct,
  ``Ironwood.Outer.RS.valid,
  ``Ironwood.Outer.RS.knowledge]
