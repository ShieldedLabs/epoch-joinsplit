import Checks
import Boundary.Reference

/-!
# Reference implementation audit

For the knowledge claim, start with ./check review. For implementation details,
run ./check reference. Read Reference.lean for the verifier, extraction
algorithm and failure event. This audit expands the surrounding definitions
that give the two statements their meaning. The import guard and axiom
check below also cover the proofs that connect the verifier to replay.
-/
open Ironwood Ironwood.Boundary Ironwood.Outer Ironwood.Security

#check Reference.knowledge_soundness
#check Reference.extraction_cost

/-! ## The experiment

Check that every query costs one call, including retries and verification.
Fresh keys receive uniform answers. Repeated keys reuse their answers.
The statement is part of the structured keys. A position draw returns
a work tag and an ordered sample of distinct positions in one call. -/
#check Reference.maxCalls.eq_1
#check Reference.maxCalls.eq_2
#print DriftLab.Algo.prob
#check DriftLab.Algo.expect.eq_1
#check DriftLab.Algo.expect.eq_2
#print Online.Stamp
#print Online.Context
#print Online.family
#print Online.Input
#print Online.Reply
#print Composition.Question
#print Composition.Question.shape
#print Composition.Masked
#check InnerProof.schedule
#check InnerProof.distinct
#check InnerCheck.Ticket.masked_eq_iff
#print Outer.Link.Sample
#print Outer.Link.Result

/-! ## Inputs and required output

Check the circuit parameters and shared layout. Compare the exact public
bytes and transfer conditions with the intended transaction rules. -/
#check Reference.verify
#check Reference.extract
#print Certified
#print Dimensions
#print R1CS.Circuit.JoinSplit.RootGroups
#print Boundary.decode
#print Boundary.readPacked
#print Composition.Layout
#print Online.Exits
#print Commitment.treeLog
#print Commitment.isTree
#print Security.Opens
#print RecoveryJoinSplit.opens
#print RecoveryJoinSplit.transferRules
#print RecoveryJoinSplit.Sequential.defined

-- The schedule must include all the extra early observations and the
-- 134-position terminal threshold. There are 27 + 5 terminal equations.
example : [First.schedule, Second.schedule, Third.schedule].map (fun s =>
    (s.logN,s.shape.m,s.shape.depth,s.queries,s.shape.anchors,s.shape.workBits,
      (List.range s.shape.depth).reverse.map s.shape.fresh,s.cutoff+1,s.width)) =
    [(20,16,4,56,2,12,[4,4,4,4],268407,197),
     (18,12,4,38,2,12,[4,4,4,4],33643,64),
     (17,7,5,11,27,15,[3,3,3,3,5],134,4)] := by rfl

-- Check the compiled imports, including private ones. Keep this target
-- independent of byte replay, the privacy proof and extracted Rust.
run_cmd do
  let allowed := [`Boundary.BackwardPass, `Boundary.Circuit, `Boundary.DecodeInventory,
    `Boundary.Ideal, `Boundary.Index,
    `Boundary.Packed, `Boundary.TransferInventory,
    `Boundary.TreeReads,
    `Boundary.Program, `Boundary.InnerTrial, `Boundary.InnerRounds, `Boundary.MaskedPath,
    `Boundary.VerifyInner, `Boundary.Authentication, `Boundary.Equations, `Boundary.VerifyOuter, `Boundary.Reference]
  for n in (← Lean.getEnv).header.moduleNames do
    if ((`Boundary).isPrefixOf n && !allowed.contains n) ||
        ((`Security).isPrefixOf n && n != `Security.Opening) ||
        ((`Ironwood.Verifier).isPrefixOf n && n != `Ironwood.Verifier.Arithmetic) ||
        (`Ironwood.Privacy.Simulation).isPrefixOf n || (`Privacy).isPrefixOf n || (`Rust).isPrefixOf n then
      throwError "Unexpected dependency in the typed protocol proof: {n}"

run_cmd auditAxioms [``Reference.knowledge_soundness, ``Reference.extraction_cost,
  ``InnerCheck.Ticket.masked_eq_iff, ``Reference.control, ``Reference.accepted, ``Reference.measured,
  ``Index.edges, ``Index.producer, ``inner_ok, ``stages_ok,
  ``Composition.Transcript.recoverAt, ``Online.backward_eq,
  ``Online.Transcript.independent, ``RS.Code.correct, ``Commitment.Proof.recover]
