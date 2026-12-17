import Checks
import Boundary.Typed

/-!
# Read the RSM2 knowledge claim without the byte compiler

Run ./check rs-knowledge. Follow the names with Go to Definition.
The three sections below are the public review boundary.
-/
open Ironwood Ironwood.Boundary Ironwood.Outer Ironwood.Security
open Ironwood.Boundary.RSM2.Typed

/-! ## 1. What is the experiment?

For any fixed certified circuit and checked placement, the adversary
can interleave arbitrary trials, branch, retry and finally pick any
transcript in the log. The public statement rule may use earlier answers.
Check the cutoff at the first inner or bridge trial of each branch.
The bound covers the joint event of acceptance and extraction failure.
It includes the queries needed to verify the submitted transcript.
A position reply is a work tag and an ordered sample without replacement.
Generating that sample from bytes is outside this theorem. -/
#check end_to_end
#print Guarantee
#print RSM2.Typed.failure
#print Certified
#print Placement.Checked
#print Calls
#print Online.Context
#print Online.Input
#print Online.Reply
#print Outer.Link.Sample
#print Outer.Link.Result
#print Outer.Terminal.Coins
#print Composition.Adaptive.prior

/-! ## 2. What counts as acceptance?

This is a mathematical replay relation. The universal condition on
unmasking in Replays is part of that relation. To apply the theorem to a
byte verifier one must prove that its accepted runs supply these replays.
Merkle openings still have to authenticate against actual random hash
answers. The verifier has no access to the decoder's partial words. -/
#print accepts
#print Composition.Transcript.Accepts
#print Composition.Masked
#print Composition.Replays
#print Composition.Passed
#print Online.Transcript.accepts
#print Online.Transcript.replay
#print Online.Linked
#print Online.ClosedOut

/-! ## 3. What is extracted and what does it cost?

Check the exact public input, transaction rules and hash guards. The
verifier saves the three roots, fold paths and final column. Starting
there, price the index, tree reads, support selection, column decodes,
basis conversion, witness restoration and transfer conversion. -/
#print recovered
#print RSM2.Typed.extract
#print save
#print Online.Exits
#print Outer.Terminal.reconstruct
#print inspect
#print Inventory.recover
#print Index.build
#print Index.add
#print Index.trees
#print Inventory.backward
#print Inventory.stage
#print Coding.Decode.batch
#print Inventory.finish
#print RecoveryJoinSplit.transferRules
#print RecoveryJoinSplit.Sequential.defined

-- The schedule must include all the extra early observations and the
-- 134-position terminal threshold. There are 27 + 5 terminal equations.
example : [RS.initial, RS.middle, Third.schedule].map (fun s =>
    (s.logN,s.shape.m,s.shape.depth,s.queries,s.shape.anchors,s.shape.workBits,
      (List.range s.shape.depth).reverse.map s.shape.fresh,s.cutoff+1,s.width)) =
    [(20,16,4,56,2,12,[4,4,4,4],268407,197),
     (18,12,4,38,2,12,[4,4,4,4],33643,64),
     (17,7,5,11,27,15,[3,3,3,3,5],134,4)] := by rfl

-- Check the compiled imports, including private ones. Keep this target
-- independent of byte replay, the privacy proof and extracted Rust.
run_cmd do
  let allowed := [`Boundary.BackwardPass, `Boundary.Circuit, `Boundary.DecodeInventory,
    `Boundary.HashLog, `Boundary.Ideal, `Boundary.Index, `Boundary.Layout,
    `Boundary.Packed, `Boundary.Placement, `Boundary.Setup, `Boundary.TransferInventory,
    `Boundary.TreeReads, `Boundary.Typed, `Boundary.Witness]
  for n in (← Lean.getEnv).header.moduleNames do
    if ((`Boundary).isPrefixOf n && !allowed.contains n) ||
        ((`Ironwood.Verifier).isPrefixOf n && n != `Ironwood.Verifier.Arithmetic) ||
        (`Privacy).isPrefixOf n || (`Rust).isPrefixOf n then
      throwError "Unexpected dependency in the typed protocol proof: {n}"

run_cmd auditAxioms [``end_to_end, ``saved, ``counted, ``agrees, ``Online.backward_eq,
  ``Online.Transcript.independent, ``RS.Code.correct, ``Commitment.Proof.recover]
