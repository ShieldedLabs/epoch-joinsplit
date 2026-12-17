import Checks
import Privacy.RSReduction
import Privacy.RSEndToEnd

/-! # What a reviewer needs to check for ideal RSM2 privacy

Run ./check rs-privacy and follow the names below with Go to Definition.
The simulator receives the public circuit input and no witness. Compare
the two experiments before conditioning on success. In both, the public
tape can reject and the observer can query the ideal Merkle oracles. -/
open Ironwood.Boundary Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete

-- First review the single equation needed for any layout. Recovery
-- establishes it from a satisfying assignment and checked placement.
#check PublicTape.joint
#print PublicTape.claim
#check PublicTape.correct
#check RSM2.privacy
#print PublicTape
#print PublicTape.real
#print PublicTape.simulate
#print PublicTape.publish
#print Trees.Limited

-- The inner proof runs the composed reduction. The outer tree simulator
-- uses Drift's Merkle hiding theorem directly on the three-tree schedule.
#print Ironwood.Composition.InnerTape.proof
#print Trees.Forest.chain
#print Trees.Forest.simulate
#print Drift.Core.Merkle.MerkleChain.toSim

/-! What is exposed? Check the three sets of opened leaves and every
field in the view, including the derived terminal values. The mask map
here is also the one checked against the circuit placement. -/
#print Plan.view
#print disclose
#print observe
#print Plan.tape
#print scatter
#print Plan.pass
#print Plan.covered
#print Tape.Protected

/-! When can a proof be released? The randomized trial checks a proposed
solution after fixing the tape. For the fast deterministic route, inspect
Certificate and Blocks.Reduced. Showing the Rust matrices satisfy those
identities remains a separate obligation. Neither route bounds aborts. -/
#print Plan.release
#print Plan.trial
#check Plan.false_accept
#check PublicTape.publish_reduced
#print Concrete.Reduction
#print Concrete.Certificate
#print Blocks
#print Blocks.Directions
#print Blocks.Directions.residual
#check Blocks.Directions.entry
#print Blocks.Reduced

-- Keep this audit independent of the multi-stage Fiat–Shamir compiler.
run_cmd do
  for n in (← Lean.getEnv).header.moduleNames do
    if (`Drift.LinearZK).isPrefixOf n then
      throwError "Unexpected compiler dependency in the ideal privacy proof: {n}"

run_cmd auditAxioms [
  ``Placement.Checked.rsInstall, ``Placement.Checked.rsMasked,
  ``Tape.line, ``Tape.between, ``Plan.privacy, ``Plan.false_accept,
  ``Plan.private_release, ``PublicTape.joint, ``RSM2.privacy,
  ``Blocks.Directions.entry, ``Blocks.fill, ``Concrete.Certificate.replay,
  ``Concrete.Reduction.pass, ``PublicTape.publish_reduced]
