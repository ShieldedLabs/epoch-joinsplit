import Checks
import Privacy.RSReduction

/-! # What a reviewer needs to check for ideal RSM2 privacy

Run ./check rs-privacy and follow the names below with Go to Definition.
The simulator receives the public circuit input and no witness. Compare
the two experiments before conditioning on success. In both, the public
tape can reject and the observer can query the ideal Merkle oracles. -/
open Ironwood.Boundary Ironwood.Privacy Ironwood.Privacy.RS Ironwood.Privacy.RS.Concrete

#check RSM2.privacy
#print PublicTape
#print PublicTape.real
#print PublicTape.simulate
#print PublicTape.publish
#print Trees.Limited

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
#print Blocks.Reduced

run_cmd auditAxioms [
  ``Placement.Checked.rsInstall, ``Placement.Checked.rsMasked,
  ``Tape.line, ``Tape.between, ``Plan.privacy, ``Plan.false_accept,
  ``Plan.private_release, ``RSM2.privacy, ``Blocks.fill, ``Concrete.Certificate.replay,
  ``Concrete.Reduction.pass, ``PublicTape.publish_reduced]
