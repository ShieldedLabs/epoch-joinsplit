import Boundary.EndToEnd

/-!
# RSM2 · Human review for knowledge soundness

Run ./check rs-knowledge once. Put the cursor on a #print line to inspect
its value, or use Go to Definition to read the source.

Read A to decide whether the theorem states the claim you want.
Read B as well to judge whether the extractor is efficient.
Read C to apply the result to a particular implementation.

This guide assumes you trust Lean's kernel, propositional extensionality,
classical choice and quotient soundness. AuditRSKnowledge.lean checks the
dependencies of the theorem and identifies the verifier and extractor.
Privacy, honest success and the probability of a rank-check abort are
separate questions. None is a premise of the knowledge bound.
-/
open Ironwood Ironwood.Security Ironwood.Boundary
open Ironwood.Boundary.Simulator.Flow

/-! ## A · What Lean proves

1. Check the quantifiers. For each certified circuit, checked allocation
and fixed initial chaining value, the same algorithm must work for every
query budget and adversary. There is no setup exception.
-/
#check RSM2.end_to_end
#print RSM2.Guarantee
#print Certified
#print Placement.Checked
#print Digest

/-!
2. Check the experiment. The adversary chooses both byte strings.
Each new compression key gets one uniform answer. The verifier inherits
the log. Repeated calls reuse their answers and still count as calls.
The bounded event is acceptance AND failure to extract. It is not the
probability of extraction failure conditional on acceptance.
-/
#print RSM2.failureProbability
#print Public
#print Proof
#print Key
#print Answer
#print History
#print Game
#print Game.within
#print Security.lookup
#print Game.mean
#print Security.indicator

/-!
3. Check the conclusion against the intended transaction rules. The
transfer must come from the named extractor and open the same public
bytes, including SigHash. Check the hash guards as well as transferRules.
-/
#print RSM2.recovered
#print RecoveryJoinSplit.Statement.decode
#print RecoveryJoinSplit.Statement.encode
#print RecoveryJoinSplit.Orchard.parameters
#print RecoveryJoinSplit.transferRules
#print RecoveryJoinSplit.Sequential.defined

/-!
4. Check which algorithms the claim names. The extractor sees the public
inputs and the completed first-answer log. It has no prover continuation,
fresh oracle access or private witness. The returned value and the work
report come from the same call.
-/
#print RSM2.verify
#print RSM2.extract
#print RSM2.inspect
#print RSM2.withinBudget

/-!
**Stop here for the statement of the mathematical theorem** if you accept
the referenced definitions as your model. Lean checks the folding, list
bounds, log consistency, probability accounting and witness recovery.
You need not rederive them. To check that a definition models the intended
protocol, follow it to its source. This index does not expand every callee.

## B · Is the extractor efficient?

The inventory bounds selected operations. A human must check what each
operation costs and what work occurs between them. In particular, pricing
64 column decodes as 64 field operations would be wrong.

1. Check the index construction, forward transcript replay and reverse
tree probes. Include the cost of materializing the partial words.
-/
#print Index.build
#print Index.add
#print Inventory.Forward.read
#print Inventory.Forward.measure
#print Inventory.recover
#print Index.trees
#print Index.Plan.measure

/-!
2. Check that the terminal request can be implemented by a 32-variable
linear solve. Then price support selection, scalar decoding and conversion
back to the additive basis at each batch size in withinBudget. The list
bound enters the proof. The algorithm does not enumerate the parent list.
Include witness restoration and the final transfer conversion.
-/
#print Inventory.Square.request
#print Inventory.Square.solve
#print Inventory.backward
#print Inventory.stage
#print Coding.Decode.batch
#print Outer.RS.Code.read
#print Coding.Decode.prepare
#print Outer.RS.Code.restore
#print Outer.RS.Additive.code
#print Outer.RS.Additive.element
#print Composition.Layout.restore
#print Inventory.finish

/-!
## C · Does the implementation match?

Compare the circuit certificate, placement, initial chaining value, byte
parser, challenge order, stage parameters and exact consumption check.
The theorem is about this Lean verifier in a random compression experiment.
An implementation using a concrete hash requires a separate justification.
-/
#print Recovery.Certificate
#print Placement.check
#print Placement.Checked.layout
#print Verifier.Recovery.parse
#print Front.game
#print Front.begin
#print Online.Setup.standard
#print Outer.RS.initial
#print Outer.RS.middle
#print Outer.Third.schedule
#print Outer.Third.shape
#print Pipe.run
#print Pipe.first
#print Pipe.second
#print Pipe.final
#print Tail.consume
