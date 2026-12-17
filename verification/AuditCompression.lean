import Checks
import Boundary.Compression.Implementation

open Ironwood Ironwood.Boundary Ironwood.Security
open Ironwood.Boundary.Compression

#check Compression.knowledge
#check extracts_iff
#check limits
#print Security.Key
#print Security.Answer
#print Security.Game.mean
#print Security.Knowledge
#print Security.knowledgeError
#print Security.verifierCalls
#print Security.Opens
#print verifier
#print Verifier.Recovery.parse
#print Simulator.Flow.Tail.raw
#print Simulator.Flow.Front.game
#print Simulator.Flow.Pipe.run
#print extractor
#print Reference.extract
#print failure
#print Refines
#check transfer

run_cmd auditAxioms [``Compression.knowledge, ``Compression.limits, ``Compression.extracts_iff, ``Compression.transfer]
