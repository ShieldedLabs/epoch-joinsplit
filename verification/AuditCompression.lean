import Checks
import Boundary.Compression.Implementation

open Ironwood Ironwood.Boundary Ironwood.Security
open Ironwood.Boundary.RSM3.Compression

#check RSM3.Compression.knowledge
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
#print RSM3.Reference.extract
#print failure
#print Refines
#check transfer

run_cmd auditAxioms [``RSM3.Compression.knowledge, ``RSM3.Compression.limits, ``RSM3.Compression.extracts_iff, ``RSM3.Compression.transfer]
