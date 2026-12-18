import Checks
import Review.Circuit
import Review.Protocol.Load

#check Review.loadCircuit
#check Review.Protocol.Recovery.loadSession
#print Review.Key.Satisfies
#print Review.Protocol.Recovery.Complete
#print Review.Protocol.Recovery.ZeroKnowledge
run_cmd auditAxioms [``Review.circuit_iff, ``Review.Protocol.Recovery.loadSession]
