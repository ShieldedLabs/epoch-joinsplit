import Checks
import Review.Proof.Circuit
import Review.Protocol.Load

-- Both directions use the decoder and the matrices returned together.
example : IO Review.CheckedCircuit := Review.loadCircuit
#print Review.CheckedCircuit
example (c : Review.CheckedCircuit) :
    ∀ x w, c.key.Satisfies (Review.publicInput x) w → Ironwood.Security.Opens x (c.decode w) :=
  c.sound

example (c : Review.CheckedCircuit) :
    ∀ x t, Ironwood.Security.Opens x t →
      ∃ w, c.key.Satisfies (Review.publicInput x) w ∧ c.decode w = t :=
  c.complete

#check Review.Protocol.Recovery.loadSession
#print Review.R1CS.Satisfies
#print Review.Protocol.Recovery.Complete
#print Review.Protocol.Recovery.ZeroKnowledge
run_cmd auditAxioms [``Review.Key.r1cs_iff, ``Review.circuit_sound, ``Review.circuit_complete,
  ``Review.circuit_iff, ``Review.loadCircuit, ``Review.Protocol.Recovery.loadSession]
