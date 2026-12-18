import Checks
import Review.Proof.Circuit
import Review.Protocol.Load
import Boundary.InnerSoundness
import Ironwood.Outer.ReedSolomon
import Boundary.Compression.Implementation

/-! # Lean review of Recovery JoinSplit

## 1. Circuit correctness
The generic R1CS, specification and witness bridge are in Review/Circuit.lean.
The same key and decoder must work in both directions. -/
#print Review.R1CS.Satisfies
#check Review.opens_iff
#check Review.loadCircuit
example : IO Review.CheckedCircuit := Review.loadCircuit
#print Review.CheckedCircuit
example (c : Review.CheckedCircuit) :
    ∀ x w, c.key.Satisfies (Review.publicInput x) w → Ironwood.Security.Opens x (c.decode w) :=
  c.sound

example (c : Review.CheckedCircuit) :
    ∀ x t, Ironwood.Security.Opens x t →
      ∃ w, c.key.Satisfies (Review.publicInput x) w ∧ c.decode w = t :=
  c.complete

/-! ## 2. Inner reduction
The inner experiment fixes the assignment before the adversary runs. -/
#print Review.inner
#check Ironwood.Boundary.RecoveryInner.sound

/-! ## 3. Outer Reed–Solomon argument
This component accounts for the folds and the terminal opening. -/
#print Ironwood.Boundary.verifyStages
#check Ironwood.Outer.RS.knowledge

/-! ## 4. Composed protocol in the typed random oracle model
The verifier binds the inner equation to the outer opening. The three
guarantees share one checked circuit. -/
#print Ironwood.Boundary.Reference.bridge
#print Review.equation
#print Review.check
#check Review.Protocol.Recovery.loadSession
#print Review.Protocol.Recovery.Knowledge
#print Review.Protocol.Recovery.Complete
#print Review.Protocol.Recovery.ZeroKnowledge

/-! ## 5. Serialized proof bytes under ideal compression
This result covers knowledge extraction. AuditRust.lean checks the
translated verifier separately with its circuit pairing assumptions. -/
#check Ironwood.Boundary.Compression.knowledge

run_cmd auditAxioms [``Review.opens_iff, ``Review.Key.r1cs_iff, ``Review.circuit_sound, ``Review.circuit_complete,
  ``Review.circuit_iff, ``Review.loadCircuit, ``Ironwood.Boundary.RecoveryInner.sound,
  ``Ironwood.Outer.RS.knowledge, ``Review.Protocol.Recovery.loadSession,
  ``Ironwood.Boundary.Compression.knowledge]
