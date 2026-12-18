import Checks
import Review.ProofSystem
import Boundary.InnerSoundness
import Ironwood.Outer.ReedSolomon
import Boundary.Compression.Implementation

/-! # Lean review of Recovery JoinSplit

## 1. Circuit correctness
Review/Circuit.lean states the contract and selects the Recovery file.
Check that the loader returns exactly the matrices from the certified layout. -/
#print Review.R1CS.Satisfies
#print Review.IronwoodJoinSplit.AuxiliaryInput
#print Review.IronwoodJoinSplit.Satisfies
#check Review.IronwoodJoinSplit.satisfies_iff
#print Review.CheckedCircuit
#print Review.loadRecovery
#print Review.Key.r1cs
#print Review.RecoveryBridge
#print Review.loadCircuit

-- The exporter and the standalone checker use the same file.
example : Review.loadRecovery =
    checkedDimensions Ironwood.R1CS.Circuit.JoinSplit.recoveryPath := rfl

-- The key and its proof must come from that very certificate.
example : Review.loadCircuit = (do
    let ⟨_, cert⟩ ← Review.loadRecovery
    let bridge : Review.RecoveryBridge cert := Review.checkedCircuit cert
    return ⟨(Review.key cert.dimensions).r1cs, bridge⟩) := rfl

-- Specialize the bridge to the actual key and decoder. No bridge is assumed.
section
open Review Ironwood.Boundary
variable {C : Ironwood.R1CS.ChipCircuit} (cert : Certified C)

example : ∀ x w, (key cert.dimensions).r1cs.Satisfies (publicInput x) w →
    IronwoodJoinSplit.Satisfies x (decode cert w) :=
  (checkedCircuit cert).sound

example : ∀ x t, IronwoodJoinSplit.Satisfies x t →
    ∃ w, (key cert.dimensions).r1cs.Satisfies (publicInput x) w ∧ decode cert w = t :=
  (checkedCircuit cert).complete

end

/-! ## 2. Inner reduction
The inner experiment fixes the assignment before the adversary runs. -/
#print Review.inner
#check Ironwood.Boundary.RecoveryInner.sound

/-! ## 3. Outer Reed–Solomon argument
This component accounts for the folds and the terminal opening. -/
#print Ironwood.Boundary.verifyStages
#check Ironwood.Outer.RS.knowledge

/-! ## 4. Composed protocol in the typed random oracle model
Review/ProofSystem.lean gives the prover, verifier, extractor and session
guarantees for the R1CS from part 1. The verifier binds the inner equation
to the outer opening. -/
#print Ironwood.Boundary.Reference.bridge
#print Review.equation
#print Review.check
#print Review.Protocol.Recovery.Session
#print Review.Protocol.Recovery.Session.r1cs
#print Review.Protocol.Recovery.Session.prove
#print Review.Protocol.Recovery.Session.verify
#print Review.Protocol.Recovery.Session.extract
#print Review.Protocol.Recovery.Session.HonestAcceptance
#print Review.Protocol.Recovery.Session.WitnessKnowledge
#print Review.FailureBound
#print Ironwood.Composition.ceiling
#check Review.Protocol.Recovery.loadSession
#print Review.Protocol.Recovery.Knowledge
#print Review.Protocol.Recovery.Complete
#print Review.Protocol.Recovery.ZeroKnowledge

/-! ## 5. Serialized proof bytes under ideal compression
This result covers knowledge extraction. AuditRust.lean checks the
translated verifier separately with its circuit pairing assumptions. -/
#check Ironwood.Boundary.Compression.knowledge

run_cmd auditAxioms [``Review.IronwoodJoinSplit.satisfies_iff, ``Review.Key.r1cs_iff, ``Review.circuit_sound, ``Review.circuit_complete,
  ``Review.circuit_iff, ``Review.loadCircuit, ``Ironwood.Boundary.RecoveryInner.sound,
  ``Review.Protocol.Recovery.Session.honestAcceptance, ``Review.Protocol.Recovery.Session.witnessKnowledge,
  ``Ironwood.Outer.RS.knowledge, ``Review.Protocol.Recovery.loadSession,
  ``Ironwood.Boundary.Compression.knowledge]
