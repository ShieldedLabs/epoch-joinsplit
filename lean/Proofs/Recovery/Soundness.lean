import Proofs.Recovery.Certificate
import Proofs.Hash.Sinsemilla.DomainEquivalence

/-!
# From an R1CS witness to a Recovery JoinSplit opening

The checker constructs `Certificate C` for the compiled circuit once.
For any public bytes and witness values, the only runtime premise is
`Instance.Satisfies` from Model.lean. The decoder is a concrete function.
-/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit
open RecoveryJoinSplit

/-- Read the private transfer directly from the R1CS assignment. The
statement is not an input to this function. -/
def transferOfWitness {C : ChipCircuit} (cert : Certificate C)
    (W : Witness C.numWords) : Transfer :=
  TransferProof.transfer cert.root.groups W

/-- Decode the statement from the public bytes and read the private transfer
from the witness at the certified locations. -/
def extract {C : ChipCircuit} (cert : Certificate C) (bytes : HashBased.Bytes 200)
    (W : Witness C.numWords) : Option (Statement × Transfer) :=
  TransferProof.decode cert.root.groups bytes W

/-- Any satisfying assignment yields an opening under the fixed Orchard
parameters. Re-encoding recovers every public byte, including SigHash. -/
theorem sound {C : ChipCircuit} (cert : Certificate C)
    (bytes : HashBased.Bytes 200) (W : Witness C.numWords)
    (sat : C.toInstance.Satisfies (Public.packFor cert.publicSize bytes) W) :
    ∃ (s : Statement) (t : Transfer),
      extract cert bytes W = some (s, t) ∧
      s.encode = bytes ∧
      RecoveryJoinSplit.opens Orchard.parameters s t := by
  obtain ⟨s, t, decoded, encoded, rules, domains⟩ := Tuned.guarded cert.root bytes W sat
  refine ⟨s, t, decoded, encoded, rules, (Sequential.sequential_iff ..).mp ?_⟩
  exact List.all_eq_true.mpr (fun q _ => domains q)

/-- A satisfying R1CS assignment gives a witness for the same statement
under the fixed Orchard parameters. -/
theorem transferOfWitness_opens {C : ChipCircuit} (cert : Certificate C)
    (s : Statement) (W : Witness C.numWords)
    (sat : C.toInstance.Satisfies (Public.packFor cert.publicSize s.encode) W) :
    RecoveryJoinSplit.opens Orchard.parameters s (transferOfWitness cert W) := by
  obtain ⟨s', t, decoded, _, opening⟩ := sound cert s.encode W sat
  rw [extract, TransferProof.decode, Statement.decode_encode] at decoded
  have same : (s, transferOfWitness cert W) = (s', t) := Option.some.inj decoded
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact opening

/-- Forget the extracted transfer when only validity is needed. -/
theorem valid_of_satisfies {C : ChipCircuit} (cert : Certificate C)
    (s : Statement) (W : Witness C.numWords)
    (sat : C.toInstance.Satisfies (Public.packFor cert.publicSize s.encode) W) :
    RecoveryJoinSplit.valid Orchard.parameters s :=
  ⟨transferOfWitness cert W, transferOfWitness_opens cert s W sat⟩

/-- The same result for the packed word implementation of copy constraints. -/
theorem packedSound {C : ChipCircuit} (cert : Certificate C)
    (bytes : HashBased.Bytes 200) (W : Witness C.numWords)
    (sat : PackedPorts.Holds C (Public.packFor cert.publicSize bytes) W) :
    ∃ (s : Statement) (t : Transfer),
      extract cert bytes W = some (s, t) ∧
      s.encode = bytes ∧
      RecoveryJoinSplit.opens Orchard.parameters s t :=
  sound cert bytes W
    ((PackedPorts.holds_iff cert.root.placement.packets cert.root.placement.ports _ _).mp sat)

end Ironwood.Recovery
