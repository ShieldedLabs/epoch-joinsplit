import Spec.RecoveryJoinSplit
import Proofs.Transaction.Assembly.HashWitness

namespace RecoveryJoinSplit.Sequential
open Ironwood.R1CS Ironwood.R1CS.Circuit.JoinSplit
open PositionalPorts PositionalPorts.TransferHash
attribute [local irreducible] Orchard.parameters keys expandSeed

private theorem chain_value (p : RecoveryJoinSplit.Parameters) (xs : List (List Bool)) (a z : Point)
    (ok : chain p a xs=some z) :
    xs.foldl (fun acc x => (acc.add (p.sinsemilla (chunkDigit x))).add acc) a=z := by
  induction xs generalizing a with
  | nil => exact Option.some.inj ok
  | cons x xs ih =>
    rw [chain] at ok
    split at ok
    · exact ih _ ok
    · contradiction

/-- The guarded total implementation agrees with the partial sequential
definition whenever the latter returns a value. -/
theorem hash_value (p : RecoveryJoinSplit.Parameters) (a : Point) (msg : List Bool) :
    (hash p a msg).isSome ↔ hash p a msg=some (sinsemillaHash p a msg) := by
  constructor
  · intro h
    obtain ⟨z,ok⟩ := Option.isSome_iff_exists.mp h
    rw [ok,sinsemillaHash,chain_value p _ a z ok]
  · intro h
    rw [h];rfl

def passesSequential (s : Statement) (t : Transfer) : Bool :=
  TransferHash.all.all fun q =>
    (hash Orchard.parameters (Shape q).initial (preimage s t q)).isSome

theorem sequential_iff (s : Statement) (t : Transfer) :
    passesSequential s t ↔ defined Orchard.parameters s t := by
  let test := fun q => (hash Orchard.parameters (Shape q).initial (preimage s t q)).isSome=true
  change _ ↔ test .key ∧ ∀ i, test (.input i) ∧ test (.output i)
  rw [passesSequential,List.all_eq_true]
  constructor
  · intro h
    refine ⟨h .key (by simp [TransferHash.all]),fun i => ⟨h (.input i) ?_,h (.output i) ?_⟩⟩ <;>
      fin_cases i <;> decide
  · rintro ⟨key,notes⟩ q _
    cases q with
    | key => exact key
    | input i => exact (notes i).1
    | output i => exact (notes i).2

end RecoveryJoinSplit.Sequential
