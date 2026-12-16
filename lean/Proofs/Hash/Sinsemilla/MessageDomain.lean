import Spec.RecoveryJoinSplit
import Proofs.Hash.Sinsemilla.Positional.Domain
import Proofs.Transaction.Notes.Prf

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open ParameterCheck RecoveryJoinSplit
open HashBased (le)
open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩

inductive TransferHash
  | key
  | input (j : Fin 2)
  | output (j : Fin 2)
  deriving DecidableEq

deriving instance DecidableEq for Message

namespace TransferHash

def all : List TransferHash := [.key,.input 0,.output 0,.input 1,.output 1]

def index : TransferHash → Nat
  | .key => 0
  | .input j => 2 * j.val
  | .output j => 2 * j.val + 1

/-- Output pin for the key hash and the four note hashes. -/
def resultPin : TransferHash → Nat
  | .key => 4352
  | .input _ | .output _ => 2624

def site (ak nk psi : Nat) : TransferHash → Message
  | .key => .keys ak nk
  | .input _ | .output _ => .note psi

def keyMessage (k : Keys) := bits k.authorizationPoint.extract.val 255 ++ bits k.nk.val 255

def noteMessage (o : Opening) (pk : Point) (rho : Base) : List Bool :=
  let fields := NoteInput.fields o.gd pk o.value
  let psi := baseFromNat (expandSeed o.seed 0x09 (le 32 rho.val).toArray)
  bits (littleNat fields.toArray) 576 ++ bits rho.val 255 ++ bits psi.val 255

/-- Both sequential additions must be defined for every Sinsemilla digit. -/
def Legal (m : Message) (msg : List Bool) : Prop :=
  (Sequential.hash Orchard.parameters m.initial msg).isSome

/-- Operand spans in the compiled key and note callers. -/
abbrev Shape (q : TransferHash) := site 1024 2561 1601 q

def noteLegal (o : Opening) (pk : Point) (rho : Base) :=
  Legal (.note 1601) (noteMessage o pk rho)

def keyLegal (k : Keys) := Legal (.keys 1024 2561) (keyMessage k)

end TransferHash
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
