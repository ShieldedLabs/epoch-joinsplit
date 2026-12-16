import Proofs.Curve.Addition.Ports

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open ParameterCheck Function
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PallasGroup
open RecoveryBlake2
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters

def Message.initial (m : Message) : Point := if m.domain.val=0 then RecoveryJoinSplit.Orchard.parameters.qIvk
  else RecoveryJoinSplit.Orchard.parameters.qNote
def Message.digit (m : Message) (w : Nat → Bool) (j : Nat) :=
  RecoveryJoinSplit.chunkDigit (((m.bits w).drop (10*j)).take 10)
def entryPoint (n : Nat) (d : Fin 1024) := double^[n] (RecoveryJoinSplit.Orchard.parameters.sinsemilla d)
def Message.startPoint (m : Message) (w : Nat → Bool) :=
  (double^[m.count] m.initial).add (entryPoint (m.count-1) (m.digit w 0))

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
