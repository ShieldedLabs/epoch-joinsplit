import Proofs.Transaction.Keys.Export
import Proofs.Curve.VariableBase.Caller

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
open PositionalPorts PoseidonProof RecoveryJoinSplit

def fromWitness {n : Nat} (g : RootGroups) (W : Witness n) :=
  keys Orchard.parameters (spendingKey (g.keys.pinVal W 0))

/-- The nullifier key and the scope-selected viewing key consumed at either
input derive from the single spending key in the packed assignment. -/
structure InputKeys (k : Keys) (w : Nat → Bool) : Prop where
  valid : k.valid
  nk : natAt w 1 = k.nk.val
  ivk : VariableBase.viewingKey w = (if w 766 then k.internalIvk else k.externalIvk).val

theorem inputKeys {C : ChipCircuit} {g : RootGroups} {ix : Copies}
    (flows : verifyRootFlows C ix g) (result : Result C g) {pub W} (sat : C.Satisfies pub W)
    (placed : checkFramePlacement C.numPackets 0 C.groups.toList) (j : Fin 2) :
    InputKeys (fromWitness g W) (g.input.pinVal W j.val) := by
  have key := result sat placed
  let k := fromWitness g W
  let w := g.input.pinVal W j.val
  have word (f : Fin 3) (x : Base)
      (src : natAt (g.keys.pinVal W 0) (if f.val=0 then g.pins.nk else if f.val=1 then g.pins.externalIvk else g.pins.internalIvk) = x.val) :
      natAt w (1+255*f.val) = x.val := by
    apply readsOfBits
    intro i hi
    have h := verifiedFlow_sound flows sat (.key j f) (k := i) hi
    exact h.symm.trans (PointFrame.readBit (a := x) src hi)
  refine ⟨key.valid,word 0 k.nk key.nk,?_⟩
  change (if w 766 then natAt w 511 else natAt w 256) = (if w 766 then k.internalIvk else k.externalIvk).val
  split
  · exact word 2 k.internalIvk key.internalIvk
  · exact word 1 k.externalIvk key.externalIvk

end Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
