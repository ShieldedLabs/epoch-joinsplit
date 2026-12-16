import Proofs.Hash.Poseidon.Round.Final
import Proofs.Transaction.Assembly.OpeningTransport

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryJoinSplit TransferInputs TransferPrf RecoveryBlake2

def nullifierInputs (t : Transfer) (side : Fin 2) : F×F :=
  ((keys Orchard.parameters t.spendingKey).nk,(t.inputs side).rho)

def RoundBatch.Extension {C s} (b : RoundBatch C s) {g : RootGroups} {hash ports constants}
    (path : Path.CertifiedPaths C g hash ports constants) (prf : Groups C) (note : ChipGroup) (nd kd : ChipDef)
    (cm : Nat) (l : KeyParent.Layout) (ix : PortIndex) (slots : Copies) (idx : PortIndex) :=
  ∀ {st t old}, transferRules Orchard.parameters st t → OpeningWitness path prf note nd kd cm l ix slots idx st t old →
    ∃ W, OpeningWitness path prf note nd kd cm l ix slots idx st t W ∧
      b.Installed (nullifierInputs t) W ∧ b.Keep old W

def RoundBatch.ontoOpening? {C : ChipCircuit} {s} (b : RoundBatch C s) (m : Members C) {hash ports constants}
    {path : Path.CertifiedPaths C m.groups hash ports constants} {prf} {note : GroupMember C}
    {nd kd cm l ix slots idx} (move : OpeningMotion path prf note.group nd kd cm l ix slots idx) :
    Option (PLift (b.Extension path prf note.group nd kd cm l ix slots idx)) := do
  if checks : CompiledWitness.checkWords C.numWords C.publicWords C.groups.toList ∧
      roundOrder.all (fun j => (openingGroups path prf note.group).all (fun h => (b.frame j).site.group.wordBase != h.wordBase))=true then
    return ⟨by
      intro st t old valid prior
      obtain ⟨W,pu,installed,keep⟩ := b.install (nullifierInputs t) old prior.1.rest.publicBytes checks.1
      have still (h : ChipGroup) (hm : h∈openingGroups path prf note.group) : Preserved old W h := by
        have member := TransferInputs.openingMember m path prf note hm
        intro i active
        apply keep h member i active
        intro j eqn
        exact (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp checks.2 j (roundCoverage j)) h hm))
          (congrArg Prod.fst eqn)
      exact ⟨W,move valid prior pu still,installed,keep⟩⟩
  else none

theorem RoundBatch.Extension.fromOpening {C s} {b : RoundBatch C s} {g : RootGroups} {hash ports constants}
    {path : Path.CertifiedPaths C g hash ports constants} {prf note nd kd cm l ix slots idx}
    (lift : b.Extension path prf note nd kd cm l ix slots idx)
    (base : ∀ {st t}, transferRules Orchard.parameters st t → ∃ W, OpeningWitness path prf note nd kd cm l ix slots idx st t W)
    {st t} (op : transferRules Orchard.parameters st t) : ∃ W, OpeningWitness path prf note nd kd cm l ix slots idx st t W ∧
      b.Installed (nullifierInputs t) W := by
  obtain ⟨old,opening⟩ := base op
  obtain ⟨W,now,rounds,_⟩ := lift op opening
  exact ⟨W,now,rounds⟩

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
