import Proofs.Transaction.Notes.CallCopies

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof TransferPrf CompiledWitness RecoveryBlake2

abbrev OpeningWitness {C : ChipCircuit} {g : RootGroups} {hash ports constants}
    (path : Path.CertifiedPaths C g hash ports constants) (prf : Groups C) (note : ChipGroup)
    (nd kd : ChipDef) (cm : Nat) (l : KeyParent.Layout) (ix : PortIndex) (slots : Copies) (idx : PortIndex)
    (s : Statement) (t : Transfer) (W : Witness C.numWords) : Prop :=
  KeyParent.Combined path prf note g.keys nd kd cm l ix s t W ∧ Placed g s t W ∧ Parents g t W ∧
    TransferProof.decode g s.encode W=some (s,t) ∧ RootCopies g slots W ∧ NoteCallCopies g note nd idx W

def openingGroups {C : ChipCircuit} {g : RootGroups} {hash ports constants}
    (path : Path.CertifiedPaths C g hash ports constants) (prf : Groups C) (note : ChipGroup) :=
  g.root :: g.input :: g.output :: KeyParent.carriers path prf note g.keys

theorem openingMember {C : ChipCircuit} (m : Members C) {hash ports constants}
    (path : Path.CertifiedPaths C m.groups hash ports constants) (prf : Groups C) (note : GroupMember C)
    {g} (h : g∈openingGroups path prf note.group) : g∈C.groups.toList := by
  simp only [openingGroups,KeyParent.carriers,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst_vars
  exacts [m.root,m.inputMember,m.outputMember,path.placement.pathMember,path.placement.hashMember,m.balance,
    prf.hash.member,prf.base.member,prf.scalar.member,note.member,m.keyMember]


def OpeningMotion {C : ChipCircuit} {g : RootGroups} {hash ports constants}
    (path : Path.CertifiedPaths C g hash ports constants) (prf : Groups C) (note : ChipGroup)
    (nd kd : ChipDef) (cm : Nat) (l : KeyParent.Layout) (ix : PortIndex) (slots : Copies) (idx : PortIndex) : Prop :=
  ∀ {s t W U}, transferRules Orchard.parameters s t → OpeningWitness path prf note nd kd cm l ix slots idx s t W →
    C.toInstance.PublicHolds (Public.packFor path.size s.encode) U →
    (∀ h∈openingGroups path prf note, Preserved W U h) → OpeningWitness path prf note nd kd cm l ix slots idx s t U

theorem Placed.transport {C : ChipCircuit} {g : RootGroups} {s t} {W U : Witness C.numWords}
    (prior : Placed g s t W) (layout : Layout C g) (root : Preserved W U g.root)
    (input : Preserved W U g.input) (output : Preserved W U g.output) : Placed g s t U := by
  have same := root 0 layout.rootCount
  refine ⟨?_,fun i k hk => (same _ (BusWriter.address layout.rootBounds i hk)).trans (prior.rootFields i k hk),
    fun j i k hk => (input j.val (j.isLt.trans_le layout.inputCount) _ (BusWriter.address layout.inputBounds i hk)).trans
      (prior.inputs j i k hk),
    fun j i k hk => (output j.val (j.isLt.trans_le layout.outputCount) _ (BusWriter.address layout.outputBounds i hk)).trans
      (prior.outputs j i k hk)⟩
  intro e
  rw [localEq layout.rootPins same .a,localEq layout.rootPins same .b,localEq layout.rootPins same .c]
  exact prior.rootHolds e

/-- Moving the existing opening to an extended packed assignment preserves
its local gates, the transaction decoder and all previously checked copy lanes. -/
def openingMotion? {C : ChipCircuit} (m : Members C) {hash ports constants}
    (path : Path.CertifiedPaths C m.groups hash ports constants) (prf : Groups C) (note : GroupMember C)
    (nd kd : ChipDef) (cm : Nat) (l : KeyParent.Layout) (ix : PortIndex)
    (abi : rootABI m.groups kd) (slots : Copies) (flows : verifyRootFlows C slots m.groups)
    (published : checkPublished C slots m.groups) (idx : PortIndex) (noteCopies : copyChecks C m.groups note.group nd idx) :
    Option (PLift (OpeningMotion path prf note.group nd kd cm l ix slots idx)) := do
  let g := m.groups
  let checked ← checkedLayout m path prf note
  let motion ← KeyParent.motion? path prf note.group g.keys nd kd cm l ix
  if h : g.input.body.checkPinBounds ∧ g.output.body.checkPinBounds ∧
      7226≤64*g.input.body.usedWords+1 ∧ 6395≤64*g.output.body.usedWords+1 then
    return ⟨by
      intro s t W U valid prior pub preserved
      obtain ⟨frames,raw,parents,_⟩ := prior
      have keepRoot := preserved g.root (by simp [openingGroups,g])
      have keepInput := preserved g.input (by simp [openingGroups,g])
      have keepOutput := preserved g.output (by simp [openingGroups,g])
      have rest := motion.down frames pub (fun a ha => preserved a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))))
      have values := raw.transport checked.down.1 keepRoot keepInput keepOutput
      exact ⟨rest,values,parents.transport checked.down.1 h.1 h.2.1 h.2.2.1 h.2.2.2 keepInput keepOutput,
        roundtrip rest values valid,rootCopies rest values valid abi slots flows published,
        callCopies rest values valid idx noteCopies⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
