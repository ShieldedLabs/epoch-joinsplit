import Proofs.Transaction.Prf.PlacedFrames
import Proofs.Transaction.Membership.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
open RecoveryJoinSplit PoseidonProof CompiledWitness

def checked? {C} (g : Groups C) : Option (PLift (Checked g)) := do
  if h : (RecoveryBlake2.check g.compression)=true ∧ (RecoveryBlake2.padding g.compression.body)=true ∧
      outputBound g.compression=true ∧ 1664≤64*g.compression.body.usedWords ∧ g.compression.body.checkPinBounds=true ∧
      16≤g.hash.group.invocations ∧ (List.finRange 2).all (fun i =>
        let b := i.val==0
        Reduction.check (g.reduceDef b) (if b then baseModulus else scalarModulus) &&
        decide (1025≤64*(g.reducer b).group.body.usedWords) && (g.reducer b).group.body.checkPinBounds &&
        decide ((if b then 5 else 7)≤(g.reducer b).group.invocations) &&
        decide ((g.reducer b).group.wordBase≠g.hash.group.wordBase))=true ∧
      g.base.group.wordBase≠g.scalar.group.wordBase then
    return ⟨by
      obtain ⟨hash,pad,out,space,bound,count,both,apart⟩ := h
      have each (b : Bool) :
          Reduction.check (g.reduceDef b) (if b then baseModulus else scalarModulus)=true ∧
          1025≤64*(g.reducer b).group.body.usedWords ∧ (g.reducer b).group.body.checkPinBounds=true ∧
          (if b then 5 else 7)≤(g.reducer b).group.invocations ∧ (g.reducer b).group.wordBase≠g.hash.group.wordBase := by
        let i : Fin 2 := if b then 0 else 1
        have bit : (i.val==0)=b := by cases b <;> decide
        have ok := List.all_eq_true.mp both i (List.mem_finRange i)
        simpa only [bit,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
      exact ⟨hash,pad,out,space,bound,count,fun b => (each b).1,fun b => (each b).2.1,
        fun b => (each b).2.2.1,fun b => (each b).2.2.2.1,fun b => (each b).2.2.2.2,apart⟩⟩
  else none

def unrelated {C} (prf : Groups C) (g : ChipGroup) :=
  g.wordBase≠prf.hash.group.wordBase ∧ g.wordBase≠prf.base.group.wordBase ∧ g.wordBase≠prf.scalar.group.wordBase

instance {C} (prf : Groups C) (g : ChipGroup) : Decidable (unrelated prf g) := by unfold unrelated;infer_instance

structure Joint {C} {g : RootGroups} {hash ports constants} (prf : Groups C)
    (path : Path.CertifiedPaths C g hash ports constants) (s : Statement) (t : Transfer) (W : Witness C.numWords) : Prop where
  publicBytes : C.toInstance.PublicHolds (Public.packFor path.size s.encode) W
  membership : Path.Placed C path.placement s t W
  balance : g.balance.body.LocalHolds (g.balance.pinVal W 0)
  amounts : ∀ i : Fin 2, balanceInput (g.balance.pinVal W 0) (1+64*i.val)=(t.inputs i).value ∧
    balanceInput (g.balance.pinVal W 0) (129+64*i.val)=(t.outputs i).value
  net : balanceInput (g.balance.pinVal W 0) 257=s.net
  expansions : Placed prf s t W

/-- The physical word ranges of both authentication paths, balance, and all
personalized key and note expansions coexist for an arbitrary opening. -/
theorem joint {C : ChipCircuit} (root : TransferProof.Members C) {hash ports constants}
    (path : Path.CertifiedPaths C root.groups hash ports constants) {prf : Groups C} (checked : Checked prf)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (apart : unrelated prf root.groups.path ∧ unrelated prf hash ∧ unrelated prf root.groups.balance)
    (bounded : root.groups.balance.body.checkPinBounds) (space : 320≤64*root.groups.balance.body.usedWords)
    (active : 0<root.groups.balance.invocations) {s : Statement} {t : Transfer} (opening : transferRules Orchard.parameters s t) :
    ∃ W : Witness C.numWords, Joint prf path s t W := by
  obtain ⟨old,pub,trees,bal,amounts,net,_,_⟩ := path.build opening
  obtain ⟨W,pub,expansions,unchanged⟩ := install checked path.size words s t old pub
  have keep {g : ChipGroup} (hm : g∈C.groups.toList) {i} (hi : i<g.invocations) (sep : unrelated prf g) :=
    unchanged _ hm _ hi sep.1 sep.2.1 sep.2.2
  have balance := keep root.balance active apart.2.2
  have word (a : Nat) (small : a+63≤320) :
      balanceInput (root.groups.balance.pinVal W 0) a=balanceInput (root.groups.balance.pinVal old 0) a := by
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    rw [balanceInput_bit _ _ _ hi,balanceInput_bit _ _ _ hi]
    exact balance _ (by omega)
  refine ⟨W,pub,trees.transport ?_ ?_,?_,fun i => ⟨(word _ (by omega)).trans (amounts i).1,
    (word _ (by omega)).trans (amounts i).2⟩,(word _ (by decide)).trans net,expansions⟩
  · intro side
    exact keep path.placement.pathMember (by have := path.placement.pathCount;omega) (by rw [path.pathGroup];exact apart.1)
  · intro side j
    exact keep path.placement.hashMember (by dsimp [Path.hashInvocation];have := path.placement.hashCount;omega)
      (by rw [path.hashGroup];exact apart.2.1)
  · intro e
    rw [localEq bounded balance .a,localEq bounded balance .b,localEq bounded balance .c]
    exact bal e

def certify {C : ChipCircuit} (root : TransferProof.Members C) {hash ports constants}
    (path : Path.CertifiedPaths C root.groups hash ports constants) (g : Groups C) :
    Option (PLift (∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords, Joint g path s t W)) := do
  let checks ← checked? g
  if h : checkWords C.numWords C.publicWords C.groups.toList=true ∧
      (unrelated g root.groups.path ∧ unrelated g hash ∧ unrelated g root.groups.balance) ∧
      root.groups.balance.body.checkPinBounds=true ∧ 320≤64*root.groups.balance.body.usedWords ∧ 0<root.groups.balance.invocations then
    return ⟨joint root path checks.down h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
