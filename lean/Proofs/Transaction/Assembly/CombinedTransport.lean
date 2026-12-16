import Proofs.Transaction.Assembly.Keys

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyParent
open RecoveryJoinSplit PoseidonProof TransferPrf CompiledWitness

/-- An assignment can install further groups while retaining all established
key, note, PRF, balance and path conclusions. The copy equations are reused
from static certificates on these same eight groups. -/
def carriers {C} {g : RootGroups} {hash ports constants} (path : Path.CertifiedPaths C g hash ports constants)
    (prf : Groups C) (note key : ChipGroup) : List ChipGroup :=
  [path.placement.path,path.placement.hash,g.balance,prf.hash.group,prf.base.group,prf.scalar.group,note,key]

def Motion {C} {g : RootGroups} {hash ports constants} (path : Path.CertifiedPaths C g hash ports constants)
    (prf : Groups C) (note key : ChipGroup) (nd kd : ChipDef) (cm : Nat) (l : Layout) (ix : RecoveryBlake2.PortIndex) :=
  ∀ {s t W U}, Combined path prf note key nd kd cm l ix s t W →
    C.toInstance.PublicHolds (Public.packFor path.size s.encode) U →
    (∀ h∈carriers path prf note key, Preserved W U h) → Combined path prf note key nd kd cm l ix s t U

/-- The six groups carrying the tree, public balance and PRF computations. -/
def baseCarriers {C} {g : RootGroups} {hash ports constants} (path : Path.CertifiedPaths C g hash ports constants)
    (prf : Groups C) : List ChipGroup :=
  [path.placement.path,path.placement.hash,g.balance,prf.hash.group,prf.base.group,prf.scalar.group]

def MoveParents {C} {g : RootGroups} {hash ports constants} (path : Path.CertifiedPaths C g hash ports constants)
    (prf : Groups C) (note key : ChipGroup) (nd kd : ChipDef) (cm : Nat) (l : Layout) (ix : RecoveryBlake2.PortIndex) :=
  ∀ {s t W U}, Combined path prf note key nd kd cm l ix s t W →
    C.toInstance.PublicHolds (Public.packFor path.size s.encode) U →
    (∀ h∈baseCarriers path prf, Preserved W U h) → NoteParent.Placed note nd cm s t U →
    Placed key l kd s t U → Combined path prf note key nd kd cm l ix s t U

private theorem localTransport {g : ChipGroup} {i : Nat} {n} {W U : Witness n}
    (sat : g.body.LocalHolds (g.pinVal W i)) (bounds : g.body.checkPinBounds)
    (same : Same g.body (g.pinVal U i) (g.pinVal W i)) : g.body.LocalHolds (g.pinVal U i) := by
  intro e
  rw [localEq bounds same .a,localEq bounds same .b,localEq bounds same .c]
  exact sat e

def motions? {C} {g : RootGroups} {hash ports constants} (path : Path.CertifiedPaths C g hash ports constants)
    (prf : Groups C) (note key : ChipGroup) (nd kd : ChipDef) (cm : Nat) (l : Layout) (ix : RecoveryBlake2.PortIndex) :
    Option (PLift (Motion path prf note key nd kd cm l ix ∧ MoveParents path prf note key nd kd cm l ix)) := do
  let nc ← NoteParent.check? {nd with body:=note.body} cm
  let kc ← check? {kd with body:=key.body} l
  let pc ← TransferPrf.checked? prf
  if ok : (0<key.invocations ∧ key.body.checkPinBounds=true) ∧ (4≤note.invocations ∧ note.body.checkPinBounds=true) ∧
      (0<g.balance.invocations ∧ 320≤64*g.balance.body.usedWords ∧ g.balance.body.checkPinBounds=true) ∧
      (List.finRange 4).all (fun j =>
        ([false,true].all fun b => let (c,r) := NoteParent.sites prf note cm j b
          c.checkCalls C ix && r.check c C ix && Reduction.resultCheck r C ix) &&
        (let (c,r) := sites prf key j
         c.checkCalls C ix && r.check c C ix && Reduction.resultCheck r C ix))=true then
    have ka := ok.1
    have na := ok.2.1
    have ba := ok.2.2.1
    have checks := ok.2.2.2
    have extendParents : MoveParents path prf note key nd kd cm l ix := by
      intro s t W U old prefixOK pick notes keys
      have rest := old.rest.transport prefixOK pc.down (pick _ (by simp [baseCarriers]))
        (by intro b;cases b <;> apply pick <;> simp [baseCarriers,Groups.reducer])
        (pick _ (by simp [baseCarriers])) (pick _ (by simp [baseCarriers])) (pick _ (by simp [baseCarriers])) ba.1 ba.2.1 ba.2.2
      have atNote (j : Fin 4) (b : Bool) := List.all_eq_true.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks j (List.mem_finRange j))).1 b (by cases b <;> decide)
      have atKey (j : Fin 4) := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks j (List.mem_finRange j))).2
      refine ⟨rest,notes,keys,
        NoteParent.digests rest.expansions pc.down.hashOK notes.args ix ?_,
        NoteParent.inputCopies rest.expansions notes.args prefixOK.2.2.1 ix ?_,copies rest.expansions pc.down.hashOK keys.fields prefixOK.2.2.1 ix ?_⟩
      · intro j b
        have q := atNote j b
        simp only [Bool.and_eq_true] at q
        exact ⟨q.1.2,q.2⟩
      · intro j b;exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (atNote j b)).1).1
      · intro j;simpa only [Bool.and_eq_true,and_assoc] using atKey j
    return ⟨⟨by
      intro s t W U old prefixOK pick
      have keyEq := pick key (by simp [carriers]) 0 ka.1
      have fields : Values l s t (key.pinVal U 0) := fun i k hk =>
        (keyEq _ (BusWriter.address kc.dataBounds i hk)).trans (old.keyFrame.fields i k hk)
      have args (j : Fin 4) : NoteParent.Values cm s t j (note.pinVal U j.val) := fun i k hk =>
        (pick note (by simp [carriers]) j.val (j.isLt.trans_le na.1) _ (BusWriter.address nc.down.bounds i hk)).trans (old.notes.args j i k hk)
      apply extendParents old prefixOK
      · intro h hm
        exact pick h (by simpa [baseCarriers,carriers] using List.mem_append_left [note,key] hm)
      · exact ⟨fun j => localTransport (old.notes.holds j) na.2
          (pick note (by simp [carriers]) _ (j.isLt.trans_le na.1)),args,fun j k => (args j).returned nc.down k⟩
      · exact ⟨localTransport old.keyFrame.holds ka.2 keyEq,fields,fun i k => fields.returned kc i k⟩,extendParents⟩⟩
  else none

def motion? {C} {g : RootGroups} {hash ports constants} (path : Path.CertifiedPaths C g hash ports constants)
    (prf : Groups C) (note key : ChipGroup) (nd kd : ChipDef) (cm : Nat) (l : Layout) (ix : RecoveryBlake2.PortIndex) :
    Option (PLift (Motion path prf note key nd kd cm l ix)) := do
  let both ← motions? path prf note key nd kd cm l ix
  return ⟨both.down.1⟩

end Ironwood.R1CS.Circuit.JoinSplit.KeyParent
