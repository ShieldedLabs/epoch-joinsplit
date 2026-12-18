import Proofs.Hash.Sinsemilla.Sequential.Construction
import Proofs.Hash.Sinsemilla.MessageDomain
import Proofs.Compiler.Witness.Index
import Proofs.Compiler.Placement.Invocations

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PoseidonProof CompiledWitness TransferHash

def owner {C} (f : Family C) (m : Message) : Job m → GroupMember C
  | none => (f.tables.starts m.domain).member
  | some (i,.low) => (f.tables.positions (position i).castSucc).member
  | some (i,.high) => (f.tables.positions (position i).succ).member
  | some (_,.add) => f.member
  | some (_,.denominator) | some (_,.difference) => f.multiplier.member

theorem Built.localGates {C f m w v} (h : Built (C:=C) f m w v) (j : Job m) :
    v j 0 = true ∧ (owner f m j).group.body.LocalHolds (v j) := by
  match j with
  | none => exact ⟨h.start.1,h.start.2.2⟩
  | some (i,.low) => exact ⟨(h.step i).low.1,(h.step i).low.2.2⟩
  | some (i,.high) => exact ⟨(h.step i).high.1,(h.step i).high.2.2⟩
  | some (i,.add) => exact ⟨(h.step i).unit,(h.step i).holds⟩
  | some (i,.denominator) =>
    exact ⟨(h.step i).mul.unit,f.multiplier.body.symm ▸ (h.step i).mul.holds⟩
  | some (i,.difference) =>
    exact ⟨(h.step i).sub.unit,f.multiplier.body.symm ▸ (h.step i).sub.holds⟩

abbrev Task := (q : TransferHash) × Job (Shape q)
abbrev Values := (q : TransferHash) → HashValues (Shape q)

def tasks : List Task := TransferHash.all.flatMap fun q =>
  ⟨q,none⟩ :: (List.finRange ((Shape q).count-1)).flatMap fun i =>
    [Part.low,.high,.add,.denominator,.difference].map fun k => ⟨q,some (i,k)⟩

theorem everyHash (q : TransferHash) : q ∈ TransferHash.all := by
  cases q with
  | key => simp [TransferHash.all]
  | input i | output i => fin_cases i <;> decide

theorem every : ∀ u : Task, u ∈ tasks := by
  rintro ⟨q,j⟩
  refine List.mem_flatMap.mpr ⟨q,everyHash q,?_⟩
  rcases j with _|⟨i,k⟩
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨k,by cases k <;> simp,rfl⟩⟩)

structure Batch (C : ChipCircuit) where
  family : Family C
  inv : Task → Nat
  active : ∀ u, inv u < (owner family (Shape u.1) u.2).group.invocations
  unique : Function.Injective (fun u => ((owner family (Shape u.1) u.2).group.wordBase, inv u))

namespace Batch
variable {C : ChipCircuit}

def check? (f : Family C) (inv : Task → Nat) : Option (Batch C) := do
  let group := fun u : Task => (owner f (Shape u.1) u.2).group
  if h : tasks.all (fun u => decide (inv u < (group u).invocations)) then
    let unique ← uniqueAddresses? tasks every (fun u => ((group u).wordBase,inv u))
    return ⟨f,inv,fun u => of_decide_eq_true (List.all_eq_true.mp h u (every u)),unique.down⟩
  else none

variable (b : Batch C)
def loc (u : Task) : Invocation := ⟨(owner b.family (Shape u.1) u.2).group,b.inv u⟩
def writes := tasks.map b.loc

def Written (v : Values) (W : Witness C.numWords) := ∀ u : Task,
  let a := b.loc u
  ∀ k≤64*a.group.body.usedWords, a.group.pinVal W a.index k = v u.1 u.2 k

theorem Written.move {b : Batch C} {v W U} (h : b.Written v W) {later}
    (keep : Invocation.Untouched (C:=C) later W U) (apart : Invocation.separate later b.writes) :
    b.Written v U := by
  intro u a k hk
  have stable := keep (b.loc u) ⟨(owner ..).member,b.active u⟩
    (Invocation.outsideOfSeparate apart (List.mem_map.mpr ⟨u,every u,rfl⟩))
  exact (stable k hk).trans (h u k hk)

theorem install (words : checkWords C.numWords C.publicWords C.groups.toList)
    {pub old} (prior : C.toInstance.PublicHolds pub old) (v : Values) (unit : ∀ q j, v q j 0=true) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ b.Written v W ∧ Invocation.Untouched b.writes old W := by
  obtain ⟨W,pu,pins,keep⟩ := installBatch old prior words tasks every (fun u => (b.loc u).group)
    b.inv (fun u => v u.1 u.2) (fun u => (owner b.family (Shape u.1) u.2).member)
    b.active b.unique (fun u => unit ..)
  exact ⟨W,pu,pins,Invocation.Untouched.batch tasks every b.loc keep⟩

theorem gates {v W} (pins : b.Written v W) (bounds : ∀ g∈C.groups.toList, g.body.checkPinBounds)
    (ok : ∀ q j, (owner b.family (Shape q) j).group.body.LocalHolds (v q j)) (u : Task) :
    let a := b.loc u
    a.group.body.LocalHolds (a.group.pinVal W a.index) := by
  intro a e
  have eqn := localEq (bounds _ (owner b.family (Shape u.1) u.2).member) (pins u)
  exact (congrArg₂ Bool.and (eqn .a e) (eqn .b e)).trans ((ok u.1 u.2 e).trans (eqn .c e).symm)

end Batch
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
