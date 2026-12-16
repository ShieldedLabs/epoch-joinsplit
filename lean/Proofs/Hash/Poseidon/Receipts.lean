import Proofs.Hash.Poseidon.Invocations

/-! Connect the executable per-export certificate to its logical premises.
The arithmetic library checks each shared field frame once. Each invocation
then checks its own arguments, return pins and exact copy equations. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2

structure Registered (C : ChipCircuit) where
  kind : Arithmetic
  group : ChipGroup
  member : group ∈ C.groups.toList
  output : Nat → Nat
  contract : kind.GlobalAt C group output

def Registered.residue {C : ChipCircuit} (kind : Arithmetic) (group : ChipGroup) (member : group ∈ C.groups.toList)
    (plans : Nat → ResidueIdentity.Schedule) (valid : kind.certified group.body plans) : Registered C :=
  ⟨kind,group,member,kind.output,Arithmetic.globalOfLocal member (arithmeticFamily_sound valid)⟩

def register (C : ChipCircuit) (kind : Arithmetic) (name : String) (plans : Nat → ResidueIdentity.Schedule) :
    Option (Registered C) := do
  let idx ← C.groups.findIdx? (fun g => g.body.name == name)
  if h : idx < C.groups.size then
    let g := C.groups[idx]
    if valid : kind.certified g.body plans then
      return Registered.residue kind g (Array.getElem_mem_toList h) plans valid
    else none
  else none

structure Slot (C : ChipCircuit) where
  family : Registered C
  use : ChildUse

def Slot.bind {C : ChipCircuit} (g : ChipGroup) (inv : Nat) (a : Slot C) : ChildUse :=
  {a.use with parent := g,parentIndex := inv,child := a.family.group}

def useAt {C : ChipCircuit} (g : ChipGroup) (inv : Nat) (slots : Nat → Option (Slot C)) (i : Nat) : ChildUse :=
  match slots i with
  | some x => x.bind g inv
  | none => ⟨g,inv,default,g,inv,default⟩

def slotCheck {C : ChipCircuit} (ix : PortIndex) (g : ChipGroup) (inv : Nat)
    (slots : Nat → Option (Slot C)) (s : Cursor) (o : Op) :=
  (slots s.child).any fun x =>
    let a := x.bind g inv
    decide (x.family.kind = o.kind) && a.childIndex < a.child.invocations && a.check C ix && o.linkAt s a x.family.output

private theorem slotReady {C : ChipCircuit} {ix : PortIndex} {g : ChipGroup} {inv : Nat}
    {slots : Nat → Option (Slot C)} {s : Cursor} {o : Op} (ok : slotCheck ix g inv slots s o) :
    CallReady C ix g inv (useAt g inv slots) s o := by
  unfold slotCheck at ok
  cases h : slots s.child with
  | none => simp [h] at ok
  | some x =>
    simp only [h,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨kind,active⟩,wire⟩,link⟩ := ok
    simp only [CallReady,useAt,h,Slot.bind]
    exact ⟨x.family.member,active,wire,x.family.output,link,kind ▸ x.family.contract⟩

def programCheck {C : ChipCircuit} (ix : PortIndex) (g : ChipGroup) (inv : Nat)
    (slots : Nat → Option (Slot C)) : List Op → Cursor → Bool
  | [],_ => true
  | o::ops,s => (o.isAddition || slotCheck ix g inv slots s o) && programCheck ix g inv slots ops (s.next o)

theorem programCheck_sound {C : ChipCircuit} {ix : PortIndex} {g : ChipGroup} {inv : Nat}
    {slots : Nat → Option (Slot C)} (ops : List Op) (s : Cursor) (ok : programCheck ix g inv slots ops s) :
    PlacedCalls C ix g inv (useAt g inv slots) ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons o ops ih =>
    obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨fun nonadd => slotReady ?_,ih _ tl⟩
    simpa [nonadd] using hd

def candidates {C : ChipCircuit} (families : Array (Registered C)) (uses : Array ChildUse)
    (d : ChipDef) (g : ChipGroup) (inv : Nat) : Array (Option (Slot C)) := Id.run do
  let mut slots := #[]
  for call in d.calls do
    let found := do
      let family ← families.find? (fun f => f.group.body.name == call.callee)
      let use ← uses.find? (fun a => a.parent.body.name == g.body.name && a.parentIndex == inv &&
        a.site.callee == call.callee && a.site.retPin == call.retPin)
      return Slot.mk family use
    slots := slots.push found
  return slots

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
