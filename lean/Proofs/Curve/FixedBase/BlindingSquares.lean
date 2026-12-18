import Proofs.Compiler.Placement.Invocations
import Proofs.Curve.FixedBase.Blinding
import Proofs.Curve.FixedBase.FieldPlacement

namespace Ironwood.R1CS.Circuit.JoinSplit.Blinding
open PoseidonProof RecoveryBlake2 TransferInputs CompiledWitness FixedLookup PointFrame PositionalPorts

/-- The two viewing keys share the same hash point, hence one square.
The four note and two nullifier additions each use a separate square. -/
def cached (i : Fin 7) := kind (if i.val=0 then 0 else i.succ)

variable {C : ChipCircuit} (m : Members C) (note : GroupMember C) (cm : Nat)
  (sq : PortProduct C true) (ix : PortIndex)

def caller (j : Fin 7) := site m.groups note.group cm (cached j)

def owner (j : Fin 7) : GroupMember C :=
  ⟨(caller m note cm j).fixed.group,by
    unfold caller
    cases cached j with
    | view b => cases b <;> exact m.keyMember
    | note => exact note.member
    | nf => exact m.inputMember⟩

def Site.pins (a : Site) : FactorPins := ⟨a.left,a.left,a.square⟩

abbrev Destination (j : Fin 7) :=
  let a := caller m note cm j
  FieldSite (owner m note cm j) a.fixed.index a.pins true sq ix

structure Squares (m : Members C) (note : GroupMember C) (cm : Nat) (sq : PortProduct C true) (ix : PortIndex) where
  dest : ∀ j, Destination m note cm sq ix j
  unique : Function.Injective fun j => (dest j).inv
  active : ∀ j, (caller m note cm j).fixed.index < (owner m note cm j).group.invocations

def squares? (uses : Array ChildUse) : Option (Squares m note cm sq ix) := do
  let locate (j : Fin 7) : Option (Destination m note cm sq ix j) := do
    let a := caller m note cm j
    let c ← uses.find? fun u => u.parent.wordBase == a.fixed.group.wordBase &&
      u.parentIndex == a.fixed.index && u.site.retPin == a.square
    if h : sq.member.group.body.checkPinBounds then
      fieldSite? (owner m note cm j) a.fixed.index a.pins true sq ix c.childIndex h
    else none
  let dest ← collectFin? locate
  if h : Function.Injective (fun j => (dest j).inv) ∧
      ∀ j, (caller m note cm j).fixed.index < (owner m note cm j).group.invocations then
    return ⟨dest,h.1,h.2⟩
  else none

namespace Squares
variable {m note cm sq ix} (b : Squares m note cm sq ix)

def loc (j : Fin 7) : Invocation := ⟨sq.member.group,(b.dest j).inv⟩
def locations := (List.finRange 7).map b.loc

private theorem operands {a p} {W : Witness C.numWords} (h : Ready a p W) :
    a.pins.Ready true (a.fixed.group.pinVal W a.fixed.index) := by
  have x := h.left.reads.1
  exact ⟨_,_,x,x,readsOfBits (fun i hi => h.square ⟨i,hi⟩)⟩

/-- Read the original parent values and write only the square children.
The final assignment can contain additional disjoint writes. -/
theorem install {s t} {initial old : Witness C.numWords} {pub : Witness C.publicWords}
    (args : ∀ u, Ready (site m.groups note.group cm u) (pair s t u) initial)
    (publicOld : C.toInstance.PublicHolds pub old) (words : checkWords C.numWords C.publicWords C.groups.toList) :
    ∃ next, C.toInstance.PublicHolds pub next ∧ Invocation.Untouched b.locations old next ∧
      ∀ W : Witness C.numWords, (∀ j, TransferPrf.Preserved initial W (owner m note cm j).group) →
        (∀ v∈b.locations, v.Active C → v.Kept next W) → ∀ j, (b.dest j).Placed W := by
  have produce (j : Fin 7) :=
    let z := operands (args (cached j))
    sq.make z.choose_spec.choose_spec.1 z.choose_spec.choose_spec.2.1 z.choose_spec.choose_spec.2.2
  obtain ⟨next,ok,read,keep⟩ := installBatch old publicOld words (List.finRange 7) List.mem_finRange
    (fun _ => sq.member.group) (fun j => (b.dest j).inv) (fun j => (produce j).choose)
    (fun _ => sq.member.member) (fun j => (b.dest j).active)
    (fun _ _ e => b.unique (congrArg Prod.snd e)) (fun j => (produce j).choose_spec.1.unit)
  refine ⟨next,ok,Invocation.Untouched.batch _ List.mem_finRange b.loc keep,?_⟩
  intro W parents stable j
  have child := stable (b.loc j) (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    ⟨sq.member.member,(b.dest j).active⟩
  exact (b.dest j).place (produce j).choose_spec.1 (produce j).choose_spec.2
    (parents j _ (b.active j)) (fun k hk => (child k hk).trans (read j k hk))

end Squares
end Ironwood.R1CS.Circuit.JoinSplit.Blinding
