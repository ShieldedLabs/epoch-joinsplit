import Proofs.Curve.FixedBase.Blinding
import Proofs.Curve.Addition.Batch
import Proofs.Compiler.Placement.Invocations

namespace Ironwood.R1CS.Circuit.JoinSplit.Blinding
open CompiledWitness PointFrame PoseidonProof RecoveryBlake2 RecoveryJoinSplit

variable {C : ChipCircuit}

structure Batch (net : AdditionNetwork C) where
  select : Fin 8 → Fin net.groups.parent.member.group.invocations
  distinct : Function.Injective select

def load? (net : AdditionNetwork C) (g : RootGroups) (notes : ChipGroup) (cm : Nat)
    (uses : Array ChildUse) : Option (Batch net) := do
  let n := net.groups.parent.member.group.invocations
  let picks ← Vector.ofFnM (n:=8) fun i => do
    let a := site g notes cm (kind i)
    let c ← uses.find? fun u => u.parent.wordBase == a.fixed.group.wordBase &&
      u.parentIndex == a.fixed.index && u.site.retPin == a.result
    if h : c.childIndex<n then return (⟨c.childIndex,h⟩ : Fin n) else none
  if h : Function.Injective picks.get then return ⟨picks.get,h⟩ else none

namespace Batch
variable {net : AdditionNetwork C} (b : Batch net)

def inv (x : SiteIndex 8) := net.inv (b.select x.1,x.2)
def loc (x : SiteIndex 8) : Invocation := ⟨(net.groups.atRole x.2).group,b.inv x⟩
def jobs := (List.finRange 8).product (List.finRange 4)
theorem every (j : SiteIndex 8) : j ∈ jobs :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
def locations := jobs.map b.loc

def Placed (s : Statement) (t : Transfer) (W : Witness C.numWords) :=
  PlacedAdditions net.groups b.inv net.index (fun j => (pair s t (kind j)).1)
    (fun j => (pair s t (kind j)).2) W

theorem install (s : Statement) (t : Transfer) {pub : Witness C.publicWords} {old : Witness C.numWords}
    (pubOK : C.toInstance.PublicHolds pub old) (words : checkWords C.numWords C.publicWords C.groups.toList) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ b.Placed s t W ∧ Invocation.Untouched b.locations old W := by
  have place := net.placed.select b.select b.distinct
  obtain ⟨W,ok,added,keep⟩ := place.install old pubOK words
    (fun j => (pair s t (kind j)).1) (fun j => (pair s t (kind j)).2)
    (fun j => (curves s t (kind j)).1) (fun j => (curves s t (kind j)).2)
  exact ⟨W,ok,added,Invocation.Untouched.batch jobs every b.loc keep⟩

theorem Placed.move {b : Batch net} {s t W U} (h : b.Placed s t W)
    (stable : ∀ v∈b.locations, v.Active C → v.Kept W U) : b.Placed s t U := by
  have place := net.placed.select b.select b.distinct
  exact PlacedAdditions.transport h place fun j =>
    stable (b.loc j) (List.mem_map.mpr ⟨j,every _,rfl⟩) ⟨(net.groups.atRole j.2).member,place.active j⟩

variable (g : RootGroups) (notes : ChipGroup) (cm : Nat)

/-- Two input points, the cached x² of the first point and the output point. -/
def Wires (test : BitRef → Refs → Prop) := ∀ i,
  let a := site g notes cm (kind i)
  let parent := a.fixed.group
  let j := a.fixed.index
  let child := net.groups.parent.member.group
  let r := b.inv (i,0)
  (∀ k : Fin 510, test (child.pinRef r (1+k.val)) (wire parent j (a.left+k.val))) ∧
  (∀ k : Fin 510, test (child.pinRef r (511+k.val)) (wire parent j (a.fixed.result+k.val))) ∧
  (∀ k : Fin 255, test (child.pinRef r (1021+k.val)) (wire parent j (a.square+k.val))) ∧
  (∀ k : Fin 510, test (parent.pinRef j (a.result+k.val)) (wire child r (net.groups.parent.t.outPin+k.val)))

def Checked := b.Wires g notes cm (fun r src => bound C net.index r src = true)
instance : Decidable (b.Checked g notes cm) := by unfold Checked Wires; infer_instance

def Copies (W : Witness C.numWords) :=
  b.Wires g notes cm fun r src => Path.ZeroLane W (net.index (equation r src))

theorem copies {s t W} (checked : b.Checked g notes cm) (placed : b.Placed s t W)
    (prepared : ∀ u, Ready (site g notes cm u) (pair s t u) W) : b.Copies g notes cm W := by
  intro i
  obtain ⟨x,y,sq,z⟩ := checked i
  have parent := prepared (kind i)
  have child := PlacedAdditions.ports placed i
  refine ⟨fun k => NoteParent.copied (x k) ?_, fun k => NoteParent.copied (y k) ?_,
    fun k => NoteParent.copied (sq k) ?_, fun k => NoteParent.copied (z k) ?_⟩
  · simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using (child.left k).trans (parent.left k).symm
  · simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using (child.right k).trans (parent.right k).symm
  · simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using (child.squareX k).trans (parent.square k).symm
  · simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using (parent.result k).trans (child.result k).symm

end Batch
end Ironwood.R1CS.Circuit.JoinSplit.Blinding
