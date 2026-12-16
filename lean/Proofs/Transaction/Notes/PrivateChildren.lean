import Proofs.Curve.FixedBase.FieldPlacement
import Proofs.Transaction.Root.Kernel
import Proofs.Compiler.Placement.Invocations

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup.PrivateChildren
open PoseidonProof RecoveryBlake2 TransferInputs PointFrame CompiledWitness RecoveryJoinSplit

/-- Two sides, each with input gd, output gd and output pk, each checked
using x², x³ and y² in that order. -/
abbrev Job := Fin 2 × Fin 3 × Fin 3

def jobs : List Job :=
  (List.finRange 2).flatMap fun j => (List.finRange 3).flatMap fun a => (List.finRange 3).map (j,a,·)

theorem every (v : Job) : v ∈ jobs :=
  List.mem_flatMap.mpr ⟨v.1,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨v.2.1,List.mem_finRange _,List.mem_map.mpr ⟨v.2.2,List.mem_finRange _,rfl⟩⟩⟩

def owner {C} (m : Members C) (a : Fin 3) : GroupMember C :=
  if a=0 then ⟨m.groups.input,m.inputMember⟩ else ⟨m.groups.output,m.outputMember⟩

def site (a : Fin 3) : PrivatePoint.Site :=
  if a=0 then VariableBase.inputGd else if a=1 then NoteInput.outputGd else NoteInput.outputPk

def pins (s : PrivatePoint.Site) (r : Fin 3) : FactorPins :=
  if r=0 then ⟨s.x,s.x,s.xx⟩ else if r=1 then ⟨s.xx,s.x,s.cube⟩ else ⟨s.y,s.y,s.yy⟩

def square (r : Fin 3) := decide (r≠1)

private theorem ready {s w p} (valid : PrivatePoint.Valid s w p) (products : PrivatePoint.Products s p w)
    (r : Fin 3) : (pins s r).Ready (square r) w := by
  fin_cases r
  · exact ⟨_,_,valid.x,valid.x,products.xx⟩
  · exact ⟨_,_,products.xx,valid.x,products.cube⟩
  · exact ⟨_,_,valid.y,valid.y,products.yy⟩

attribute [local irreducible] Orchard.parameters keys

theorem operands {C} (m : Members C) {s t} {W : Witness C.numWords}
    (h : transferRules Orchard.parameters s t) (raw : Placed m.groups s t W) (gates : Parents m.groups t W)
    (v : Job) : (pins (site v.2.1) v.2.2).Ready (square v.2.2) ((owner m v.2.1).group.pinVal W v.1.val) := by
  obtain ⟨j,a,r⟩ := v
  fin_cases a
  · exact ready (inputGd (g:=m.groups) (raw.inputs j) (h.2.2 j).1) (gates.inputs j).2.coordinates r
  · exact ready (outputGd (g:=m.groups) (raw.outputs j) (h.2.2 j).2.1) (gates.outputs j).2.1 r
  · exact ready (outputPk (g:=m.groups) (raw.outputs j) (h.2.2 j).2.2.1) (gates.outputs j).2.2 r

abbrev Destination {C} (m : Members C) (f : Fields C) (ix : PortIndex) (v : Job) :=
  FieldSite (owner m v.2.1) v.1.val (pins (site v.2.1) v.2.2) (square v.2.2) (f (square v.2.2)) ix

structure Batch {C} (m : Members C) (f : Fields C) (ix : PortIndex) where
  dest : ∀ v, Destination m f ix v
  unique : Function.Injective fun v => ((f (square v.2.2)).member.group.wordBase,(dest v).inv)
  active : ∀ v : Job, v.1.val < (owner m v.2.1).group.invocations
  apart : ∀ sq a, (f sq).member.group.wordBase ≠ (owner m a).group.wordBase

def load? {C} (m : Members C) (f : Fields C) (ix : PortIndex) (uses : Array ChildUse)
    (layout : Tuned.Placement C) : Option (Batch m f ix) := do
  let locate (v : Job) : Option (Destination m f ix v) := do
    let g := owner m v.2.1
    let r := pins (site v.2.1) v.2.2
    let a ← uses.find? fun u => u.parent.wordBase == g.group.wordBase && u.parentIndex == v.1.val && u.site.retPin == r.result
    let prod := f (square v.2.2)
    fieldSite? g v.1.val r (square v.2.2) prod ix a.childIndex (layout.pins _ prod.member.member)
  let read ← collectFin? (n:=2) fun j => collectFin? (n:=3) fun a => collectFin? (n:=3) fun r => locate (j,a,r)
  let dest (v : Job) : Destination m f ix v := read v.1 v.2.1 v.2.2
  let unique ← uniqueAddresses? jobs every (fun v => ((f (square v.2.2)).member.group.wordBase,(dest v).inv))
  if ok : (∀ v : Job, v.1.val < (owner m v.2.1).group.invocations) ∧
      (∀ sq a, (f sq).member.group.wordBase ≠ (owner m a).group.wordBase) then
    return ⟨dest,unique.down,ok.1,ok.2⟩
  else none

def Batch.locations {C m f ix} (b : @Batch C m f ix) : List Invocation :=
  jobs.map fun v => ⟨(f (square v.2.2)).member.group,(b.dest v).inv⟩

theorem Batch.install {C m f ix} (b : @Batch C m f ix) (words : checkWords C.numWords C.publicWords C.groups.toList)
    {s t} (h : transferRules Orchard.parameters s t) {pub : Witness C.publicWords} {old : Witness C.numWords}
    (publicOld : C.toInstance.PublicHolds pub old) (raw : Placed m.groups s t old) (gates : Parents m.groups t old) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ (∀ v, (b.dest v).Placed W) ∧ Invocation.Untouched b.locations old W := by
  have produce (v : Job) :=
    let z := operands m h raw gates v
    (f (square v.2.2)).make z.choose_spec.choose_spec.1 z.choose_spec.choose_spec.2.1 z.choose_spec.choose_spec.2.2
  obtain ⟨W,pubOK,read,keep⟩ := installBatch old publicOld words jobs every
    (fun v => (f (square v.2.2)).member.group) (fun v => (b.dest v).inv)
    (fun v => (produce v).choose) (fun v => (f (square v.2.2)).member.member) (fun v => (b.dest v).active)
    b.unique (fun v => (produce v).choose_spec.1.unit)
  refine ⟨W,pubOK,fun v => (b.dest v).place (produce v).choose_spec.1 (produce v).choose_spec.2 ?_ (read v),?_⟩
  · exact keep _ (owner m v.2.1).member _ (b.active v) (fun j e => b.apart _ _ (congrArg Prod.fst e))
  · exact fun x hx miss => keep _ hx.1 _ hx.2 (fun v => miss ⟨(f (square v.2.2)).member.group,(b.dest v).inv⟩
      (List.mem_map.mpr ⟨v,every _,rfl⟩))

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup.PrivateChildren
