import Boundary.ForwardFold
import Boundary.ForwardLink
import Boundary.IndexedDecoder

noncomputable section
namespace Ironwood.Boundary.Inventory.Forward
open DriftLab Folding Security FieldStream Ironwood.Inner Ironwood.Outer Binary
open Simulator Simulator.Flow Simulator.Flow.Project
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500


abbrev outerCost :=
  foldCost First.shape (fun _ => 0) First.shape.depth +
    ((1 + sampleCost First.schedule Second.shape) +
    (foldCost Second.shape (fun _ => 0) Second.shape.depth +
    ((1 + sampleCost Second.schedule Third.shape) +
    ((pins.more+1) + foldCost Third.shape probeCost Third.shape.depth))))

def outer (a cv : Digest) (bytes : ByteArray) : Plan outerCost (Option Problem) :=
  (folds (advancePath First.shape) (by decide) First.shape.depth cv ⟨bytes,0⟩ .start).next
    fun (d,v,x) =>
  (jump First.schedule Second.shape (by decide) d v).next fun (e,w,b) =>
  (folds (advancePath Second.shape) (by decide) Second.shape.depth e w .start).next
    fun (g,t,y) =>
  (jump Second.schedule Third.shape (by decide) g t).next fun (j,u,c) =>
  (initialPins c).bind fun z =>
  (folds advanceLast (by decide) Third.shape.depth j u z).map fun out => do
    let (_,r,last) ← out
    let (suffix,_) ← r.take 96
    return ⟨a,b.key.2.1,c.key.2.1,x,y,last,suffix⟩

theorem outer_eq (f : Channel.Table) (a cv : Digest) (bytes : ByteArray) :
    run f (outer a cv bytes) = Project.outer f a cv bytes := by
  simp only [outer,Project.outer,Plan.next_eq,Plan.bind_eq,Plan.map_eq,path_eq,jump_eq,last_eq,pins_eq]
  rfl

def read (d : Digest) (x : Public) (π : Proof) : Plan (54 + outerCost) (Option Problem) :=
  match Verifier.Recovery.parse (Entry.words x) π with
  | none => .ret none
  | some a =>
    ((spine d (Chain.instructions x a)).widen (m := 54) (Chain.length x a).le).bind
      fun cv => outer a.root cv a.tailBytes

theorem read_eq (l : History) (d : Digest) (x : Public) (π : Proof) :
    run (Index.build l).table (read d x π) = Project.read d x π l := by
  rw [Index.table_eq]
  unfold read Project.read
  cases Verifier.Recovery.parse (Entry.words x) π with
  | none => rfl
  | some a => simp only [Plan.bind_eq,Plan.widen_eq,spine_eq,outer_eq]; rfl

theorem budget : 54 + outerCost = 1535 := by decide
end Ironwood.Boundary.Inventory.Forward
