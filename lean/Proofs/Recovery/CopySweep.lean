import Proofs.Compiler.Wiring.Sweep
import Proofs.Recovery.Opening
import Proofs.Curve.VariableBase.CopyLanes

namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit RecoveryJoinSplit
open PoseidonProof TransferInputs FixedLookup PointFrame VariableBase
open PositionalPorts PositionalPorts.CachedDouble
set_option maxRecDepth 8192

-- Compile conjunctions and finite buses in the existing wiring claims.
local macro "sweep" : tactic =>
  `(tactic| repeat' first
    | exact Sweep.lane
    | apply Sweep.both
    | apply Sweep.bits; intro i
    | apply Sweep.each [true,false]; intro b)

variable {C : ChipCircuit} {g : RootGroups}

def hashSweep (b : Batch C) (key note : ChipGroup) :
    Sweep (fun w => ∀ q, b.Wires key note q w) := by
  apply Sweep.each TransferHash.all
  intro q
  sweep

def blindSweep (p : OpeningPlan C g) :
    Sweep (p.children.blind.Copies g p.note.group p.cm) := by
  sweep

def pathSweep (p : OpeningPlan C g) :
    Sweep (C:=C) (Path.Wired g.path p.hash p.ports p.constants) := by
  apply Sweep.both
  · apply Sweep.bits
    intro i
    apply Sweep.each ((List.finRange 33).flatMap fun j =>
      (List.finRange 512).map (Path.BusBit.payload j) ++ (List.finRange 256).map (Path.BusBit.digest j))
    exact fun _ => Sweep.lane
  · sweep

def fieldSweep {a i pins sq f ix} (v : @FieldSite C a i pins sq f ix) :
    Sweep v.Placed := by
  refine Sweep.via (fun {_} h => And.intro h.left (And.intro h.right h.result)) ?_
  refine Sweep.both ?_ (Sweep.both (Sweep.whenTrue (sq=false) ?_) ?_) <;> sweep

def fixedSweep {ports} (b : FixedBases C ports) : Sweep b.Installed := by
  refine Sweep.via (fun {_} h => And.intro (fun i => (h.scalars i).inputs)
    (And.intro (fun j => (h.windows j).2.1) h.products)) ?_
  refine Sweep.both ?_ (Sweep.both ?_ (Sweep.each (FieldJob.all 8 true) (fun v => fieldSweep (b.products.site v))))
  · sweep
  · apply Sweep.each (allJobs 8)
    intro j
    apply Sweep.each [WindowBus.left,.right,.square,.result]
    intro part
    sweep

def nullifierSweep {ports} (b : Nullifiers C g ports) :
    Sweep (C:=C) (fun w => ∃ t, b.Installed t w) := by
  refine Sweep.via (P:=fun w => b.links.ArgCopies w ∧ b.parents.ReturnCopies ports w ∧
    NullifierCopies b.parents g ports w ∧ ∀ i, (b.arithmetic.job i).Copies ports w)
    (fun {_} ⟨_,h⟩ => ⟨h.arguments,h.results,h.inputs,h.arithmetic.copies⟩) ?_
  refine Sweep.both (Sweep.each roundOrder ?_) (Sweep.both (Sweep.each roundOrder ?_) ?_)
  · intro j; sweep
  · intro j; sweep
  · sweep

variable {m : Members C} {note : GroupMember C} {cm ports}

def productSweep {a i r f ix} (u : @GLV.Products.Site C a i r f ix) :
    Sweep (fun w => u.Placed w ∧ w.bit 0 0=true) := by
  refine Sweep.via (fun {_} h => u.copies h.1 h.2) ?_
  refine Sweep.both ?_ (Sweep.both (Sweep.whenTrue (r.sq=false) ?_) ?_) <;> sweep

def ChildPlan.Ready (b : ChildPlan m note cm ports) (w : Witness C.numWords) :=
  ∃ s t, ∃ (valid : transferRules Orchard.parameters s t), b.Installed valid w ∧ w.bit 0 0=true

def childSweep (b : ChildPlan m note cm ports) : Sweep b.Ready := by
  apply Sweep.also
  · exact Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => h.fixed) (fixedSweep b.fixed)
  apply Sweep.also
  · exact Sweep.via (fun {_} ⟨_,t,_,h,_⟩ => ⟨t,h.permutations⟩) (nullifierSweep b.nf)
  apply Sweep.also
  · exact Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => h.points)
      (Sweep.each PrivateChildren.jobs fun j => fieldSweep (b.points.dest j))
  apply Sweep.also
  · exact Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => h.squares)
      (Sweep.bits fun j => fieldSweep (b.squares.dest j))
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => And.intro h.recipients.arguments h.recipients.returns) ?_
    sweep
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => PlacedAdditions.copies h.additions) ?_
    sweep
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => h.variableBase.1.digits.copy) ?_
    apply Sweep.bits
    intro i
    apply Sweep.members GLV.links
    exact fun _ => Sweep.lane
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => h.variableBase.1.ports b.args) ?_
    sweep
  apply Sweep.also
  · refine Sweep.via (P:=fun w => ∀ j r k, Path.ZeroLane w (b.chain.sums.net.index
      (copyEquation b.chain.sums.net.groups b.chain.sums.inv j r k))) ?_ ?_
    · rintro w ⟨_,_,_,h,_⟩
      obtain ⟨_,_,_,placed⟩ := h.variableBase.1
      exact placed.copies
    · sweep
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => h.variableBase.2.1.copies) (Sweep.each GLV.iterations ?_)
    intro j; sweep
  apply Sweep.also
  · exact Sweep.via (fun {_} ⟨_,_,_,h,unit⟩ v => ⟨h.variableBase.2.2 v,unit⟩)
      (Sweep.each GLV.Products.list fun v => productSweep (b.chain.fields.site v))
  exact Sweep.via (fun {_} ⟨_,_,_,h,_⟩ => h.variableBase.2.1.fields)
    (Sweep.each GLV.iterations fun j => Sweep.bits fun r => fieldSweep (b.chain.loops.dest j r))

def OpeningPlan.Parents (p : OpeningPlan C g) (slots : Copies) (w : Witness C.numWords) :=
  ∃ s t, p.Installed slots s t w ∧ Tuned.Root g slots 1024 s t w

def parentSweep (p : OpeningPlan C g) (slots : Copies) : Sweep (p.Parents slots) := by
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h⟩ => h.named.flows) ?_
    apply Sweep.each Connection.all
    intro c; sweep
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h⟩ => h.named.producerBits) ?_
    apply Sweep.each [Published.nullifier,.commitment]
    intro f; sweep
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,_,h⟩ => And.intro
      (fun k : Fin 1600 => h.publicPins k.val k.isLt)
      (fun k : Fin 255 => h.authorization k.val k.isLt)) ?_
    sweep
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,h,_⟩ =>
      And.intro h.2.2.2.2.2.args h.2.2.2.2.2.returns) ?_
    sweep
  apply Sweep.also
  · refine Sweep.via (fun {_} ⟨_,_,h,_⟩ => And.intro h.1.keyPorts h.1.noteReturns) ?_
    sweep
  refine Sweep.via (fun {_} ⟨_,_,h,_⟩ => h.1.noteInputs) ?_
  refine Sweep.bits fun j => Sweep.each [true,false] fun b =>
    Sweep.both ?_ (Sweep.whenTrue (b=true) ?_) <;> sweep

variable (p : OpeningPlan C g) (slots : Copies) (b : Batch C)

def OpeningPlan.Connected (w : Witness C.numWords) :=
  p.Parents slots w ∧ Path.Wired g.path p.hash p.ports p.constants w ∧
  (∀ q, b.Wires g.keys p.note.group q w) ∧ p.FixedReturns w ∧
  p.children.blind.Copies g p.note.group p.cm w ∧ p.children.Ready w

def OpeningPlan.sweepCopies : Sweep (p.Connected slots b) := by
  refine Sweep.both (parentSweep p slots) (Sweep.both (pathSweep p)
    (Sweep.both (hashSweep b g.keys p.note.group) (Sweep.both ?_
      (Sweep.both (blindSweep p) (childSweep p.children)))))
  sweep

end Ironwood.Recovery
