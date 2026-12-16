import Proofs.Arithmetic.Residues.Witness.Tree
import Proofs.Arithmetic.Residues.FieldExport

/-! Compose physical witness constructors in gate and allocation order. The
precondition and all established facts remain usable under later allocations. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueFold
abbrev Witness := Nat → Bool
abbrev Condition := Witness → Prop

structure Block (b : ChipBody) (start : Address) (P Q : Condition) where
  stop : Address
  pins : start.2≤stop.2
  run : ∀ w : Witness, w 0=true → (∀ u, Agree start.2 w u → P u) →
    ∃ v, Agree start.2 w v ∧ ∀ z, Agree stop.2 v z → Segment b z start.1 stop.1 ∧ Q z

def Block.pass (b : ChipBody) (a : Address) (P : Condition) : Block b a P P :=
  ⟨a,le_rfl,fun w _ pre => ⟨w,fun _ _ => rfl,fun z keep => ⟨fun _ low high => by omega, pre z keep⟩⟩⟩

def Block.refine {b a P Q} (x : Block b a P Q) (P' Q' : Condition)
    (pre : ∀ z, P' z → P z) (post : ∀ z, P' z → Q z → Q' z) : Block b a P' Q' where
  stop := x.stop
  pins := x.pins
  run w one before := by
    obtain ⟨v,kv,good⟩ := x.run w one (fun z ext => pre z (before z ext))
    refine ⟨v,kv,fun z ext => ?_⟩
    obtain ⟨sat,new⟩ := good z ext
    exact ⟨sat,post z (before z (agree_trans kv (agree_lower ext x.pins))) new⟩

def Block.thenDo {b a P Q R} (x : Block b a P Q) (y : Block b x.stop (fun z => P z ∧ Q z) R)
    (pos : 0<a.2) : Block b a P R where
  stop := y.stop
  pins := x.pins.trans y.pins
  run w one pre := by
    obtain ⟨v,kv,first⟩ := x.run w one pre
    obtain ⟨u,ku,second⟩ := y.run v ((kv 0 pos).symm.trans one)
      fun z ext => ⟨pre z (agree_trans kv (agree_lower ext x.pins)),(first z ext).2⟩
    refine ⟨u,agree_trans kv (agree_lower ku x.pins),fun z ext => ?_⟩
    obtain ⟨tail,result⟩ := second z ext
    refine ⟨fun i low high => ?_,result⟩
    by_cases mid : i<x.stop.1
    · exact (first z (agree_trans ku (agree_lower ext y.pins))).1 i low mid
    · exact tail i (by omega) high

def treeFact (s : Schedule) (j : Nat) (x : Span) (w : Witness) := ∀ sign : Bool,
  Nat.ModEq (pairModulus j sign) (x.read w) ((((s.tree j x).getD default).span sign).read w)

def treeFacts (s : Schedule) (j : Nat) (xs : List Span) (w : Witness) := ∀ x∈xs, treeFact s j x w

def oneTree (b : ChipBody) (start : Address) (s : Schedule) (j : Nat) (x : Span) :
    Option (Block b start (fun _ => True) (treeFact s j x)) := do
  match found : s.tree j x with
  | none => none
  | some tr => do
    let c ← tr.writer b x j
    if st : start=(tr.wide.gate,tr.wide.result) then
      let ⟨_,bound,_,_,_,_,_,_,_,space⟩ := c.shape
      let ends := AccumulatorTerminal.prefixBounds (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c.negative).1).2
      return ⟨(c.neg.trace.gate+j,c.neg.trace.pin),by rw [st];dsimp;omega,by
        intro w unit _
        obtain ⟨v,kv,accept⟩ := c.complete w unit
        rw [st]
        refine ⟨v,kv,fun z ext => ?_⟩
        obtain ⟨gates,results⟩ := accept z ext
        have old := agree_trans kv (agree_lower ext (by omega))
        have same : x.read z=x.read w := preserveWord old bound
        exact ⟨gates,by simpa only [treeFact,found,Option.getD_some,same] using results⟩⟩
    else none

def makeTrees (b : ChipBody) (start : Address) (s : Schedule) (j : Nat) (xs : List Span) :
    Option (Block b start (fun _ => True) (treeFacts s j xs)) := do
  match h : xs with
  | [] => return (Block.pass b start (fun _ => True)).refine _ _ (fun _ _ => trivial) (by simp [h,treeFacts])
  | x::rest =>
    if pos : 0<start.2 then
      let first ← oneTree b start s j x
      let other ← makeTrees b first.stop s j rest
      let tail := other.refine (fun z => True ∧ treeFact s j x z) (treeFacts s j xs) (fun _ _ => trivial) (by
        intro z prior after u hu
        rw [h,List.mem_cons] at hu
        rcases hu with rfl|mem
        · exact prior.2
        · exact after u mem)
      return first.thenDo tail pos
    else none
termination_by xs.length

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
