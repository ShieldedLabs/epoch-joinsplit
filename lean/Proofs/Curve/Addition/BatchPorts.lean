import Proofs.Hash.Sinsemilla.Positional.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open PointFrame PointSelectors RecoveryBlake2 PoseidonProof PackedAdder
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PointAddition (coordinates)
set_option maxRecDepth 8192
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def SquareAt (w : Nat → Bool) (pin : Nat) (p : Point) : Prop :=
  ∀ i : Fin 255, w (pin+i.val) = ((coordinates p).1*(coordinates p).1).val.testBit i.val

def squareCall (operand result : Nat) : FieldCall := ⟨.square,fun _ => .pin operand,result⟩

theorem coordinateSquare {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix g inv operand result} (field : FieldWitness C ix g inv (squareCall operand result))
    {p : Point} (point : PointAt (g.pinVal W inv) operand p) : SquareAt (g.pinVal W inv) result p := by
  let w := g.pinVal W inv
  have x := point.reads.1
  have sq := field.value sat layout (by change 0 < 1; decide)
  change natAt w result = ((natAt w operand : F)*(natAt w operand : F)).val at sq
  change natAt w operand = (coordinates p).1.val at x
  rw [x,ZMod.natCast_zmod_val] at sq
  exact fun i => PointFrame.readBit sq i.isLt

structure AdditionFamily (C : ChipCircuit) where
  member : GroupMember C
  chip : ChipDef
  c : Controls
  t : Tail
  controls : c.check member.group.body t
  result : t.check member.group.body chip.output
  slope : slopeGates member.group.body c
  formula : formulaGates member.group.body t

def registerAddition (C : ChipCircuit) (defs : Array ChipDef) : Option (AdditionFamily C) := do
  let m ← groupByName C "pallasAddValidated"
  let d ← defs.find? (fun d => d.body.name == "pallasAddValidated")
  let t ← PointSelectors.locate {d with body := m.group.body}
  let c ← Controls.locate m.group.body
  if h : c.check m.group.body t && t.check m.group.body d.output &&
      slopeGates m.group.body c && formulaGates m.group.body t then
    have facts := Bool.and_eq_true_iff.mp h
    have mid := Bool.and_eq_true_iff.mp facts.1
    have cs := Bool.and_eq_true_iff.mp mid.1
    return ⟨m,d,c,t,cs.1,cs.2,mid.2,facts.2⟩
  else none

def block (a : ChildUse) (start pin size : Nat) : Bool :=
  (List.range size).all fun k => a.source (start+k) == wire a.parent a.parentIndex (pin+k)

theorem blockBit {C : ChipCircuit} {W pub} (sat : C.Satisfies pub W)
    {a : ChildUse} {ix} (valid : a.check C ix) {start pin size} (link : block a start pin size)
    (len : start+size ≤ a.site.args.size) (i : Fin size) :
    a.child.pinVal W a.childIndex (1+start+i.val) = a.parent.pinVal W a.parentIndex (pin+i.val) := by
  have lane := arithmeticInput sat valid (i := start+i.val) (by have := i.isLt; omega)
  rw [beq_iff_eq.mp (List.all_eq_true.mp link i.val (List.mem_range.mpr i.isLt))] at lane
  simpa only [wire,eval,ChipGroup.pinVal,Bool.xor_false,Nat.add_assoc] using lane

def addition (a : ChildUse) (C : ChipCircuit) (ix : PortIndex) (left right square : Nat) : Bool :=
  a.check C ix && a.site.args.size == 1275 && a.site.retBits == 510 &&
    block a 0 left 510 && block a 510 right 510 && block a 1020 square 255

/-- Return the complete addition as a contract on the caller's own pins.
The cached square travels through its own 255 checked copy equations. -/
def additionProof? {C : ChipCircuit} (ix fieldIx : PortIndex) (f : AdditionFamily C)
    (mul : CertifiedArithmetic C .mul) (sqr : CertifiedArithmetic C .square) (fieldUses : Array ChildUse)
    (g : ChipGroup) (inv left right square : Nat) (raw : ChildUse) : Option (PLift (Global C (fun W =>
      ∀ p q : Point, p.onCurve → q.onCurve → PointAt (g.pinVal W inv) left p →
        PointAt (g.pinVal W inv) right q → SquareAt (g.pinVal W inv) square p →
        PointAt (g.pinVal W inv) raw.site.retPin (p.add q)))) := do
  let a := {raw with parent := g,parentIndex := inv,child := f.member.group,definition := f.chip}
  let calls ← PointFrame.invocation? fieldIx f.member.group a.childIndex fieldUses mul sqr
  if h : addition a C ix left right square ∧ a.childIndex < f.member.group.invocations then
    return ⟨by
      intro pub W sat layout p q hp hq lhs rhs sq k
      obtain ⟨link,active⟩ := h
      simp only [addition,Bool.and_eq_true,beq_iff_eq,and_assoc] at link
      obtain ⟨valid,size,ret,al,ar,asq⟩ := link
      have l : PointAt (a.child.pinVal W a.childIndex) 1 p := fun i =>
        (blockBit sat valid al (by omega) i).trans (lhs i)
      have r : PointAt (a.child.pinVal W a.childIndex) 511 q := fun i =>
        (blockBit sat valid ar (by omega) i).trans (rhs i)
      have input : Inputs (a.child.pinVal W a.childIndex) (coordinates p) (coordinates q) :=
        ⟨⟨l.reads.1,l.reads.2,r.reads.1,r.reads.2⟩,readsOfBits fun i hi =>
          (blockBit sat valid asq (by omega) ⟨i,hi⟩).trans (sq ⟨i,hi⟩)⟩
      have out := PointFrame.placed sat layout f.member.member active calls f.controls f.result f.slope
        f.formula hp hq input k
      have lane := arithmeticReturn sat valid (i := k.val) (by rw [ret]; exact k.isLt)
      rw [ChildUse.result,evalForm] at lane
      exact lane.trans out⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
