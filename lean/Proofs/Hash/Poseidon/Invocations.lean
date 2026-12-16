import Proofs.Arithmetic.Field.Call

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix RecoveryBlake2
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def Op.kind : Op → Arithmetic
  | .square _ => .square | .linear m .. => .matrix m | _ => .mul

def Op.source (o : Op) (s : Cursor) (j : Nat) : Source := match o with
  | .square i => .pin s.regs[i]!
  | .mul i k => .pin (if j=0 then s.regs[i]! else s.regs[k]!)
  | .scale c i => if j=0 then .literal c else .pin s.regs[i]!
  | .linear _ a b c => .pin (if j=0 then s.regs[a]! else if j=1 then s.regs[b]! else s.regs[c]!)
  | .add .. => .literal 0

def Op.indices (o : Op) : List Nat := match o with
  | .square i | .scale _ i => [i] | .mul i j | .add i j => [i,j] | .linear _ i j k => [i,j,k]

def Op.linkAt (o : Op) (s : Cursor) (a : ChildUse) (out : Nat → Nat) : Bool :=
  (o.indices.all (· < s.regs.size) && a.site.retPin == s.pin) && a.typedAt o.kind (o.source s) out

def Op.link (o : Op) (s : Cursor) (a : ChildUse) : Bool := o.linkAt s a o.kind.output

private theorem atRegister (w : Nat → Bool) (s : Cursor) {i : Nat} (hi : i < s.regs.size) :
    (observed w s.regs)[i]! = (natAt w s.regs[i]! : F) := by
  simp [observed,hi]

private theorem primitiveOfWords {o : Op} {w : Nat → Bool} {s : Cursor}
    (idx : o.indices.all (· < s.regs.size)) (words : ∀ j < o.kind.outputs,
      natAt w (s.pin+255*j) = (o.kind.value (fun i => ((o.source s i).read w : F)) j).val) :
    Primitive s w o := by
  cases o with
  | add i j => trivial
  | square i =>
    have m := words 0 (show 0 < 1 by decide)
    simp [Op.indices] at idx
    simpa [Primitive,Matches,Op.results,Op.eval,atRegister w s idx,Op.kind,Op.source,Source.read,Arithmetic.value] using m
  | mul i j =>
    have m := words 0 (show 0 < 1 by decide)
    simp [Op.indices] at idx
    simpa [Primitive,Matches,Op.results,Op.eval,atRegister w s idx.1,atRegister w s idx.2,Op.kind,Op.source,Source.read,Arithmetic.value] using m
  | scale c i =>
    have m := words 0 (show 0 < 1 by decide)
    simp [Op.indices] at idx
    simpa [Primitive,Matches,Op.results,Op.eval,atRegister w s idx,Op.kind,Op.source,Source.read,Arithmetic.value] using m
  | linear m a b c =>
    simp [Op.indices] at idx
    have hv (j : Fin 3) := words j.val (show j.val < 3 from j.isLt)
    simp only [Op.kind,Op.source,Arithmetic.value,Source.read,Fin.ofNat_eq_cast,Fin.cast_val_eq_self] at hv
    apply Array.ext
    · simp [Op.results,Op.eval]
    · intro j hj _
      have lt : j < 3 := by simpa [Op.results] using hj
      have val := hv ⟨j,lt⟩
      interval_cases j <;>
        simpa [Op.results,Op.eval,Op.kind,Op.source,Source.read,Arithmetic.value,
          atRegister w s idx.1,atRegister w s idx.2.1,atRegister w s idx.2.2] using val

theorem primitiveOfCall {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList) {a : ChildUse}
    (group : a.child ∈ C.groups.toList) (active : a.childIndex < a.child.invocations)
    {ix : PortIndex} (wire : a.check C ix) {o : Op} {s : Cursor} (link : o.link s a)
    (family : o.kind.Spec a.child.body) : Primitive s (a.parent.pinVal W a.parentIndex) o := by
  obtain ⟨⟨valid,atPin⟩,typed⟩ := (Bool.and_eq_true_iff.mp link).imp_left Bool.and_eq_true_iff.mp
  apply primitiveOfWords valid
  intro j hj
  rw [←beq_iff_eq.mp atPin]
  exact placedArithmetic sat placed group active wire typed family hj

theorem primitiveOfCallAt {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList) {a : ChildUse}
    (active : a.childIndex < a.child.invocations) {ix : PortIndex} (wire : a.check C ix)
    {o : Op} {s : Cursor} {out : Nat → Nat} (link : o.linkAt s a out)
    (family : o.kind.GlobalAt C a.child out) : Primitive s (a.parent.pinVal W a.parentIndex) o := by
  obtain ⟨⟨valid,atPin⟩,typed⟩ := (Bool.and_eq_true_iff.mp link).imp_left Bool.and_eq_true_iff.mp
  apply primitiveOfWords valid
  intro j hj
  rw [←beq_iff_eq.mp atPin]
  exact placedArithmeticAt sat wire typed (family _ active sat placed) hj

def Op.isAddition : Op → Bool
  | .add .. => true | _ => false

def CallReady (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (inv : Nat)
    (use : Nat → ChildUse) (s : Cursor) (o : Op) : Prop :=
  let a := {use s.child with parent := g,parentIndex := inv}
  a.child ∈ C.groups.toList ∧ a.childIndex < a.child.invocations ∧
    a.check C ix ∧ ∃ out, o.linkAt s a out ∧ o.kind.GlobalAt C a.child out

def PlacedCalls (C : ChipCircuit) (ix : PortIndex) (g : ChipGroup) (inv : Nat)
    (use : Nat → ChildUse) : List Op → Cursor → Prop
  | [],_ => True
  | o::ops,s => (o.isAddition = false → CallReady C ix g inv use s o) ∧
    PlacedCalls C ix g inv use ops (s.next o)

theorem checkedPrimitives {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {g : ChipGroup} {inv : Nat} {ix : PortIndex} {use : Nat → ChildUse} (ops : List Op) (s : Cursor)
    (ok : PlacedCalls C ix g inv use ops s) : Primitives (g.pinVal W inv) ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons o ops ih =>
    refine ⟨?_,ih _ ok.2⟩
    by_cases add : o.isAddition = false
    · obtain ⟨_,active,wire,out,link,family⟩ := ok.1 add
      exact primitiveOfCallAt sat placed active wire link family
    · cases o <;> simp_all [Op.isAddition,Primitive]

theorem program_from_calls {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {g : ChipGroup} (member : g ∈ C.groups.toList) {inv : Nat} (active : inv < g.invocations)
    {ix : PortIndex} {use : Nat → ChildUse} {chip : ChipDef} {p : Program} {inputs : Array F}
    (program : p.check {chip with body := g.body}) (calls : PlacedCalls C ix g inv use p.ops (Cursor.begin p.inputs))
    (input : Matches (g.pinVal W inv) (Cursor.begin p.inputs).regs inputs) (j : Fin 3) :
    natAt (g.pinVal W inv) p.finish.regs[p.result j]! = (p.eval inputs j).val :=
  program_sound program (C.frameHolds_of_checkedPlacement placed sat member active) sat.1.2.2.1 input
    (checkedPrimitives sat placed _ _ calls) j

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
