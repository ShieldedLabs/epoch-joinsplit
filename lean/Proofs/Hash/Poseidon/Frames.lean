import Proofs.Hash.Poseidon.Program

/-! Verify each ordinary round's field program against its gate addresses,
physical return pins and child call arguments. The primitive interface only
covers multiplication, squaring and the tuned three-coordinate matrix frame. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

structure Cursor where
  regs : Array Nat
  pin : Nat
  gate : Nat
  child : Nat

def Cursor.begin (n : Nat) : Cursor := ⟨(Array.range n).map (fun i => 1+255*i),1+255*n,0,0⟩

def Op.fresh : Op → Nat | .add .. => 768 | o => 255*o.arity
def Op.gates : Op → Nat | .add .. => 768 | _ => 0
def Op.calls : Op → Nat | .add .. => 0 | _ => 1
def Op.results (o : Op) (pin : Nat) : Array Nat := match o with
  | .add .. => #[pin+513]
  | .linear .. => #[pin,pin+255,pin+510]
  | _ => #[pin]

def Cursor.next (s : Cursor) (o : Op) : Cursor :=
  ⟨s.regs ++ o.results s.pin,s.pin+o.fresh,s.gate+o.gates,s.child+o.calls⟩

def Op.arguments (s : Cursor) (o : Op) : ArgBus :=
  let bus := fun (i : Nat) => Array.ofFn (fun k : Fin 255 => Arg.bound #[s.regs[i]!+k.val])
  match o with
  | .square i => bus i
  | .mul i j => bus i ++ bus j
  | .scale c i => ArgBus.const c.val 255 ++ bus i
  | .linear _ i j k => bus i ++ bus j ++ bus k
  | .add .. => #[]

def Op.name : Op → String
  | .square _ => "pallasSquare" | .mul .. | .scale .. => "pallasMul" | .linear .. => "pallasMds"
  | .add .. => ""

def Cursor.checkOp (s : Cursor) (chip : ChipDef) (o : Op) : Bool :=
  match o with
  | .add i j => decide (i < s.regs.size ∧ j < s.regs.size ∧ s.regs[i]!+255 ≤ s.pin ∧ s.regs[j]!+255 ≤ s.pin) &&
    FieldAdd.check chip.body s.gate s.regs[i]! s.regs[j]! s.pin (s.pin+256) (s.pin+513) RecoveryJoinSplit.baseModulus
  | _ => match chip.calls[s.child]? with
    | none => false
    | some site => site.callee == o.name && site.retPin == s.pin && site.retBits == 255*o.arity &&
      site.args == o.arguments s

def checkedOps (chip : ChipDef) : List Op → Cursor → Bool
  | [],_ => true
  | o::os,s => s.checkOp chip o && checkedOps chip os (s.next o)

def Program.finish (p : Program) := p.ops.foldl Cursor.next (Cursor.begin p.inputs)

def Program.check (p : Program) (chip : ChipDef) : Bool :=
  let s := p.finish
  p.inputs*255 == chip.inputBits && checkedOps chip p.ops (Cursor.begin p.inputs) &&
    decide (s.child = chip.calls.size ∧ s.pin = chip.localBits+1 ∧ s.gate ≤ 64*chip.body.packets ∧
      ∀ i, p.result i < s.regs.size) &&
    (List.range (64*chip.body.packets-s.gate)).all (fun i => gateAt chip.body (s.gate+i) [] [] []) &&
    decide (chip.output = Array.ofFn fun i : Fin 765 => #[s.regs[p.result (Fin.ofNat 3 (i.val/255))]!+i.val%255])

def natAt (w : Nat → Bool) (ptr : Nat) := (Canonical.value w ptr).toNat

def Matches (w : Nat → Bool) (refs : Array Nat) (values : Array F) : Prop :=
  refs.map (natAt w) = values.map (·.val)

theorem Matches.get {w r vs} (h : Matches w r vs) {i : Nat} (hi : i < r.size) :
    natAt w r[i]! = vs[i]!.val := by
  have sz := congrArg Array.size h
  simp only [Array.size_map] at sz
  have hj : i < vs.size := sz ▸ hi
  have atI := congrArg (·[i]?) h
  simpa only [Array.getElem?_map,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq,getElem!_pos r i hi,getElem!_pos vs i hj] using atI

def observed (w : Nat → Bool) (regs : Array Nat) : Array F :=
  regs.map fun ptr => (natAt w ptr : F)

theorem Matches.observed {w regs vs} (h : Matches w regs vs) : observed w regs = vs := by
  have cv := congrArg (Array.map (fun (n : Nat) => (n : F))) h
  change (regs.map (fun ptr => (natAt w ptr : F))) = vs
  simpa [Array.map_map,Function.comp_def,ZMod.natCast_zmod_val] using cv

/-- Primitive callee semantics expressed on the caller's operand and return
pins. Local Pallas addition is discharged directly against the parent matrices. -/
def Primitive (s : Cursor) (w : Nat → Bool) (o : Op) := match o with
  | .add .. => True
  | _ => Matches w (o.results s.pin) (o.eval (observed w s.regs))

def Primitives (w : Nat → Bool) : List Op → Cursor → Prop
  | [],_ => True
  | o::os,s => Primitive s w o ∧ Primitives w os (s.next o)

theorem execOp {chip : ChipDef} {o : Op} {s : Cursor} {w vs} (ok : s.checkOp chip o)
    (sat : chip.body.LocalHolds w) (one : w 0 = true) (old : Matches w s.regs vs) (child : Primitive s w o) :
    Matches w (s.next o).regs (vs ++ o.eval vs) := by
  have newReg : Matches w (o.results s.pin) (o.eval vs) := by
    cases o with
    | add i j =>
      obtain ⟨pars,add⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hi,hj,_⟩ := of_decide_eq_true pars
      have av := old.get hi
      have bv := old.get hj
      have left : natAt w s.regs[i]! < RecoveryJoinSplit.baseModulus := av ▸ (vs[i]! : RecoveryJoinSplit.Base).isLt
      have right : natAt w s.regs[j]! < RecoveryJoinSplit.baseModulus := bv ▸ (vs[j]! : RecoveryJoinSplit.Base).isLt
      have h := FieldAdd.sound sat one (by decide : RecoveryJoinSplit.baseModulus ≤ 2^255) add left right
      change natAt w (s.pin+513) = (natAt w s.regs[i]! + natAt w s.regs[j]!) % RecoveryJoinSplit.baseModulus at h
      rw [av,bv] at h
      simpa [Matches,Op.eval,Op.results,ZMod.val_add] using h
    | square i | mul i _ | scale _ i | linear _ i _ _ => simpa only [Primitive,old.observed] using child
  simpa only [Matches,Cursor.next,Array.map_append,old,newReg] using congrArg₂ (· ++ ·) old newReg

theorem execOps {chip : ChipDef} {w : Nat → Bool} (sat : chip.body.LocalHolds w) (one : w 0 = true)
    (ops : List Op) (s : Cursor) (vs : Array F) (ok : checkedOps chip ops s)
    (init : Matches w s.regs vs) (children : Primitives w ops s) :
    Matches w (ops.foldl Cursor.next s).regs (run ops vs) := by
  induction ops generalizing s vs with
  | nil => exact init
  | cons o os ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ih _ _ tail (execOp head sat one init children.1) children.2

theorem program_sound {chip : ChipDef} {p : Program} {w : Nat → Bool} {inputs : Array F}
    (ok : p.check chip) (sat : chip.body.LocalHolds w) (one : w 0 = true)
    (init : Matches w (Cursor.begin p.inputs).regs inputs) (children : Primitives w p.ops (Cursor.begin p.inputs))
    (j : Fin 3) : natAt w p.finish.regs[p.result j]! = (p.eval inputs j).val := by
  simp only [Program.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,ops⟩,_,_,_,indices⟩,_⟩,_⟩ := ok
  exact (execOps sat one p.ops _ inputs ops init children).get (indices j)

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
