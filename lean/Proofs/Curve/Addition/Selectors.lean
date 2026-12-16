import Proofs.Arithmetic.Binary.PackedAdder
import Circuit.Builder

namespace Ironwood.R1CS.Circuit.JoinSplit.PointSelectors
open PackedAdder
set_option maxRecDepth 8192

/-- The three final multiplexers in the validated addition frame work on both
255-bit coordinates. Each control is a parity form in that invocation. -/
structure Tail where
  gate : Nat
  vertical : Form
  rightIdentity : Form
  leftIdentity : Form
  formulaBits : Bus
  finitePin : Nat
  leftPin : Nat
  outPin : Nat

def mux (b : ChipBody) (eqn pin : Nat) (control x y : List Nat) : Bool :=
  gateAt b eqn control (x ++ y) ([pin] ++ x)

theorem mux_sound (b : ChipBody) {eqn pin control x y} {w : Nat → Bool}
    (sat : b.LocalHolds w) (ok : mux b eqn pin control x y) :
    w pin = if parity w control then parity w y else parity w x := by
  have g := gateAt_sound ok sat
  simp only [parity_append,parity,Bool.xor_false] at g
  revert g
  cases parity w control <;> cases parity w x <;> cases parity w y <;> cases w pin <;> decide

def Tail.formulaBit (t : Tail) (k : Nat) := (t.formulaBits[k]?.getD #[]).toList

private def Tail.checkBit (t : Tail) (b : ChipBody) (k : Nat) : Bool :=
  mux b (t.gate+k) (t.finitePin+k) t.vertical.toList (t.formulaBit k) [] &&
  mux b (t.gate+510+k) (t.leftPin+k) t.rightIdentity.toList [t.finitePin+k] [1+k] &&
  mux b (t.gate+1020+k) (t.outPin+k) t.leftIdentity.toList [t.leftPin+k] [511+k]

def Tail.check (t : Tail) (b : ChipBody) (out : Bus) : Bool :=
  t.formulaBits.size == 510 && out == Array.ofFn (fun k : Fin 510 => #[t.outPin+k.val]) &&
  (List.range 510).all (t.checkBit b)

/-- Every checked return bit is the appropriate input coordinate, zero, or a
bit of the ordinary affine formula, for any assignment satisfying the gates. -/
theorem Tail.sound {t : Tail} {b : ChipBody} {out : Bus} (ok : t.check b out)
    {w : Nat → Bool} (sat : b.LocalHolds w) (k : Fin 510) :
    parity w (out[k.val]?.getD #[]).toList =
      if parity w t.leftIdentity.toList then w (511+k.val)
      else if parity w t.rightIdentity.toList then w (1+k.val)
      else if parity w t.vertical.toList then false else parity w (t.formulaBit k.val) := by
  simp only [Tail.check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨_,rfl⟩,checks⟩ := ok
  have g := checks k.val (List.mem_range.mpr k.isLt)
  simp only [Tail.checkBit,Bool.and_eq_true] at g
  obtain ⟨⟨v,r⟩,l⟩ := g
  have h₀ := mux_sound b sat v
  have h₁ := mux_sound b sat r
  have h₂ := mux_sound b sat l
  simp only [Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some,
    parity,Bool.xor_false] at h₀ h₁ h₂ ⊢
  rw [h₂,h₁,h₀]

/-- The hint stream locates candidate pins. Acceptance always checks the
sparse equations and the declared output pins of the compiled definition. -/
def locate (d : ChipDef) : Option Tail := do
  let selectors := d.steps.filterMap fun
    | .mux pin dir x _ => if x.size = 510 then some (pin,dir,x) else none
    | _ => none
  let some (finite,vertical,formulaBits) := selectors[selectors.size-3]? | none
  let some (left,rightIdentity,_) := selectors[selectors.size-2]? | none
  let some (out,leftIdentity,_) := selectors[selectors.size-1]? | none
  for e in [:64*d.body.packets] do
    if d.body.localA.pins e == vertical then
      let t : Tail := ⟨e,vertical,rightIdentity,leftIdentity,formulaBits,finite,left,out⟩
      if t.check d.body d.output then return t
  none

end Ironwood.R1CS.Circuit.JoinSplit.PointSelectors
