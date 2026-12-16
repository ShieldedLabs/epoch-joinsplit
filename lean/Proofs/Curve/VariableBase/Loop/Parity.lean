import Proofs.Curve.VariableBase.Loop.Bases

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
open PackedAdder PointSelectors PointFrame PositionalPorts PoseidonProof
open RecoveryJoinSplit.PallasGroup (G forget)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (combine image)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192

/-- Three multiplexers select zero, the base, its endomorphism, or their sum.
The same controls select the corresponding cached square on the left. -/
structure PickWord where
  low : Nat
  high : Nat
  width : Nat
  first : Nat
  base : Nat
  endo : Nat
  both : Nat

def PickWord.check (s : PickWord) (b : ChipBody) (e : Nat) :=
  (List.range 255).all fun k =>
    mux b (e+k) (s.first+k) [s.low] [] [s.base+k] &&
    mux b (e+s.width+k) (s.first+s.width+k) [s.low] [s.endo+k] [s.both+k] &&
    mux b (e+2*s.width+k) (s.first+2*s.width+k) [s.high] [s.first+k] [s.first+s.width+k]

def PickWord.find (s : PickWord) (b : ChipBody) : Option {e // s.check b e} := Id.run do
  for e in [:64*b.packets] do
    if b.localC.pins e == #[s.first] then
      if ok : s.check b e then return some ⟨e,ok⟩
  return none

theorem PickWord.read {s : PickWord} {b : ChipBody} {e} (h : s.check b e) {w} (sat : b.LocalHolds w)
    (p : G) (f : G → F) (atZero : f 0 = 0)
    (base : Reads w s.base (f p)) (endo : Reads w s.endo (f (image p)))
    (both : Reads w s.both (f (p+image p))) :
    Reads w (s.first+2*s.width) (f (combine ((w s.low).toNat:Int) ((w s.high).toNat:Int) p)) := by
  apply readsOfBits
  intro k hk
  obtain ⟨⟨lo,hi⟩,sel⟩ := (by simpa only [Bool.and_eq_true] using List.all_eq_true.mp h k (List.mem_range.mpr hk))
  have a := mux_sound b sat lo
  have c := mux_sound b sat hi
  have d := mux_sound b sat sel
  simp only [parity,Bool.xor_false] at a c d
  rw [d,a,c,readBit base hk,readBit endo hk,readBit both hk]
  cases w s.low <;> cases w s.high <;> simp [combine,atZero,ZMod.val_zero]

def lx : PickWord := ⟨27664,27730,765,110483,1,4087,4597⟩
def ly : PickWord := ⟨27664,27730,765,110738,256,256,4852⟩
def lxx : PickWord := ⟨27664,27730,765,110993,3321,110228,7659⟩
def rx : PickWord := ⟨27796,27862,510,112778,766,4342,6128⟩
def ry : PickWord := ⟨27796,27862,510,113033,3832,3832,6383⟩

private def xCoord (p : G) : F := (coordinates (forget p)).1
private def yCoord (p : G) : F := (coordinates (forget p)).2
private def xxCoord (p : G) : F := xCoord p * xCoord p

/-- The final complete addition returns exactly the four parity corrections,
using the signed bases and the checked square of the selected left operand. -/
def parity {C} (o : Ops C) (g : GroupMember C) (inv : Nat) : Option (PLift (Global C fun W =>
    ∀ p n : G, Seeds (g.group.pinVal W inv) p n →
      PointAt (g.group.pinVal W inv) 114308 (forget (FourWindows.correction p n (g.group.pinVal W inv))))) := do
  let b := g.group.body
  let cx ← lx.find b
  let cy ← ly.find b
  let cxx ← lxx.find b
  let nx ← rx.find b
  let ny ← ry.find b
  let fpSq ← fieldWitness? o.ix g.group inv (o.uses inv) (squareCall 4087 110228) o.sq
  let sum ← add o g.group inv (.word 112013) (.word 113798) 112523 114308
  if hi : inv<g.group.invocations then
    return ⟨by
      intro pub W sat placement p n s
      let w := g.group.pinVal W inv
      have gates := C.frameHolds_of_checkedPlacement placement sat g.member hi
      have xp := PickWord.read cx.prop gates p xCoord rfl s.pRead.1 s.fp.1 s.ap.1
      have yp := PickWord.read cy.prop gates p yCoord rfl s.pRead.2 s.fp.2 s.ap.2
      have xn := PickWord.read nx.prop gates n xCoord rfl s.nRead.1 s.fn.1 s.bp.1
      have yn := PickWord.read ny.prop gates n yCoord rfl s.nRead.2 s.fn.2 s.bp.2
      have sq := DoubleAddFrame.sqRead sat placement fpSq _ s.fp.1
      have xx := PickWord.read cxx.prop gates p xxCoord (mul_zero _) (readsOfBits (fun i h => s.pp ⟨i,h⟩)) sq
        (readsOfBits (fun i h => s.apSq ⟨i,h⟩))
      exact sum.down sat placement _ _ ⟨xp,yp⟩ ⟨xn,yn⟩ (fun i => readBit xx i.isLt)⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
