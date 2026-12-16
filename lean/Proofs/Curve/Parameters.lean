import Circuit.JoinSplit.Group
import Spec.Recovery.Orchard
import Mathlib.Data.List.Iterate
import Proofs.Curve.Group

/-! Recover the complete public parameter record consumed by the exporter from
the fixed Orchard constants and the statement's complete point addition. -/
namespace RecoveryJoinSplit.Orchard
def finiteCurvePoint : Point → Prop
  | .identity => False
  | .affine x y => y.val ≠ 0 ∧ (Point.affine x y).onCurve
instance (p : Point) : Decidable (finiteCurvePoint p) := by
  cases p <;> simp only [finiteCurvePoint,Point.onCurve] <;> infer_instance
theorem fixedBasesOnCurve :
    finiteCurvePoint parameters.spendGenerator ∧ finiteCurvePoint parameters.nullifierGenerator ∧
    finiteCurvePoint parameters.ivkBlinder ∧ finiteCurvePoint parameters.noteBlinder ∧
    finiteCurvePoint parameters.qIvk ∧ finiteCurvePoint parameters.qNote := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem sinsemillaOnCurve : ∀ i, finiteCurvePoint (parameters.sinsemilla i) := by decide
end RecoveryJoinSplit.Orchard

namespace Ironwood.R1CS.Circuit.JoinSplit.ParameterCheck
open RecoveryJoinSplit (Point)
open Function

def pointWord : Point → Nat
  | .identity => 0
  | .affine x y => x.val + (y.val <<< 255)

/-- The third field of a fixed-window entry is the cached square of x. -/
def windowWord (a : Point) : Nat :=
  pointWord a + ((a.extract * a.extract).val <<< 510)

def double (a : Point) := a.add a

def digits (width window : Nat) := 2^(min width (255-width*window))

def window (g : Point) (width w : Nat) : Array Nat :=
  let step := double^[width*w] g
  ((List.iterate (fun a => a.add step) .identity (digits width w)).map windowWord).toArray

theorem windowEntry (g : Point) (width w d : Nat) (hd : d < digits width w) :
    (window g width w)[d]? = some (windowWord
      ((fun (a : Point) => a.add (double^[width*w] g))^[d] .identity)) := by
  simp [window,hd]

open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩

theorem doubleIterate (g : G) (i : Nat) : double^[i] (forget g) = forget ((2^i : Nat) • g) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply',ih,double,← forget_add,← add_smul,pow_succ,Nat.mul_two]

private theorem addIterate (g : G) (d : Nat) :
    (fun (a : Point) => a.add (forget g))^[d] .identity = forget (d • g) := by
  induction d with
  | zero => simp; rfl
  | succ d ih => rw [iterate_succ_apply',ih,← forget_add,succ_nsmul]

/-- Each fixed-window record is exactly the digit's scalar multiple, with
its x-coordinate square cached in the high 255 bits. -/
theorem windowScalar (g : G) (width w d : Nat) (hd : d < digits width w) :
    (window (forget g) width w)[d]? =
      some (windowWord (forget ((d * 2^(width*w)) • g))) := by
  rw [windowEntry _ _ _ _ hd,doubleIterate,addIterate,mul_smul]

private def windows (g : Point) (width : Nat) :=
  Array.ofFn fun i : Fin ((255+width-1)/width) => window g width i.val

private def basePoints (p : RecoveryJoinSplit.Parameters) := Array.ofFn p.sinsemilla

/-- Keep each power-of-two table to reuse when forming the next position. -/
def powers (p : RecoveryJoinSplit.Parameters) (n : Nat) :=
  (List.iterate (fun xs => xs.map double) (basePoints p) n).toArray

private theorem power_get (xs : Array Point) (i : Nat) (d : Nat) :
    (((fun a : Array Point => a.map double)^[i] xs)[d]?) = xs[d]?.map (double^[i]) := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [iterate_succ_apply',Array.getElem?_map,h,Option.map_map]
    rw [iterate_succ']

theorem powerEntry (p : RecoveryJoinSplit.Parameters) (i n : Nat) (hi : i < n) (d : Fin 1024) :
    ((powers p n)[i]?.bind (·[d.val]?)) = some (double^[i] (p.sinsemilla d)) := by
  simp [powers,hi,power_get,basePoints,d.isLt]

def positionTables (p : RecoveryJoinSplit.Parameters) :
    Array (Array Nat) × Array (Array Nat) := Id.run do
  let tables := powers p 109
  let start := fun (q : Point) (n : Nat) =>
    let top := double^[n] q
    tables[n-1]!.map fun a => pointWord (top.add a)
  return (tables.map (·.map pointWord), #[start p.qIvk 51, start p.qNote 109])

def bases (p : RecoveryJoinSplit.Parameters) : Vector Point 4 :=
  #v[p.spendGenerator,p.ivkBlinder,p.noteBlinder,p.nullifierGenerator]

/-- Independent reference for the fields of the circuit exporter. Four- and
eight-bit windows both stop after scalar bit 254. -/
def reference (p : RecoveryJoinSplit.Parameters) (width : Nat) (positional : Bool) : Parameters :=
  let tables := if positional then positionTables p else (#[],#[])
  { s := (basePoints p).map pointWord, qIvk := pointWord p.qIvk, qNote := pointWord p.qNote
    fixedTables := (bases p).toArray.map
      (fun g => windows g width)
    rounds := Array.ofFn fun k : Fin 192 => (p.roundConstant ⟨k.val/3,by omega⟩ ⟨k.val%3,by omega⟩).val
    mds := Array.ofFn fun k : Fin 9 => (p.mds ⟨k.val/3,by omega⟩ ⟨k.val%3,by omega⟩).val
    positions := tables.1, starts := tables.2 }

private def equal (a b : Parameters) : Bool :=
  a.s == b.s && a.qIvk == b.qIvk && a.qNote == b.qNote && a.fixedTables == b.fixedTables &&
    a.rounds == b.rounds && a.mds == b.mds && a.positions == b.positions && a.starts == b.starts

def check (a : Parameters) (width : Nat) (positional : Bool) :=
  equal a (reference RecoveryJoinSplit.Orchard.parameters width positional)

/-- An accepted exporter record agrees on every field with the independently
specified tables, including all cached squares and position-specific entries. -/
theorem check_iff (a : Parameters) (width : Nat) (positional : Bool) :
    check a width positional ↔ a = reference RecoveryJoinSplit.Orchard.parameters width positional := by
  unfold check
  generalize reference RecoveryJoinSplit.Orchard.parameters width positional = b
  cases a; cases b
  simp [equal,and_assoc]

/-- A table selected from the actual exporter parameters, including its short last
window, returns the independently computed packed point for every legal digit. -/
theorem checkedWindow {a : Parameters} {width : Nat} {positional : Bool}
    (ok : check a width positional) (base : Fin 4) (w : Fin ((255+width-1)/width))
    (d : Nat) (hd : d < digits width w.val) :
    ((a.fixedTables[base.val]?.bind (·[w.val]?)).bind (·[d]?)) =
      some (windowWord ((fun (q : Point) => q.add (double^[width*w.val]
        ((bases RecoveryJoinSplit.Orchard.parameters).get base)))^[d] .identity)) := by
  rw [(check_iff ..).mp ok]
  simp [reference,base.isLt]
  simp only [windows,Array.getElem?_ofFn,dite_eq_left w.isLt,Option.bind_some]
  exact windowEntry _ _ _ _ hd

end Ironwood.R1CS.Circuit.JoinSplit.ParameterCheck
