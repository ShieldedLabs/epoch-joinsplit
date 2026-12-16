import Proofs.Curve.FixedBase.Lookup
import Proofs.Curve.Addition.Ports

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder ParameterCheck RecoveryJoinSplit RecoveryJoinSplit.PallasGroup
open PositionalPorts
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
attribute [local irreducible] Orchard.parameters

def count (width : Nat) := (255+width-1)/width
def bits (width j : Nat) := min width (255-width*j)
def resultBits (width j : Nat) := if width == 8 && j+1 < count width then 510 else 765

/-- Each lookup emits its indicator products and materialized output locally.
A later point addition reserves 510 return pins without adding local gates. -/
def cursor (width : Nat) : Nat → Nat × Nat
  | 0 => (256,0)
  | j+1 =>
    let (pin,gate) := cursor width j
    let size := (2^(bits width j+1)-4) + resultBits width j
    (pin+size+(if j=0 then 0 else 510),gate+size)

def windowAt (width j : Nat) : Window :=
  ⟨bits width j-2,1+width*j,(cursor width j).1,(cursor width j).2,resultBits width j⟩

def name (base : Fin 4) := fixedName (#v[FixedBase.spend,.ivk,.note,.nf].get base)

private theorem shape {width j : Nat} (hw : width=4 ∨ width=8) (hj : j<count width) :
    2 ≤ bits width j ∧ width*j+bits width j ≤ 255 := by
  rcases hw with rfl | rfl <;> simp [count,bits] at * <;> omega

private theorem actualWidth {width j : Nat} (hw : width=4 ∨ width=8) (hj : j<count width) :
    (windowAt width j).width = bits width j := by
  have := (shape hw hj).1
  change bits width j - 2 + 2 = _
  omega

def scalar (w : Nat → Bool) := (decode w (consecutive 1) 255).toNat

def coefficient (width j k : Nat) := (k/2^(width*j)%2^(bits width j)) * 2^(width*j)

theorem digitValue {width j : Nat} (hw : width=4 ∨ width=8) (hj : j<count width) (w : Nat → Bool) :
    ((windowAt width j).digit w).val = scalar w / 2^(width*j) % 2^(bits width j) := by
  have size := actualWidth hw hj
  have bound := (shape hw hj).2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases h : i < bits width j
  · rw [decide_eq_true h,Bool.true_and,← digit_bit _ _ (size ▸ h)]
    simp only [scalar,BitVec.testBit_toNat,decode_bit _ _ (show i+width*j<255 by omega),
      consecutive,parity,Bool.xor_false,windowAt]
    congr 1
    omega
  · rw [decide_eq_false h,Bool.false_and]
    apply Nat.testBit_lt_two_pow
    apply lt_of_lt_of_le ((windowAt width j).digit w).isLt
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem finiteOnCurve {p : Point} (h : Orchard.finiteCurvePoint p) : p.onCurve := by
  cases p with
  | identity => trivial
  | affine _ _ => exact h.2

private theorem baseOnCurve (base : Fin 4) : ((bases Orchard.parameters).get base).onCurve := by
  obtain ⟨s,n,i,r,_⟩ := Orchard.fixedBasesOnCurve
  fin_cases base
  · exact finiteOnCurve s
  · exact finiteOnCurve i
  · exact finiteOnCurve r
  · exact finiteOnCurve n

noncomputable def generator (base : Fin 4) : G := lift _ (baseOnCurve base)

/-- The window values include the selected coordinates and the cached square
where present. Their scalar coefficient uses the caller's own 255 input bits. -/
theorem windowValue {params : Parameters} {width : Nat} {pos : Bool} (ok : ParameterCheck.check params width pos)
    (hw : width=4 ∨ width=8) (base : Fin 4) (j : Fin (count width)) {table : Array Nat}
    (tableAt : params.fixedTables[base.val]?.bind (·[j.val]?) = some table)
    {b : ChipBody} {w : Nat → Bool} (gates : (windowAt width j.val).check b table)
    (sat : b.LocalHolds w) (unit : w 0 = true) (k : Fin (resultBits width j.val)) :
    w ((windowAt width j.val).output+k.val) =
      (windowWord (forget ((coefficient width j.val (scalar w)) • generator base))).testBit k.val := by
  let v := windowAt width j.val
  let d := (v.digit w).val
  have hd : d < digits width j.val := by
    change d < 2^(bits width j.val)
    rw [← actualWidth hw j.isLt]
    exact (v.digit w).isLt
  have entry := checkedWindow ok base j d hd
  rw [tableAt,Option.bind_some] at entry
  have arithmetic := windowScalar (generator base) width j.val d hd
  have mathematical := windowEntry (forget (generator base)) width j.val d hd
  rw [mathematical] at arithmetic
  simp only [generator,forget_lift] at arithmetic
  have out := sound gates sat unit (k := k.val) k.isLt
  change w (v.output+k.val) = (table[d]?.getD 0).testBit k.val at out
  rw [entry,arithmetic] at out
  simpa only [d,v,digitValue hw j.isLt,coefficient,generator,Option.getD_some] using out

def checkBase (b : ChipBody) (params : Parameters) (width : Nat) (base : Fin 4) : Bool :=
  (List.finRange (count width)).all fun j =>
    match params.fixedTables[base.val]?.bind (·[j.val]?) with
    | none => false
    | some table => (windowAt width j.val).check b table

theorem placedWindow {C : ChipCircuit} {g : ChipGroup} {params : Parameters} {width : Nat} {pos : Bool}
    (ok : ParameterCheck.check params width pos) (hw : width=4 ∨ width=8) (base : Fin 4)
    (checked : checkBase g.body params width base) {pub W} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList) (member : g ∈ C.groups.toList)
    {inv : Nat} (active : inv < g.invocations) (j : Fin (count width)) (k : Fin (resultBits width j.val)) :
    let w := g.pinVal W inv
    w ((windowAt width j.val).output+k.val) =
      (windowWord (forget ((coefficient width j.val (scalar w)) • generator base))).testBit k.val := by
  have h := List.all_eq_true.mp checked j (List.mem_finRange j)
  cases t : params.fixedTables[base.val]?.bind (·[j.val]?) with
  | none => simp [t] at h
  | some table =>
    simp only [t] at h
    exact windowValue ok hw base j t h (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 k

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
