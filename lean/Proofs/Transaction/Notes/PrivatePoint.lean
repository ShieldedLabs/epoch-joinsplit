import Proofs.Curve.Addition.BatchPorts

/-! Decode the two private 32-byte coordinates checked by the input and output
frames. Their unused high bits, field ranges, identity guard and finite curve
equation are all constraints on the caller's own witness values. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (coordinates)
open PointSelectors PackedAdder PoseidonProof PointFrame PositionalPorts RecoveryBlake2
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

structure Site where
  x : Nat
  gate : Nat
  allowIdentity : Bool
  deriving Inhabited

def Site.y (s : Site) := s.x+256
def Site.xx (s : Site) := s.x+1533
def Site.cube (s : Site) := s.x+1788
def Site.rhs (s : Site) := s.x+2556
def Site.yy (s : Site) := s.x+2811
def Site.plusGate (s : Site) := s.gate+1025+(!s.allowIdentity).toNat

private def cubeCall (s : Site) : FieldCall :=
  ⟨.mul,fun i => .pin (if i=0 then s.xx else s.x),s.cube⟩

def Site.check (s : Site) (b : ChipBody) (zero : ProductTree) : Bool :=
  equalityGate b s.gate (s.x+255) none && equalityGate b (s.gate+1) (s.y+255) none &&
  Canonical.check b (s.gate+2) s.x (s.x+512) baseModulus &&
  Canonical.check b (s.gate+259) s.y (s.x+768) baseModulus &&
  zero.checkLeaves b (zeros s.x ++ zeros s.y) &&
  (s.allowIdentity || gateAt b (s.gate+1025) [0] zero.output []) &&
  FieldAdd.checkWith b s.plusGate s.cube (literal 5) (s.x+2043) (s.x+2299) s.rhs baseModulus &&
  (List.range 255).all (fun i => gateAt b (s.plusGate+768+i) (ResidueMajority.inv zero.output)
    [s.yy+i,s.rhs+i] [])

def decoded (x y : F) : Point := if x=0 ∧ y=0 then .identity else .affine x y

def Site.point (s : Site) (w : Nat → Bool) : Point := decoded (natAt w s.x : F) (natAt w s.y : F)

structure Valid (s : Site) (w : Nat → Bool) (p : Point) : Prop where
  highX : w (s.x+255) = false
  highY : w (s.y+255) = false
  x : Reads w s.x (coordinates p).1
  y : Reads w s.y (coordinates p).2
  onCurve : p.onCurve
  finite : s.allowIdentity = false → p ≠ .identity

private theorem canonicalRead {w : Nat → Bool} {pin : Nat} (small : natAt w pin < baseModulus) :
    Reads w pin (natAt w pin : F) := by
  change natAt w pin = _
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt small]

private theorem checkedFinite {s : Site} {b : ChipBody} {w : Nat → Bool} {tree : ProductTree}
    (sat : b.LocalHolds w) (unit : w 0 = true)
    (checked : s.allowIdentity || gateAt b (s.gate+1025) [0] tree.output [])
    (noIdentity : s.allowIdentity=false) : parity w tree.output = false := by
  rw [noIdentity,Bool.false_or] at checked
  simpa [parity,unit] using gateAt_sound checked sat

private theorem curveEq {s : Site} {b : ChipBody} {w : Nat → Bool} {tree : ProductTree}
    (sat : b.LocalHolds w) (unit : w 0 = true)
    (gates : ∀ i < 255, gateAt b (s.plusGate+768+i) (ResidueMajority.inv tree.output) [s.yy+i,s.rhs+i] [])
    (finite : parity w tree.output = false) : natAt w s.yy = natAt w s.rhs := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have g := gateAt_sound (gates i hi) sat
  simp only [ResidueMajority.eval_inv w unit,finite,Bool.not_false,Bool.true_and,parity,Bool.xor_false] at g
  simp only [Canonical.value,decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
  cases h : w (s.yy+i) <;> simpa [h] using g

private theorem pointSound {s : Site} {b : ChipBody} {w : Nat → Bool} {tree : ProductTree}
    (sat : b.LocalHolds w) (unit : w 0 = true) (ok : s.check b tree)
    (xx : natAt w s.xx = ((natAt w s.x : F)*(natAt w s.x : F)).val)
    (cube : natAt w s.cube = ((natAt w s.xx : F)*(natAt w s.x : F)).val)
    (yy : natAt w s.yy = ((natAt w s.y : F)*(natAt w s.y : F)).val) :
    Valid s w (s.point w) := by
  simp only [Site.check,Bool.and_eq_true,and_assoc,List.all_eq_true,List.mem_range] at ok
  obtain ⟨highX,highY,cx,cy,leaves,required,plus,gates⟩ := ok
  have hx := canonicalRead (Canonical.sound sat unit (by decide) cx)
  have hy := canonicalRead (Canonical.sound sat unit (by decide) cy)
  let x : F := natAt w s.x
  let y : F := natAt w s.y
  have htest : parity w tree.output = decide (x=0 ∧ y=0) := by
    simpa only [List.all_append,zeros_sound w unit,PointFrame.zero hx,PointFrame.zero hy,Bool.decide_and] using
      ProductTree.matches_sound sat leaves
  have px := equalityGate_sound highX sat unit
  have py := equalityGate_sound highY sat unit
  change Valid s w (decoded x y)
  by_cases h : x = 0 ∧ y = 0
  · rw [decoded,ite_eq_left h]
    change Reads w s.x x at hx
    change Reads w s.y y at hy
    rw [h.1] at hx
    rw [h.2] at hy
    exact ⟨px,py,hx,hy,trivial,fun no =>
      False.elim (by have f := checkedFinite sat unit required no; simp [h,htest] at f)⟩
  · rw [decoded,ite_eq_right h]
    refine ⟨px,py,hx,hy,?_,by simp⟩
    change y*y = x*x*x+5
    have cv : natAt w s.cube = (x*x*x).val := by simpa only [xx,ZMod.natCast_zmod_val] using cube
    have add := FieldAdd.soundLiteral sat unit (by decide) plus (cv.trans_lt (ZMod.val_lt _)) (by decide)
    have eqn := curveEq sat unit gates (htest.trans (decide_eq_false h))
    apply Fin.ext
    change natAt w s.rhs = (natAt w s.cube + 5) % baseModulus at add
    exact yy.symm.trans (eqn.trans (by rw [add,cv]; rfl))

/-- The certificate fixes the three placed arithmetic invocations before
recovering the independent affine point from the original private coordinates. -/
def verify {C : ChipCircuit} (group : GroupMember C) (s : Site) (inv : Nat) (ix : PortIndex)
    (uses : Array ChildUse) (mul : CertifiedArithmetic C .mul) (sqr : CertifiedArithmetic C .square) :
    Option (PLift (Global C (fun W => let w := group.group.pinVal W inv; Valid s w (s.point w)))) := do
  let b := group.group.body
  let t ← ProductTree.locate b (s.gate+516) (zeros s.x ++ zeros s.y)
  if ok : s.check b t ∧ inv < group.group.invocations then
    let xx ← fieldWitness? ix group.group inv uses (squareCall s.x s.xx) sqr
    let cube ← fieldWitness? ix group.group inv uses (cubeCall s) mul
    let yy ← fieldWitness? ix group.group inv uses (squareCall s.y s.yy) sqr
    return ⟨by
      intro pub W sat layout
      exact pointSound (C.frameHolds_of_checkedPlacement layout sat group.member ok.2) sat.1.2.2.1 ok.1
        (xx.value sat layout (by change 0<1; decide)) (cube.value sat layout (by change 0<1; decide))
        (yy.value sat layout (by change 0<1; decide))⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.PrivatePoint
