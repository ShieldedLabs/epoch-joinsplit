import Proofs.Curve.Addition.Selectors
import Proofs.Arithmetic.Residues.Leaf.Majority

namespace Ironwood.R1CS.Circuit.JoinSplit.PointSelectors
open PackedAdder
open ResidueMajority (Expr inv eval_inv)
set_option maxRecDepth 8192

/-- An AND tree as stored in the three sparse matrices. The leaves record
exactly which input bits or coordinate differences the product tests. -/
inductive ProductTree
  | leaf (bits : Expr)
  | branch (gate pin : Nat) (left right : ProductTree)
  deriving Inhabited

namespace ProductTree
def output : ProductTree → Expr | .leaf f => f | .branch _ p _ _ => [p]
def leaves : ProductTree → List Expr | .leaf f => [f] | .branch _ _ l r => l.leaves ++ r.leaves
def check (b : ChipBody) : ProductTree → Bool
  | .leaf _ => true
  | .branch e p l r => gateAt b e l.output r.output [p] && l.check b && r.check b

theorem sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (t : ProductTree)
    (ok : t.check b) : parity w t.output = t.leaves.all (parity w) := by
  induction t with
  | leaf f => simp [output,leaves]
  | branch e p l r il ir =>
    obtain ⟨⟨gate,hl⟩,hr⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
    simpa only [output,leaves,List.all_append,← il hl,← ir hr] using (gateAt_sound gate sat).symm

private def pair (b : ChipBody) (e : Nat) : List ProductTree → List ProductTree
  | l::r::rest => .branch e ((b.localC.pins e)[0]?.getD 0) l r :: pair b (e+1) rest
  | tail => tail

private def levels (b : ChipBody) : Nat → Nat → List ProductTree → Option ProductTree
  | _, _, [t] => some t
  | 0, _, _ => none
  | k+1, e, ts => levels b k (e+ts.length/2) (pair b e ts)

/-- Untrusted tree construction. Acceptance checks the leaf list and every gate. -/
def locate (b : ChipBody) (e : Nat) (inputs : List Expr) :=
  levels b 9 e (inputs.map ProductTree.leaf)

def checkLeaves (t : ProductTree) (b : ChipBody) (forms : List Expr) : Bool :=
  t.leaves == forms && t.check b

theorem matches_sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w)
    {t : ProductTree} {fs : List Expr} (h : t.checkLeaves b fs) : parity w t.output = fs.all (parity w) := by
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp h
  exact (t.sound sat ok).trans (congrArg (List.all · (parity w)) (beq_iff_eq.mp eq))
end ProductTree

/-- Negated bit and negated bit difference. The affine unit is pin zero. -/
def zeros (a : Nat) := (List.range 255).map fun k => [0,a+k]
def equal (a b : Nat) := (List.range 255).map fun k => [0,a+k,b+k]
def coordinateWord (w : Nat → Bool) (a : Nat) := decode w (consecutive a) 255

theorem wordBit (w : Nat → Bool) (a : Nat) {i : Nat} (hi : i < 255) :
    (coordinateWord w a).getLsbD i = w (a+i) := by
  simp [coordinateWord,decode_bit _ _ hi,consecutive,parity]

theorem zeros_sound (w : Nat → Bool) (one : w 0 = true) (a : Nat) :
    (zeros a).all (parity w) = decide (coordinateWord w a = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [zeros,List.all_map,List.all_eq_true,List.mem_range,Function.comp_apply,
    parity,one,Bool.xor_false,Bool.true_xor,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [wordBit w a hi,all i hi]
  · intro h i hi
    have b := congrArg (fun v : BitVec 255 => v.getLsbD i) h
    simpa [wordBit w a hi] using b

theorem equal_sound (w : Nat → Bool) (one : w 0 = true) (a b : Nat) :
    (equal a b).all (parity w) = decide (coordinateWord w a = coordinateWord w b) := by
  have cancel (x y : Bool) : ((x ^^ y) = false) ↔ x = y := by cases x <;> cases y <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [equal,List.all_map,List.all_eq_true,List.mem_range,Function.comp_apply,
    parity,one,Bool.xor_false,Bool.true_xor,Bool.not_eq_true',cancel,decide_eq_true_eq]
  constructor
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa [wordBit w a hi,wordBit w b hi] using all i hi
  · intro h i hi
    simpa only [wordBit w a hi,wordBit w b hi] using congrArg (fun v : BitVec 255 => v.getLsbD i) h

structure Controls where
  leftZero : ProductTree
  rightZero : ProductTree
  sameX : ProductTree
  sameY : ProductTree
  zeroY : ProductTree
  sameNonzeroPin : Nat
  verticalPin : Nat
  finitePin : Nat
  activePin : Nat

namespace Controls

def check (c : Controls) (b : ChipBody) (t : Tail) : Bool :=
  c.leftZero.checkLeaves b (zeros 1 ++ zeros 256) && c.rightZero.checkLeaves b (zeros 511 ++ zeros 766) &&
  c.sameX.checkLeaves b (equal 1 511) && c.sameY.checkLeaves b (equal 256 766) && c.zeroY.checkLeaves b (zeros 256) &&
  gateAt b 1780 c.sameY.output (inv c.zeroY.output) [c.sameNonzeroPin] &&
  gateAt b 1781 c.sameX.output (inv [c.sameNonzeroPin]) [c.verticalPin] &&
  gateAt b 1782 (inv c.leftZero.output) (inv c.rightZero.output) [c.finitePin] &&
  gateAt b 1783 [c.finitePin] (inv [c.verticalPin]) [c.activePin] &&
  t.leftIdentity.toList == c.leftZero.output && t.rightIdentity.toList == c.rightZero.output &&
  t.vertical.toList == [c.verticalPin]

def locate (b : ChipBody) : Option Controls := do
  return ⟨← ProductTree.locate b 0 (zeros 1 ++ zeros 256),
    ← ProductTree.locate b 509 (zeros 511 ++ zeros 766), ← ProductTree.locate b 1018 (equal 1 511),
    ← ProductTree.locate b 1272 (equal 256 766), ← ProductTree.locate b 1526 (zeros 256),
    ← (b.localC.pins 1780)[0]?, ← (b.localC.pins 1781)[0]?,
    ← (b.localC.pins 1782)[0]?, ← (b.localC.pins 1783)[0]?⟩

structure Conditions (w : Nat → Bool) (t : Tail) (c : Controls) : Prop where
  leftZero : parity w t.leftIdentity.toList = decide (coordinateWord w 1 = 0 ∧ coordinateWord w 256 = 0)
  rightZero : parity w t.rightIdentity.toList = decide (coordinateWord w 511 = 0 ∧ coordinateWord w 766 = 0)
  sameX : parity w c.sameX.output = decide (coordinateWord w 1 = coordinateWord w 511)
  vertical : parity w t.vertical.toList = decide (coordinateWord w 1 = coordinateWord w 511 ∧
    ¬ (coordinateWord w 256 = coordinateWord w 766 ∧ coordinateWord w 256 ≠ 0))
  active : w c.activePin = (!parity w t.leftIdentity.toList && !parity w t.rightIdentity.toList &&
    !parity w t.vertical.toList)

/-- The five control trees and their four final gates suffice to determine
the branch flags before the slope and coordinate gates are filled. -/
theorem fromControlGates {c : Controls} {t : Tail} {b : ChipBody} {w : Nat → Bool}
    (one : w 0 = true) (cert : c.check b t)
    (tree : ∀ node ∈ [c.leftZero,c.rightZero,c.sameX,c.sameY,c.zeroY], ∀ fs,
      node.checkLeaves b fs = true → parity w node.output = fs.all (parity w))
    (gate : ∀ e < 1784, ∀ {a p d}, gateAt b e a p d = true →
      (parity w a && parity w p) = parity w d) : Conditions w t c := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at cert
  obtain ⟨l,r,x,y,z,sy,v,f,a,lc,rc,vc⟩ := cert
  have lhs := tree c.leftZero (by simp) _ l
  have rhs := tree c.rightZero (by simp) _ r
  have xx := tree c.sameX (by simp) _ x
  have yy := tree c.sameY (by simp) _ y
  have zero := tree c.zeroY (by simp) _ z
  simp only [List.all_append,zeros_sound w one, equal_sound w one] at lhs rhs xx yy zero
  have hs := (gate 1780 (by decide) sy).symm
  have hv := (gate 1781 (by decide) v).symm
  have hf := (gate 1782 (by decide) f).symm
  have ha := (gate 1783 (by decide) a).symm
  simp only [eval_inv w one,parity,Bool.xor_false] at hs hv hf ha
  constructor
  · simpa only [lc,Bool.decide_and] using lhs
  · simpa only [rc,Bool.decide_and] using rhs
  · exact xx
  · simp only [vc,parity,Bool.xor_false,hv,hs,xx,yy,zero,Bool.decide_and,decide_not]
  · simp only [lc,rc,vc,parity,Bool.xor_false,ha,hf]
theorem sound {c : Controls} {t : Tail} {b : ChipBody} {w : Nat → Bool}
    (one : w 0 = true) (sat : b.LocalHolds w) (cert : c.check b t) : Conditions w t c :=
  fromControlGates one cert (fun _ _ _ h => ProductTree.matches_sound sat h)
    (fun _ _ _ _ _ h => gateAt_sound h sat)

end Controls
end Ironwood.R1CS.Circuit.JoinSplit.PointSelectors
