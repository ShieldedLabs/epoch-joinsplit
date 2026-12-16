import Proofs.Curve.Addition.Chord.FormulaWitness
import Proofs.Arithmetic.Residues.Witness.ProductFrame

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
open PackedAdder Reduction PointFrame PositionalPorts ResidueIdentity
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (F coordinates)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

/-- A concrete assignment for the called field operation, including its unit
pin and every input and return copy lane linking it with its caller. -/
structure ProductConnection (d : ChipDef) (sq : Bool) (w : Nat → Bool) (first second ret : Nat)
    (child : Nat → Bool) : Prop where
  holds : d.body.LocalHolds child
  unit : child 0=true
  left : ∀ k : Fin 255, child (1+k.val)=w (first+k.val)
  right : sq=false → ∀ k : Fin 255, child (256+k.val)=w (second+k.val)
  output : ∀ k : Fin 255, parity child (d.output[k.val]?.getD #[]).toList=w (ret+k.val)

theorem connectProduct {d : ChipDef} {sq : Bool} (c : ProductFrame d sq) {w : Nat → Bool}
    {first second ret : Nat} {a b : F} (ha : Reads w first a) (hb : Reads w second b)
    (hr : Reads w ret (a*(if sq then a else b))) : ∃ child, ProductConnection d sq w first second ret child := by
  let x := install (fun _ => true) 1 a.val
  let u := install x 256 b.val
  have ax : Reads u 1 a := installField a (install_keep x 256 b.val)
  have bx : Reads u 256 b := installField b (fun _ _ => rfl)
  have unit : u 0=true := rfl
  have aa : ResidueSplit.word u 1 255=a.val := ax
  have bb : ResidueSplit.word u 256 255=b.val := bx
  have right : (if sq then ResidueSplit.word u 1 255 else ResidueSplit.word u 256 255)<PastaResidues.pallas := by
    cases sq <;> simp only [Bool.false_eq_true,↓reduceIte,aa,bb] <;> exact ZMod.val_lt _
  obtain ⟨child,keep,done⟩ := c.complete u unit (aa.trans_lt (ZMod.val_lt _)) right
  obtain ⟨sat,_,result⟩ := done child (fun _ _ => rfl)
  have bound : 256≤productQ sq := by cases sq <;> decide
  refine ⟨child,⟨sat,(keep 0 (by omega)).symm.trans unit,fun k => ?_,fun h k => ?_,fun k => ?_⟩⟩
  · rw [←keep _ (by omega),readBit ax k.isLt,readBit ha k.isLt]
  · subst sq
    rw [←keep _ (by change 256+k.val<511;omega),readBit bx k.isLt,readBit hb k.isLt]
  · have eqn := congrArg (fun v : BitVec 255 => v.getLsbD k.val) result
    simp only [decode_bit _ _ k.isLt,BitVec.getLsbD_ofNat,decide_eq_true k.isLt,Bool.true_and] at eqn
    rw [eqn,readBit hr k.isLt]
    apply congrArg (fun x : Nat => x.testBit k.val)
    cases sq <;> simp only [productValue,Bool.false_eq_true,↓reduceIte,aa,bb] <;> rfl

/-- An admissible pair has compatible complete assignments for the chord and
its two residue multipliers. If a separate residue squarer is used, its gates
and all 510 copy lanes can be satisfied with the same chord assignment. -/
theorem completeWithProducts {b : ChipBody} {c : Controls} {l : FormulaLayout} {out : Bus} {d : ChipDef}
    (controls : c.check b) (sched : controlSchedule b c) (slopeCheck : slopeGates b c)
    (layout : l.check c b out) (square : SquareConstructor b l) (tail : l.honestTail b)
    (mul : ProductFrame d false) (w : Nat → Bool) (one : w 0=true) {p q : Point}
    (hp : p.onCurve) (hq : q.onCurve) (left : PointAt w 1 p) (right : PointAt w 511 q)
    (legal : p≠q ∨ p=.identity) :
    ∃ parent den diff, Agree 1021 w parent ∧ b.LocalHolds parent ∧
      ProductConnection d false parent 2808 2553 3319 den ∧
      ProductConnection d false parent 2808 (l.start+1278) (l.start+1533) diff ∧
      (∀ {sqr : ChipDef}, ProductFrame sqr true → ∃ child, ProductConnection sqr true parent 2808 2808 l.square child) ∧
      ∀ k : Fin 510, parity parent (out[k.val]?.getD #[]).toList=coordBit (coordinates (p.add q)) k := by
  obtain ⟨parent,kept,extend⟩ := completeParent controls sched slopeCheck layout square tail w one hp hq left right legal
  obtain ⟨sat,products,result⟩ := extend parent (fun _ _ => rfl)
  have unit := (kept 0 (by decide)).symm.trans one
  have lp : PointAt parent 1 p := fun k => (kept _ (by omega)).symm.trans (left k)
  have rq : PointAt parent 511 q := fun k => (kept _ (by omega)).symm.trans (right k)
  have args : InputPoints parent (coordinates p) (coordinates q) := ⟨lp.reads.1,lp.reads.2,rq.reads.1,rq.reads.2⟩
  obtain ⟨s,hs,_⟩ := slopeSum sat unit controls slopeCheck hp hq args products.slopeDen
  simp only [slopeGates,Bool.and_eq_true,and_assoc] at slopeCheck
  have den := PointFrame.sub sat unit slopeCheck.2.1 args.u args.x
  simp only [FormulaLayout.check,Bool.and_eq_true,and_assoc] at layout
  have xx := PointFrame.sub sat unit layout.1 (products.square s hs) args.x
  have rx := PointFrame.sub sat unit layout.2.1 xx args.u
  have dx := PointFrame.sub sat unit layout.2.2.1 args.x rx
  obtain ⟨dv,cd⟩ := connectProduct mul hs den (products.slopeDen _ _ hs den)
  obtain ⟨xv,cx⟩ := connectProduct mul hs dx (products.slopeDiff _ _ hs dx)
  exact ⟨parent,dv,xv,kept,sat,cd,cx,fun sq => connectProduct sq hs hs (products.square s hs),result⟩

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
