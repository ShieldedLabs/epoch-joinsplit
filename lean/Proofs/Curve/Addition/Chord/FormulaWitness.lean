import Proofs.Curve.Addition.Chord.SquareWitness
import Proofs.Arithmetic.Field.WitnessTrace

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
open PackedAdder Reduction ResidueFold PointFrame PositionalPorts
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (F coordinates)
local instance : NeZero baseModulus := ⟨by decide⟩

open FieldTrace

def FormulaLayout.honestTail (l : FormulaLayout) (b : ChipBody) :=
  l.square+255≤l.start && Forward.check b (l.gate+2044) (l.start+2299) 1530 &&
  (List.range (64*b.packets-(l.gate+3574))).all fun i => gateAt b (l.gate+3574+i) [] [] []

structure HonestProducts (l : FormulaLayout) (z : Nat → Bool) (a d : F×F) (s : F) : Prop where
  args : InputPoints z a d
  den : Reads z 2553 (d.1-a.1)
  slope : Reads z 2808 s
  mult : Reads z 3319 (s*(d.1-a.1))
  square : Reads z l.square (s*s)

private theorem productsOfHonest {l : FormulaLayout} {w : Nat → Bool} {a d : F×F} {s delta : F}
    (p : HonestProducts l w a d s) (dif : Reads w (l.start+1278) delta)
    (mul : Reads w (l.start+1533) (s*delta)) : Products l w := by
  exact ⟨fun x y hx hy => by rw [(PointFrame.same hx p.slope).mp rfl,(PointFrame.same hy p.den).mp rfl];exact p.mult,
    fun x hx => by rw [(PointFrame.same hx p.slope).mp rfl];exact p.square,
    fun x y hx hy => by rw [(PointFrame.same hx p.slope).mp rfl,(PointFrame.same hy dif).mp rfl];exact mul⟩

/-- Construct the complete chord parent, including its guarded slope,
inline or external square, both multiplication return buses, every coordinate
subtraction and selection, and all padding gates. -/
theorem completeParent {b : ChipBody} {c : Controls} {l : FormulaLayout} {out : Bus}
    (controls : c.check b) (sched : controlSchedule b c) (slopeCheck : slopeGates b c)
    (layout : l.check c b out) (square : SquareConstructor b l) (tail : l.honestTail b)
    (w : Nat → Bool) (one : w 0=true) {p q : Point} (hp : p.onCurve) (hq : q.onCurve)
    (left : PointAt w 1 p) (right : PointAt w 511 q) (legal : p≠q ∨ p=.identity) :
    ∃ v, Agree 1021 w v ∧ ∀ z, Agree (l.start+3829) v z → b.LocalHolds z ∧ Products l z ∧
      ∀ k : Fin 510, parity z (out[k.val]?.getD #[]).toList=coordBit (coordinates (p.add q)) k := by
  let a := coordinates p
  let d := coordinates q
  let s := RecoveryJoinSplit.Chord.honestSlope a d
  let I := fun z => HonestProducts l z a d s
  have order := square.ordered
  simp only [FormulaLayout.honestTail,Bool.and_eq_true,decide_eq_true_eq] at tail
  obtain ⟨⟨sqBefore,mux⟩,pad⟩ := tail
  have formula := layout
  simp only [FormulaLayout.check,Bool.and_eq_true,and_assoc] at formula
  obtain ⟨sub1,sub2,sub3,sub4,_,_⟩ := formula
  have initial : Trace b 1021 l.start l.gate w I := by
    obtain ⟨u,ku,old⟩ := completeSlope controls sched slopeCheck w one hp hq left right legal
    obtain ⟨v,kv,next⟩ := square.run u s ((ku 0 (by decide)).symm.trans one) (old u (fun _ _ => rfl)).2.2.2.1
    refine ⟨v,agree_trans ku (agree_lower kv (by decide)),fun z ext => ?_⟩
    have keep := agree_trans kv (agree_lower ext order)
    have wk := agree_trans ku (agree_lower keep (by decide))
    have x : PointAt z 1 p := fun k => (wk _ (by omega)).symm.trans (left k)
    have y : PointAt z 511 q := fun k => (wk _ (by omega)).symm.trans (right k)
    obtain ⟨g0,_,den,sl,ret⟩ := old z keep
    obtain ⟨g1,sq⟩ := next z ext
    refine ⟨fun j hj => ?_,⟨⟨x.reads.1,x.reads.2,y.reads.1,y.reads.2⟩,den,sl,ret,sq⟩⟩
    by_cases lo : j<2300
    · exact g0 j lo
    · exact g1 j (by omega) hj
  let rx := s*s-a.1-d.1
  let dx := a.1-rx
  have v1 := takeSub initial one (by decide) (by omega) sub1 sqBefore (by omega) (s*s) a.1
    (fun _ h => ⟨h.square,h.args.x⟩)
  have v2 := takeSub v1 one (by decide) (by omega) sub2 (by omega) (by omega) (s*s-a.1) d.1
    (fun _ h => ⟨h.2,h.1.args.u⟩)
  have v3 := takeSub v2 one (by decide) (by omega) sub3 (by omega) (by omega) a.1 rx
    (fun _ h => ⟨h.1.1.args.x,h.2⟩)
  have v4 := takeField v3 (by omega) (s*dx)
  have v5 := takeSub v4 one (by decide) (by omega) sub4 (by omega) (by omega) (s*dx) a.2
    (fun _ h => ⟨h.2,h.1.1.1.1.args.y⟩)
  obtain ⟨v,kv,all⟩ := takeMux v5 (by omega) mux
  refine ⟨v,kv,fun z ext => ?_⟩
  obtain ⟨gates,facts⟩ := all z ext
  have info := facts.1.1.1.1.1
  have prod := productsOfHonest info facts.1.1.2 facts.1.2
  have sat : b.LocalHolds z := by
    intro i
    by_cases actual : i.val<l.gate+3574
    · exact gates i.val actual
    · have h := List.all_eq_true.mp pad (i.val-(l.gate+3574)) (List.mem_range.mpr (by have := i.isLt;omega))
      rw [show l.gate+3574+(i.val-(l.gate+3574))=i.val by omega] at h
      exact (gateAt_iff h z).mpr rfl
  have unit := ((kv 0 (by decide)).trans (ext 0 (by omega))).symm.trans one
  exact ⟨sat,prod,sound sat unit controls slopeCheck layout hp hq info.args prod⟩

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
