import Proofs.Curve.FixedBase.Placement
import Proofs.Curve.Addition.ValidatedAddWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.PallasGroup
open RecoveryJoinSplit.PointAddition (coordinates)
open ParameterCheck PositionalPorts PackedAdder PointFrame ChordFrame
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters

private theorem baseNonzero (base : Fin 4) : generator base≠0 := by
  have finite : RecoveryJoinSplit.Orchard.finiteCurvePoint ((bases RecoveryJoinSplit.Orchard.parameters).get base) := by
    obtain ⟨s,n,i,r,_⟩ := RecoveryJoinSplit.Orchard.fixedBasesOnCurve
    fin_cases base <;> first | exact s | exact i | exact r | exact n
  intro zero
  have eqn : (bases RecoveryJoinSplit.Orchard.parameters).get base=.identity := by
    rw [← show forget (generator base)=(bases RecoveryJoinSplit.Orchard.parameters).get base from forget_lift ..,zero]
    rfl
  simp only [eqn,RecoveryJoinSplit.Orchard.finiteCurvePoint] at finite

/-- Every eight-bit window that uses a chord has either a zero digit or
a coefficient strictly exceeding the whole lower prefix below the group order. -/
theorem chordLegal {width j : Nat} (hw : width=4 ∨ width=8) (hj : j<count width)
    (short : resultBits width j≠765) (base : Fin 4) (w : Nat → Bool) :
    entry width j base w≠prefixPoint width j base w ∨ entry width j base w=.identity := by
  have wide : width=8 ∧ j+1<count width := by
    by_contra! bad
    rcases hw with rfl|rfl <;> simp_all [resultBits]
  obtain ⟨rfl,early⟩ := wide
  have bound : j<31 := by change j+1<32 at early;omega
  have full : bits 8 j=8 := by unfold bits;omega
  let d := scalar w / 2^(8*j)%2^8
  let lo := scalar w % 2^(8*j)
  have digit : d<256 := Nat.mod_lt _ (by decide)
  have low : lo<2^(8*j) := Nat.mod_lt _ (by positivity)
  have coeff : coefficient 8 j (scalar w)=d*2^(8*j) := by rw [coefficient,full]
  have pre : prefixValue 8 j (scalar w)=lo := by simp [prefixValue,lo,Nat.min_eq_right (by omega : 8*j≤255)]
  by_cases dz : d=0
  · right
    rw [entry,coeff,dz,Nat.zero_mul,zero_nsmul]
    rfl
  · left
    intro eqn
    have forgetInj : Function.Injective forget := by
      rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) same <;> cases same <;> rfl
    apply wideWindowDistinct (generator base) (baseNonzero base) j lo d bound low (by omega) digit
    exact forgetInj (by simpa only [entry,prefixPoint,coeff,pre] using eqn.symm)

def priorPin (width j : Nat) := if j=1 then (windowAt width 0).output else sumPin width (j-1)

theorem FixedFrame.prior {C params width base seed w} {f : Family C params width base} (h : FixedFrame f seed w)
    (hw : width=4 ∨ width=8) (j : Fin (count width)) (positive : 0<j.val) :
    PointAt w (priorPin width j.val) (prefixPoint width j.val base w) := by
  by_cases first : j.val=1
  · have zero : 0<count width := by omega
    simpa only [first,priorPin,ite_true,firstPoint hw] using (h.lookups ⟨0,zero⟩).1
  · have prev := h.accumulators ⟨j.val-1,by have := j.isLt;omega⟩ (by dsimp;omega)
    simpa only [priorPin,ite_eq_right first,show j.val-1+1=j.val by omega] using prev

/-- The two field factors and the 255-bit return in a window addition. -/
structure FactorPins where
  first : Nat
  second : Nat
  result : Nat

def FactorPins.Ready (r : FactorPins) (squared : Bool) (w : Nat → Bool) := ∃ x y : RecoveryJoinSplit.PointAddition.F,
  Reads w r.first x ∧ Reads w r.second y ∧ Reads w r.result (x*(if squared then x else y))

def isSquare (i : Fin 3) := decide (i.val=2)
def addFactors : Fin 3 → FactorPins := ![⟨6896,6641,7407⟩,⟨6896,9195,9450⟩,⟨6896,6896,7662⟩]
def chordFactors (l : FormulaLayout) : Fin 3 → FactorPins :=
  ![⟨2808,2553,3319⟩,⟨2808,l.start+1278,l.start+1533⟩,⟨2808,2808,l.square⟩]

private theorem chordOperands {C} (a : ChordFamily C) {w : Nat → Bool} (gates : a.member.group.body.LocalHolds w)
    (unit : w 0=true) {p q : Point} (hp : p.onCurve) (hq : q.onCurve) (left : PointAt w 1 p)
    (right : PointAt w 511 q) (products : ChordFrame.Products a.l w) :
    ∀ i, (chordFactors a.l i).Ready (isSquare i) w := by
  have args : InputPoints w (coordinates p) (coordinates q) := ⟨left.reads.1,left.reads.2,right.reads.1,right.reads.2⟩
  obtain ⟨s,hs,_⟩ := slopeSum gates unit a.controls a.slope hp hq args products.slopeDen
  have slope := a.slope
  have formula := a.formula
  simp only [ChordFrame.slopeGates,Bool.and_eq_true,and_assoc] at slope
  simp only [FormulaLayout.check,Bool.and_eq_true,and_assoc] at formula
  have den := PointFrame.sub gates unit slope.2.1 args.u args.x
  have rx := PointFrame.sub gates unit formula.2.1 (PointFrame.sub gates unit formula.1 (products.square s hs) args.x) args.u
  have dx := PointFrame.sub gates unit formula.2.2.1 args.x rx
  intro i
  fin_cases i
  · exact ⟨s,_,hs,den,products.slopeDen s _ hs den⟩
  · exact ⟨s,_,hs,dx,products.slopeDiff s _ hs dx⟩
  · exact ⟨s,s,hs,hs,products.square s hs⟩

/-- Both implementations of a fixed-window addition expose the same two
points and sum. A validated-addition frame also consumes the cached x square. -/
structure WindowChild (C : ChipCircuit) (cache : Bool) where
  member : PoseidonProof.GroupMember C
  chip : ChipDef
  resultPin : Nat
  resultBus : chip.output=Array.ofFn (fun k : Fin 510 => #[resultPin+k.val])
  factors : Fin 3 → FactorPins
  make : ∀ (p q : Point), p.onCurve → q.onCurve → (cache=false → p≠q ∨ p=.identity) →
    ∃ v, v 0=true ∧ member.group.body.LocalHolds v ∧ PointAt v 1 p ∧ PointAt v 511 q ∧
      (cache=true → SquareAt v 1021 p) ∧ PointAt v resultPin (p.add q) ∧
      ∀ i, (factors i).Ready (isSquare i) v

def addChild? {C} (a : HonestAddition C) : Option (WindowChild C true) := do
  if out : a.chip.output=Array.ofFn (fun k : Fin 510 => #[a.t.outPin+k.val]) then
    return ⟨a.member,a.chip,a.t.outPin,out,addFactors,by
      intro p q hp hq _
      obtain ⟨v,unit,gates,buses,ret⟩ := a.parent hp hq
      refine ⟨v,unit,gates,pairBits buses.args.x buses.args.y,pairBits buses.args.u buses.args.v,
        fun _ k => readBit buses.args.squareX k.isLt,?_,?_⟩
      · intro k
        simpa [out,Array.getElem?_ofFn,k.isLt,parity] using ret k
      · intro i
        fin_cases i
        · exact ⟨_,_,buses.slope,buses.den,buses.mul⟩
        · exact ⟨_,_,buses.slope,buses.delta,buses.deltaProduct⟩
        · exact ⟨_,_,buses.slope,buses.slope,buses.square⟩⟩
  else none

def chordChild? {C} (a : ChordFamily C) (square : SquareConstructor a.member.group.body a.l) :
    Option (WindowChild C false) := do
  let pin := a.l.start+3319
  if ck : controlSchedule a.member.group.body a.c ∧ a.l.honestTail a.member.group.body ∧
      a.chip.output=Array.ofFn (fun k : Fin 510 => #[pin+k.val]) then
    return ⟨a.member,a.chip,pin,ck.2.2,chordFactors a.l,by
      intro p q hp hq safe
      let u := Reduction.install (Reduction.install (fun _ => true) 1 (pointWord p)) 511 (pointWord q)
      have left : PointAt u 1 p := fun k => by
        simp only [u,Reduction.install,ite_eq_left (show 1+k.val<511 by omega),ite_eq_right (show ¬1+k.val<1 by omega),
          Nat.add_sub_cancel_left,pointWordBit]
      have right : PointAt u 511 q := fun k => by
        simp only [u,Reduction.install,ite_eq_right (show ¬511+k.val<511 by omega),Nat.add_sub_cancel_left,pointWordBit]
      obtain ⟨v,keep,ok⟩ := ChordFrame.completeParent a.controls ck.1 a.slope a.formula square ck.2.1 u rfl hp hq left right (safe rfl)
      obtain ⟨holds,products,ret⟩ := ok v (fun _ _ => rfl)
      refine ⟨v,(keep 0 (by decide)).symm,holds,fun k => (keep _ (by omega)).symm.trans (left k),
        fun k => (keep _ (by omega)).symm.trans (right k),by simp,?_,?_⟩
      · intro k
        simpa [ck.2.2,Array.getElem?_ofFn,k.isLt,parity] using ret k
      · exact chordOperands a holds (keep 0 (by decide)).symm hp hq
          (fun k => (keep _ (by omega)).symm.trans (left k)) (fun k => (keep _ (by omega)).symm.trans (right k)) products⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
