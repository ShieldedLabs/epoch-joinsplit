import Proofs.Curve.FixedBase.Steps
import Proofs.Curve.Addition.DoubleAdd.Second

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PackedAdder Reduction PointFrame PointSelectors FieldTrace PoseidonProof PositionalPorts FixedLookup
open RecoveryJoinSplit.PointAddition (coordinates denominator honestSlope)
open RecoveryJoinSplit (baseModulus Point)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def lastRun (b : ChipBody) :=
  Forward.check b 34230 35896 255 && Forward.check b 61813 63616 1530 &&
    (List.range (64*b.packets-63343)).all (fun i => gateAt b (63343+i) [] [] [])

def diff (a q : Pair) := nextSlope q (honestSlope a q) (slopeTwo a q)

def prodPins : Fin 3 → FactorPins :=
  ![⟨4595,4340,5107⟩,⟨35130,34875,35641⟩,⟨36407,62595,62850⟩]

private theorem fromZeroPrefix {b : ChipBody} {z : Nat → Bool} {a q} (ok : fromZero b)
    (sat : PrefixHolds b z 34485) (h : Later z a q) :
    Reads z 35896 (if q.2=0 then 0 else honestSlope a q) := by
  apply readsOfBits
  intro i hi
  have g := (gateAt_iff (List.all_eq_true.mp ok i (List.mem_range.mpr hi)) z).mp (sat (34230+i) (by omega))
  have hi' : z (35896+i)=if parity z [0,1783] then z (4595+i) else false := by
    simp only [parity_append,parity,Bool.xor_false,Bool.false_xor] at g ⊢
    revert g
    cases z 0 <;> cases z 1783 <;> cases z (4595+i) <;> cases z (35896+i) <;> decide
  rw [hi',h.finite,readBit h.slope hi]
  by_cases eq : q.2=0 <;> simp [eq,ZMod.val_zero]

private theorem mult {w i j k a d} (x : Reads w i a) (y : Reads w j d) (z : Reads w k (a*d)) :
    DoubleAddFrame.Multiplies w i j k := by
  intro p q left right
  rw [(same left x).mp rfl,(same right y).mp rfl]
  exact z

private theorem sqr {w i k a} (x : Reads w i a) (z : Reads w k (a*a)) : DoubleAddFrame.Squares w i k := by
  intro p left
  rw [(same left x).mp rfl]
  exact z

theorem finish {b : ChipBody} {a q} {w : Nat → Bool} (unit : w 0=true) (run : lastRun b) (ok : lastGates b)
    (square : Square b 36407 36662 34996 61317 59769)
    (tr : Trace b 1276 35896 34230 w (fun z => Later z a q)) :
    ∃ v, Agree 1276 w v ∧ b.LocalHolds v ∧ Later v a q ∧ Products v ∧ ∀ i, (prodPins i).Ready false v := by
  simp only [lastRun,Bool.and_eq_true,and_assoc] at run
  simp only [lastGates,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨mux,minus,sub1,sub2,sub3,sub4⟩ := ok
  have first : Trace b 1276 36151 34485 w
      (fun z => Later z a q ∧ Reads z 35896 (if q.2=0 then 0 else honestSlope a q)) :=
    (takeMux tr (by decide) run.1).map fun _ sat h => ⟨h,fromZeroPrefix mux sat h⟩
  let d := diff a q
  have sub := takeSub first unit (by decide) (by decide) minus (by decide) (by decide)
    (slopeTwo a q) (if q.2=0 then 0 else honestSlope a q) (fun _ h => ⟨h.1.slopeSum,h.2⟩)
  have sq := takeSquare sub unit (by decide) (by decide) square (by decide) d (fun _ h => h.2)
  have left := takeSub sq unit (by decide) (by decide) sub1 (by decide) (by decide)
    (d*d) (interim a q) (fun _ h => ⟨h.2,h.1.1.1.mid⟩)
  have right := takeSub left unit (by decide) (by decide) sub2 (by decide) (by decide)
    (d*d-interim a q) a.1 (fun _ h => ⟨h.2,h.1.1.1.1.src.x⟩)
  let dx := a.1-(d*d-interim a q-a.1)
  have gap := takeSub right unit (by decide) (by decide) sub3 (by decide) (by decide)
    a.1 (d*d-interim a q-a.1) (fun _ h => ⟨h.1.1.1.1.1.src.x,h.2⟩)
  have prod := takeField gap (by decide) (d*dx)
  have last := takeSub prod unit (by decide) (by decide) sub4 (by decide) (by decide)
    (d*dx) a.2 (fun _ h => ⟨h.2,h.1.1.1.1.1.1.1.src.y⟩)
  obtain ⟨v,keep,done⟩ := takeMux last (by decide) run.2.1
  obtain ⟨sat,h⟩ := done v (fun _ _ => rfl)
  have e := h.1.1.1.1.1.1.1.1
  have slope : Reads v 36407 d := h.1.1.1.1.1.1.2
  have delta : Reads v 62595 dx := h.1.1.2
  have result : Reads v 62850 (d*dx) := h.1.2
  refine ⟨v,keep,?_,e,⟨mult e.slope e.den e.mult,sqr e.squareArg e.sq,
    mult e.slopeSum e.denominatorTwo e.product,sqr slope h.1.1.1.1.1.2,mult slope delta result⟩,?_⟩
  · intro i
    by_cases lo : i.val<63343
    · exact sat _ lo
    · have g := List.all_eq_true.mp run.2.2 (i.val-63343) (List.mem_range.mpr (by have := i.isLt;omega))
      rw [show 63343+(i.val-63343)=i.val by omega] at g
      exact (gateAt_iff g v).mpr rfl
  · intro i
    fin_cases i
    · exact ⟨_,_,e.slope,e.den,e.mult⟩
    · exact ⟨_,_,e.slopeSum,e.denominatorTwo,e.product⟩
    · exact ⟨_,_,slope,delta,result⟩

structure Writer {C} (f : Family C) : Prop where
  early : firstRun f.group.group.body f.trees
  middle : secondRun f.group.group.body f.trees
  late : lastRun f.group.group.body
  x : Square f.group.group.body 5362 5617 4087 30272 28860
  y : Square f.group.group.body 36407 36662 34996 61317 59769

def writer? {C} (f : Family C) : Option (PLift (Writer f)) := do
  let b := f.group.group.body
  let x ← square? b 5362 5617 4087 30272 28860 f.sq1.val
  let y ← square? b 36407 36662 34996 61317 59769 f.sq2.val
  if ok : firstRun b f.trees ∧ secondRun b f.trees ∧ lastRun b then
    return ⟨⟨ok.1,ok.2.1,ok.2.2,x.down,y.down⟩⟩
  else none

theorem Writer.complete {C} {f : Family C} (r : Writer f) {p q : Point} (hp : p.onCurve) (hq : q.onCurve)
    {w : Nat → Bool} (unit : w 0=true) (src : InputPoints w (coordinates p) (coordinates q))
    (cache : Reads w 1021 (triple ((coordinates q).1*(coordinates q).1))) :
    ∃ v, Agree 1276 w v ∧ f.group.group.body.LocalHolds v ∧ (∀ j, (prodPins j).Ready false v) ∧
      PointAt v 64636 ((p.add q).add p) := by
  have start := slopeTrace f.control r.early f.first unit src cache
  have mid := middleTrace f.control r.middle f.next r.x unit start
  have next := secondTrace r.middle f.next unit mid
  obtain ⟨v,keep,sat,h,prod,inputs⟩ := finish unit r.late f.last r.y next
  refine ⟨v,keep,sat,inputs,fun k => ?_⟩
  have result := sound sat h.unit f.control f.first f.next f.last f.outputs prod p q hp hq h.src h.cache k
  have out := beq_iff_eq.mp (Bool.and_eq_true_iff.mp f.outputs).1
  rw [out,Array.getElem?_ofFn,dite_eq_left k.isLt] at result
  simpa only [Option.getD_some,parity,Bool.xor_false] using result

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
