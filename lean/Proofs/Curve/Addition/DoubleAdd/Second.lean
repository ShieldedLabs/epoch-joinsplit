import Proofs.Curve.Addition.DoubleAdd.Squares

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PackedAdder Reduction PointFrame PointSelectors FieldTrace PoseidonProof PositionalPorts
open RecoveryJoinSplit.PointAddition (coordinates numerator denominator honestSlope)
open RecoveryJoinSplit (baseModulus Point)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def secondRun (b : ChipBody) (t : Trees) :=
  Forward.check b 29882 31294 255 && Forward.check b 30137 31549 256 && t.rx.gatesBefore 30393 &&
    Forward.check b 33208 34620 255 && Forward.check b 33463 34875 255

def interim (a q : Pair) := rx a q (honestSlope a q)
def squareOne (a q : Pair) :=
  let x := firstInput a q (honestSlope a q)
  x*x
def numTwo (a q : Pair) := if decide (q.2≠0) then a.2+a.2 else triple (squareOne a q)
def denTwo (a q : Pair) := if decide (q.2≠0) then a.1-interim a q else a.2+a.2
def slopeTwo (a q : Pair) := numTwo a q / denTwo a q

structure Middle (w : Nat → Bool) (a q : Pair) : Prop extends Stage w a q where
  sq : Reads w 5872 (squareOne a q)
  mid : Reads w 31294 (interim a q)
  live : w 31804=true → denTwo a q≠0

theorem secondActive {b : ChipBody} {t : Trees} {z : Nat → Bool} {a q}
    (control : t.check b) (run : secondRun b t) (pre : PrefixHolds b z 30393)
    (src : Start z a q) (mid : Reads z 31294 (interim a q)) (on : z 31804=true) : denTwo a q≠0 := by
  simp only [secondRun,Bool.and_eq_true,and_assoc] at run
  simp only [Trees.check,Bool.and_eq_true,beq_iff_eq,and_assoc] at control
  obtain ⟨_,_,_,_,tr,_,_,_,_,out,_,_,_,_,eqn,act⟩ := control
  have sameR := ProductTree.matchesPrefix pre run.2.2.1 tr
  rw [out,equal_sound z src.unit] at sameR
  have test := ((gateAt_iff eqn z).mp (pre _ (by decide))).symm
  have active := (gateAt_iff act z).mp (pre _ (by decide))
  rw [src.finite,sameR] at test
  simp only [same mid src.src.x] at test
  simp only [parity,Bool.xor_false,src.unit,Bool.true_xor,on,Bool.and_eq_true,Bool.not_eq_true'] at active
  unfold denTwo
  by_cases h : q.2=0
  · simp only [h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
    rw [←two_mul]
    exact mul_ne_zero (by decide) (src.active active.1)
  · simp only [decide_eq_true h,↓reduceIte]
    apply sub_ne_zero.mpr
    intro eq
    simp [parity,h,eq.symm,active.2] at test

theorem middleTrace {b : ChipBody} {t : Trees} (control : t.check b) (run : secondRun b t)
    (gates : secondGates b) (square : Square b 5362 5617 4087 30272 28860)
    {w : Nat → Bool} {a q} (unit : w 0=true) (tr : Trace b 1276 5617 4087 w (fun z => Stage z a q)) :
    Trace b 1276 31805 30393 w (fun z => Middle z a q) := by
  have schedule := run
  simp only [secondRun,Bool.and_eq_true,and_assoc] at schedule
  simp only [secondGates,Bool.and_eq_true,and_assoc] at gates
  obtain ⟨sub1,sub2,mux,_⟩ := gates
  let f := firstInput a q (honestSlope a q)
  have sq := takeSquare tr unit (by decide) (by decide) square (by decide) f (fun _ h => h.squareArg)
  have l := takeSub sq unit (by decide) (by decide) sub1 (by decide) (by decide)
    (squareOne a q) a.1 (fun _ h => ⟨h.2,h.1.src.x⟩)
  have r := takeSub l unit (by decide) (by decide) sub2 (by decide) (by decide)
    (squareOne a q-a.1) q.1 (fun _ h => ⟨h.2,h.1.1.src.u⟩)
  have pick := takeWordMux r (by decide) mux schedule.1 a.1 (squareOne a q-a.1-q.1) (decide (q.2≠0))
    (fun _ h => ⟨h.1.1.1.src.x,h.2,h.1.1.1.finite⟩)
  apply (takeMux pick (by decide) schedule.2.1).map
  intro z pre h
  have read : Reads z 31294 (interim a q) := by
    by_cases test : q.2=0 <;> simpa [interim,rx,test,squareOne,firstInput] using h.2
  exact ⟨h.1.1.1.1,h.1.1.1.2,read,secondActive control run pre h.1.1.1.1.toStart read⟩

structure Later (w : Nat → Bool) (a q : Pair) : Prop extends Middle w a q where
  denominatorTwo : Reads w 34875 (denTwo a q)
  slopeSum : Reads w 35130 (slopeTwo a q)
  product : Reads w 35641 (slopeTwo a q*denTwo a q)

theorem secondTrace {b : ChipBody} {t : Trees} (run : secondRun b t) (gates : secondGates b)
    {w : Nat → Bool} {a q} (unit : w 0=true)
    (tr : Trace b 1276 31805 30393 w (fun z => Middle z a q)) :
    Trace b 1276 35896 34230 w (fun z => Later z a q) := by
  simp only [secondRun,Bool.and_eq_true,and_assoc] at run
  simp only [secondGates,Bool.and_eq_true,and_assoc] at gates
  obtain ⟨_,_,_,twice,gap,tw,th,num,den,canon,eqn⟩ := gates
  have yy := takeAdd tr unit (by decide) (by decide) twice (by decide) (by decide) a.2 a.2
    (fun _ h => ⟨h.src.y,h.src.y⟩)
  have dx := takeSub yy unit (by decide) (by decide) gap (by decide) (by decide) a.1 (interim a q)
    (fun _ h => ⟨h.1.src.x,h.1.mid⟩)
  let f := squareOne a q
  have twiceX := takeAdd dx unit (by decide) (by decide) tw (by decide) (by decide) f f
    (fun _ h => ⟨h.1.1.sq,h.1.1.sq⟩)
  have tripleX := takeAdd twiceX unit (by decide) (by decide) th (by decide) (by decide) f (f+f)
    (fun _ h => ⟨h.1.1.1.sq,h.2⟩)
  have ns := takeWordMux tripleX (by decide) num run.2.2.2.1 (triple f) (a.2+a.2) (decide (q.2≠0))
    (fun _ h => ⟨h.2,h.1.1.1.2,h.1.1.1.1.finite⟩)
  have ds := takeWordMux ns (by decide) den run.2.2.2.2 (a.2+a.2) (a.1-interim a q) (decide (q.2≠0))
    (fun _ h => ⟨h.1.1.1.1.2,h.1.1.1.2,h.1.1.1.1.1.finite⟩)
  have data : Trace b 1276 35130 33718 w (fun z =>
      Middle z a q ∧ Reads z 34620 (numTwo a q) ∧ Reads z 34875 (denTwo a q)) := by
    apply ds.map; intro z _ h
    exact ⟨h.1.1.1.1.1.1,h.1.2,h.2⟩
  let s := slopeTwo a q
  have sl := takeField data (by decide) s
  have can := takeCanonical sl unit (by decide) (by decide) canon (by decide) s (fun _ h => h.2)
  have prod := takeField can (by decide) (s*denTwo a q)
  have test := takeEquality prod eqn (fun _ _ h on =>
    (same h.2 h.1.1.2.1).mpr (div_mul_cancel₀ _ (h.1.1.1.live on)))
  exact test.map (fun _ _ h => ⟨h.1.1.1,h.1.1.2.2,h.1.2,h.2⟩)

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
