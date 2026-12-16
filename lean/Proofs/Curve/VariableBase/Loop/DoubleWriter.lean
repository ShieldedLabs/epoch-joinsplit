import Proofs.Curve.VariableBase.Plan
import Proofs.Curve.Addition.ValidatedAddWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PackedAdder Reduction PointFrame PointSelectors FieldTrace PoseidonProof PositionalPorts
open RecoveryJoinSplit.PointAddition (coordinates numerator denominator honestSlope denominator_ne)
open RecoveryJoinSplit (baseModulus Point)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def firstRun (b : ChipBody) (t : Trees) :=
  Forward.check b 0 1276 1019 && t.y.gatesBefore 1019 && t.v.gatesBefore 1019 &&
    t.xy.gatesBefore 1019 && Forward.check b 1530 2806 255 && Forward.check b 3064 4340 255 &&
    Forward.check b 3576 5106 1 && Forward.check b 3832 5362 255

structure Start (z : Nat → Bool) (a q : Pair) : Prop where
  unit : z 0=true
  src : InputPoints z a q
  cache : Reads z 1021 (triple (q.1*q.1))
  sameX : parity z [2037]=decide (a.1=q.1)
  finite : parity z [0,1783]=decide (q.2≠0)
  active : z 2294=true → a.2≠0

theorem startTrace {b : ChipBody} {t : Trees} (control : t.check b) (run : firstRun b t)
    {w : Nat → Bool} {a q} (unit : w 0=true) (src : InputPoints w a q)
    (cache : Reads w 1021 (triple (q.1*q.1))) :
    Trace b 1276 2295 1019 w (fun z => Start z a q) := by
  simp only [firstRun,Bool.and_eq_true,and_assoc] at run
  simp only [Trees.check,Bool.and_eq_true,beq_iff_eq,and_assoc] at control
  obtain ⟨y,v,x,_,_,oy,ov,ox,_,_,_,_,act,_⟩ := control
  obtain ⟨u,keep,done⟩ := Forward.complete run.1 w
  refine ⟨u,keep,fun z ext => ?_⟩
  have pre : PrefixHolds b z 1019 := fun i hi => by simpa only [Nat.zero_add] using done z ext i hi
  have agree := agree_trans keep (agree_lower ext (by decide))
  have rd {pin} {f : F} (h : pin+255 ≤ 1276) (initial : Reads w pin f) : Reads z pin f :=
    (congrArg BitVec.toNat (FieldAdd.read_keep agree h)).symm.trans initial
  have inputs : InputPoints z a q := ⟨rd (by decide) src.x,rd (by decide) src.y,
    rd (by decide) src.u,rd (by decide) src.v⟩
  have one := (agree 0 (by decide)).symm.trans unit
  have yy := ProductTree.matchesPrefix pre run.2.1 y
  have vv := ProductTree.matchesPrefix pre run.2.2.1 v
  have xx := ProductTree.matchesPrefix pre run.2.2.2.1 x
  rw [oy,zeros_sound z one] at yy
  rw [ov,zeros_sound z one] at vv
  rw [ox,equal_sound z one] at xx
  have active := ((gateAt_iff act z).mp (pre _ (by decide))).symm
  simp only [parity,Bool.xor_false] at yy vv
  refine ⟨pre,one,inputs,rd (by decide) cache,by simpa [same inputs.x inputs.u] using xx,?_,?_⟩
  · simp only [zero inputs.v] at vv
    simp [parity,one,vv]
  · intro on hy
    simp only [zero inputs.y] at yy
    simp [parity,one,yy,hy] at active
    exact Bool.false_ne_true (active.symm.trans on)

theorem takeEquality {b start pin e w I g x y}
    (tr : Trace b start pin e w I) (ok : equalWhen b e g x y)
    (eqn : ∀ z, PrefixHolds b z e → I z → z g=true → Canonical.value z x=Canonical.value z y) :
    Trace b start pin (e+255) w I := by
  obtain ⟨v,keep,prior⟩ := tr
  refine ⟨v,keep,fun z ext => ?_⟩
  obtain ⟨sat,h⟩ := prior z ext
  refine ⟨fun i hi => ?_,h⟩
  by_cases lo : i<e
  · exact sat _ lo
  · exact (show e+(i-e)=i by omega) ▸ equalWhen_complete ok (eqn z sat h) (i-e) (by omega)

structure Stage (w : Nat → Bool) (a q : Pair) : Prop extends Start w a q where
  den : Reads w 4340 (denominator a q)
  slope : Reads w 4595 (honestSlope a q)
  mult : Reads w 5107 (honestSlope a q * denominator a q)
  squareArg : Reads w 5362 (firstInput a q (honestSlope a q))

theorem slopeTrace {b : ChipBody} {t : Trees} (control : t.check b) (run : firstRun b t)
    (gates : firstGates b) {w : Nat → Bool} {a q} (unit : w 0=true) (src : InputPoints w a q)
    (cache : Reads w 1021 (triple (q.1*q.1))) :
    Trace b 1276 5617 4087 w (fun z => Stage z a q) := by
  have start := startTrace control run unit src cache
  simp only [firstRun,Bool.and_eq_true,and_assoc] at run
  obtain ⟨_,_,_,_,nm,dm,ac,sm⟩ := run
  simp only [firstGates,Bool.and_eq_true,and_assoc] at gates
  obtain ⟨subY,num,subX,dy,den,canon,eqn,sq⟩ := gates
  have ys := takeSub start unit (by decide) (by decide) subY (by decide) (by decide)
    q.2 a.2 (fun _ h => ⟨h.src.v,h.src.y⟩)
  have ns := takeWordMux ys (by decide) num nm (q.2-a.2) (triple (q.1*q.1)) (decide (a.1=q.1))
    (fun _ h => ⟨h.2,h.1.cache,h.1.sameX⟩)
  have nums : Trace b 1276 3061 1785 w (fun z => Start z a q ∧ Reads z 2806 (numerator a q)) := by
    apply ns.map; intro z _ h
    refine ⟨h.1.1,?_⟩
    by_cases e : a.1=q.1 <;> simpa [numerator,e,triple] using h.2
  have xs := takeSub nums unit (by decide) (by decide) subX (by decide) (by decide)
    q.1 a.1 (fun _ h => ⟨h.1.src.u,h.1.src.x⟩)
  have twice := takeAdd xs unit (by decide) (by decide) dy (by decide) (by decide)
    a.2 a.2 (fun _ h => ⟨h.1.1.src.y,h.1.1.src.y⟩)
  have ds := takeWordMux twice (by decide) den dm (q.1-a.1) (a.2+a.2) (decide (a.1=q.1))
    (fun _ h => ⟨h.1.2,h.2,h.1.1.1.sameX⟩)
  have data : Trace b 1276 4595 3319 w
      (fun z => Start z a q ∧ Reads z 2806 (numerator a q) ∧ Reads z 4340 (denominator a q)) := by
    apply ds.map; intro z _ h
    exact ⟨h.1.1.1.1,h.1.1.1.2,by simpa [denominator] using h.2⟩
  let s := honestSlope a q
  have sl := takeField data (by decide) s
  have can := takeCanonical sl unit (by decide) (by decide) canon (by decide) s (fun _ h => h.2)
  have cond := takeMux can (by decide) ac
  have prod := takeField cond (by decide) (s*denominator a q)
  have test := takeEquality prod eqn (by
    intro z pre h on
    have active : z 2294=true := by
      simp only [Trees.check,Bool.and_eq_true,and_assoc] at control
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,gate,_⟩ := control
      have eq := (gateAt_iff gate z).mp (pre 3576 (by decide))
      simp only [parity,Bool.xor_false,on,Bool.and_eq_true] at eq
      exact eq.2
    exact (same h.2 h.1.1.2.1).mpr (div_mul_cancel₀ _ (denominator_ne (h.1.1.1.active active))))
  have fin := takeWordMux test (by decide) sq sm a.1 s (decide (q.2≠0))
    (fun _ h => ⟨h.1.1.1.src.x,h.1.2,h.1.1.1.finite⟩)
  apply fin.map
  intro z _ h
  exact ⟨h.1.1.1.1,h.1.1.1.2.2,h.1.1.2,h.1.2,by simpa [firstInput,ite_not] using h.2⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
