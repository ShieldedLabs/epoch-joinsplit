import Proofs.Curve.Addition.DoubleAdd.Calls
import Proofs.Curve.VariableBase.Double

/-! Gate and field certificates for the tuned complete 2A+T frame, whose
signed table entry T may be the identity. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PackedAdder PointFrame PointSelectors PoseidonProof PositionalPorts RecoveryBlake2
open DoubleAddFrame (fieldAdd fieldSub Multiplies Squares)
open RecoveryJoinSplit (baseModulus Point)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

structure Trees where
  y : ProductTree
  v : ProductTree
  xy : ProductTree
  yy : ProductTree
  rx : ProductTree

def Trees.locate (b : ChipBody) : Option Trees := do
  return ⟨←ProductTree.locate b 0 (zeros 256),←ProductTree.locate b 254 (zeros 766),
    ←ProductTree.locate b 508 (equal 1 511),←ProductTree.locate b 762 (equal 256 766),
    ←ProductTree.locate b 30137 (equal 31294 1)⟩

def Trees.check (t : Trees) (b : ChipBody) :=
  t.y.checkLeaves b (zeros 256) && t.v.checkLeaves b (zeros 766) && t.xy.checkLeaves b (equal 1 511) &&
  t.yy.checkLeaves b (equal 256 766) && t.rx.checkLeaves b (equal 31294 1) &&
  t.y.output==[1529] && t.v.output==[1783] && t.xy.output==[2037] && t.yy.output==[2291] && t.rx.output==[31802] &&
  gateAt b 1016 [2037] [0,2291] [2292] && gateAt b 1017 [0,1783] [2292] [2293] &&
  gateAt b 1018 [0,1529] [0,2293] [2294] && gateAt b 3576 [0,1783] [2294] [5106] &&
  gateAt b 30391 [0,1783] [31802] [31803] && gateAt b 30392 [2294] [0,31803] [31804]

structure Conditions (w : Nat → Bool) : Prop where
  zeroA : w 1529=decide (coordinateWord w 256=0)
  zeroT : w 1783=decide (coordinateWord w 766=0)
  sameX : w 2037=decide (coordinateWord w 1=coordinateWord w 511)
  vert : w 2293=(!w 1783 && w 2037 && !decide (coordinateWord w 256=coordinateWord w 766))
  first : w 5106=(!w 1783 && !w 1529 && !w 2293)
  sameR : w 31803=(!w 1783 && decide (coordinateWord w 31294=coordinateWord w 1))
  second : w 31804=(!w 1529 && !w 2293 && !w 31803)

theorem Trees.sound {t : Trees} {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0=true)
    (cert : t.check b) : Conditions w := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at cert
  obtain ⟨y,v,x,q,r,ay,av,ax,aq,ar,m,vm,act,on,rx,dy⟩ := cert
  have yy := ProductTree.matches_sound sat y
  have vv := ProductTree.matches_sound sat v
  have xx := ProductTree.matches_sound sat x
  have qq := ProductTree.matches_sound sat q
  have rr := ProductTree.matches_sound sat r
  rw [ay,zeros_sound w one] at yy
  rw [av,zeros_sound w one] at vv
  rw [ax,equal_sound w one] at xx
  rw [aq,equal_sound w one] at qq
  rw [ar,equal_sound w one] at rr
  simp only [parity,Bool.xor_false] at yy vv xx qq rr
  have first := (gateAt_sound m sat).symm
  have active := (gateAt_sound act sat).symm
  simp only [parity,one,Bool.xor_false,Bool.true_xor] at first active
  refine ⟨yy,vv,xx,?_,?_,?_,?_⟩
  · simpa [parity,one,first,qq,Bool.and_assoc] using (gateAt_sound vm sat).symm
  · simpa [parity,one,active,Bool.and_assoc] using (gateAt_sound on sat).symm
  · simpa [parity,one,rr] using (gateAt_sound rx sat).symm
  · simpa [parity,one,active] using (gateAt_sound dy sat).symm

def firstGates (b : ChipBody) :=
  fieldSub b 1019 766 256 2551 && wordMux b 1530 [2037] 2551 1021 2806 &&
  fieldSub b 1785 511 1 3317 && fieldAdd b 2296 256 256 4085 && wordMux b 3064 [2037] 3317 4085 4340 &&
  Canonical.check b 3319 4595 4850 baseModulus && equalWhen b 3577 5106 5107 2806 &&
  wordMux b 3832 [0,1783] 1 4595 5362

def secondGates (b : ChipBody) :=
  fieldSub b 28860 5872 1 30528 && fieldSub b 29371 30528 511 31039 &&
  wordMux b 29882 [0,1783] 1 31039 31294 && fieldAdd b 30393 256 256 32318 && fieldSub b 31161 1 31294 32829 &&
  fieldAdd b 31672 5872 5872 33597 && fieldAdd b 32440 5872 33597 34365 &&
  wordMux b 33208 [0,1783] 34365 32318 34620 && wordMux b 33463 [0,1783] 32318 32829 34875 &&
  Canonical.check b 33718 35130 35385 baseModulus && equalWhen b 33975 31804 35641 34620

def fromZero (b : ChipBody) := (List.range 255).all fun i => mux b (34230+i) (35896+i) [0,1783] [] [4595+i]

theorem fromZero_sound {b : ChipBody} {w : Nat → Bool} (sat : b.LocalHolds w) (one : w 0=true)
    (check : fromZero b) {s : F} (src : Reads w 4595 s) : Reads w 35896 (if w 1783 then 0 else s) := by
  apply readsOfBits
  intro i hi
  have h := mux_sound b sat (List.all_eq_true.mp check i (List.mem_range.mpr hi))
  cases e : w 1783 <;> simpa [parity,one,e,readBit src hi,ZMod.val_zero] using h

def lastGates (b : ChipBody) := fromZero b && fieldSub b 34485 35130 35896 36407 &&
  fieldSub b 59769 36917 31294 61573 && fieldSub b 60280 61573 1 62084 &&
  fieldSub b 60791 1 62084 62595 && fieldSub b 61302 62850 256 63361

def tail : Tail := ⟨61813,#[31803],#[2293],#[1529],
  Array.ofFn (fun k : Fin 510 => if k.val<255 then #[62084+k.val] else #[63361+(k.val-255)]),
  63616,64126,64636⟩

def ret (b : ChipBody) (out : Bus) :=
  out==Array.ofFn (fun k : Fin 510 => #[64636+k.val]) && (List.range 510).all fun i =>
    mux b (61813+i) (63616+i) [31803] (tail.formulaBit i) [] &&
    mux b (62323+i) (64126+i) [2293] [63616+i] [1+i] &&
    mux b (62833+i) (64636+i) [0,1529] [511+i] [64126+i]

structure Products (w : Nat → Bool) : Prop where
  first : Multiplies w 4595 4340 5107
  sq1 : Squares w 5362 5872
  second : Multiplies w 35130 34875 35641
  sq2 : Squares w 36407 36917
  last : Multiplies w 36407 62595 62850

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
