import Proofs.Curve.VariableBase.Split.ShortSplit
import Proofs.Curve.VariableBase.Loop.DigitWriter
import Proofs.Curve.VariableBase.Loop.Result
import Proofs.Compiler.Wiring.RelayWriter

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PackedAdder PointFrame PositionalPorts PoseidonProof FourSplit
open Reduction (Agree)
open RecoveryJoinSplit.PallasGroup (G forget)
open RecoveryJoinSplit.PallasGroup.ScalarSplit
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

def digitStart (j : Fin 65) : Nat := if j.val=64 then 27863 else 28628+1275*(63-j.val)
def region (j : Fin 65) : BusWriter.Region := ⟨digitStart j,765⟩

theorem regions : BusWriter.valid region 109717 := by
  apply List.all_eq_true.mpr
  intro j _
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
  · simp only [region,digitStart]; split <;> omega
  · intro k _
    apply decide_eq_true
    simp only [region,digitStart]
    split_ifs <;> omega

/-- Pin in jsVariable supplying a particular bit of the digit input. -/
def source (j : Fin 65) (k : Nat) :=
  if k=0 then 27665+j.val else if k=1 then 27599+j.val else
  if k=2 then 27797+j.val else if k=3 then 27731+j.val else
  let n := (k-4)%765
  9191+2301*((k-4)/765)+(if n<510 then n else 2046+(n-510))

theorem source_lt (j : Fin 65) (k : Nat) (hk : k<6124) : source j k < 27863 := by
  simp only [source]; split_ifs <;> omega

def args (w : Nat → Bool) (j : Fin 65) (i : Nat) := if i=0 then true else w (source j (i-1))

noncomputable def packed (p : G) (k : Nat) :=
  let xy := coordinates (forget p)
  if h : k<510 then coordBit xy ⟨k,h⟩ else (FourAdd.triple (xy.1*xy.1)).val.testBit (k-510)

noncomputable def initial (p n : G) (w split : Nat → Bool) (i : Nat) : Bool :=
  if i<9191 then w i else if i<27599 then
    let k := (i-9191)%2301
    packed (FourWindows.entry p n (Fin.ofNat 8 ((i-9191)/2301))) (if k<510 then k else k-1536)
  else split (256+(i-27599))

theorem tableBit (p n : G) (w v) (j : Fin 65) (i : Fin 8) (k : Nat) (hk : k<765) :
    args (initial p n w v) j (5+765*i.val+k)=packed (FourWindows.entry p n i) k := by
  let a := 5+765*i.val+k
  have off : source j (a-1) = 9191+2301*i.val+(if k<510 then k else k+1536) := by
    dsimp [a,source]; split_ifs <;> omega
  let r := if k<510 then k else k+1536
  have lo : r<2301 := by dsimp [r];split <;> omega
  have hi : 9191+2301*i.val+r<27599 := by omega
  have m : ((9191+2301*i.val+r)-9191)%2301=r := by omega
  have d : Fin.ofNat 8 (((9191+2301*i.val+r)-9191)/2301)=i := by
    apply Fin.ext; simp only [Fin.val_ofNat]; omega
  change (if a=0 then true else initial p n w v (source j (a-1)))=_
  rw [ite_eq_right (show a≠0 by dsimp [a];omega),off]
  change initial _ _ _ _ (9191+2301*i.val+r)=_
  rw [initial,ite_eq_right (by omega),ite_eq_left hi]
  simp only [m,d]
  apply congrArg (packed (FourWindows.entry p n i))
  dsimp [r]; split_ifs <;> omega

def outPin (k : Nat) := if k<255 then 10715+k else if k<510 then 11991+(k-255) else 10715+k

def sumsBus (i : Fin 64) : BusWriter.Region := ⟨29393+1275*i.val,510⟩

theorem sumsValid : BusWriter.valid sumsBus 110227 := by
  apply List.all_eq_true.mpr
  intro i _
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
  · simp only [sumsBus]; omega
  · intro j _
    apply decide_eq_true
    simp only [sumsBus]; omega

private theorem preserveSum {w u} (keep : Agree 27863 w u) (p n : G) (m : Nat) (hm : m≤64) :
    FourWindows.partialSum p n w m = FourWindows.partialSum p n u m := by
  have digits (pin k : Nat) (h : pin+k≤27863) : Integer.digits w pin k=Integer.digits u pin k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Integer.digits,Integer.digits,ih (by omega),keep _ (by omega)]
  unfold FourWindows.partialSum FourWindows.half
  simp only [digits _ _ (by omega : 27599+(64-m)+(m+1)≤27863),
    digits _ _ (by omega : 27665+(64-m)+(m+1)≤27863),
    digits _ _ (by omega : 27731+(64-m)+(m+1)≤27863),
    digits _ _ (by omega : 27797+(64-m)+(m+1)≤27863)]

structure Ready (b : ChipBody) (w v : Nat → Bool) (p : G) (parent split : Nat → Bool)
    (digit : Fin 65 → Nat → Bool) : Prop where
  early : Agree 1276 w parent
  table : ∀ (i : Fin 8) (k : Fin 510), parent (9191+2301*i.val+k.val)=
    coordBit (coordinates (forget (FourWindows.entry p (-((natAt w 511:Int) • p)) i))) k
  triples : ∀ (i : Fin 8) (k : Fin 255), parent (9191+2301*i.val+2046+k.val)=
    packed (FourWindows.entry p (-((natAt w 511:Int) • p)) i) (510+k.val)
  splitInput : Agree 256 v split
  scalar : FourSplit.Scalar split
  parts : ∀ k<264, parent (27599+k)=split (256+k)
  first : ∀ j, digit j 0=true
  gates : ∀ j, b.LocalHolds (digit j)
  arguments : ∀ j k, k<6124 → digit j (1+k)=parent (source j k)
  returned : ∀ j k, k<765 → parent (digitStart j+k)=digit j (outPin k)
  correct : ∀ j k, k<765 → parent (digitStart j+k)=
    packed (FourWindows.bitSum p (-((natAt w 511:Int) • p)) parent j.val) k
  accumulator : ∀ (i : Fin 64) k, k<510 → parent (29393+1275*i.val+k)=
    packed (FourWindows.partialSum p (-((natAt w 511:Int) • p)) parent (i.val+1)) k
  equality : FourWindows.partialSum p (-((natAt w 511:Int) • p)) parent 64 =
    FourWindows.correction p (-((natAt w 511:Int) • p)) parent

private theorem equality {s w} (cert : FourSplit.Scalar s) (p : G) (k : Nat) (input : k=natAt s 1)
    (copy : ∀ i<264,w (27599+i)=s (256+i)) :
    FourWindows.partialSum p (-((k:Int) • p)) w 64=FourWindows.correction p (-((k:Int) • p)) w := by
  let q := (k:Int) • p
  have law : combine (FourWindows.signed w 27599) (FourWindows.signed w 27665) p =
      combine (FourWindows.signed w 27731) (FourWindows.signed w 27797) q := by
    have a := samePart 0 (by decide) copy
    have b := samePart 66 (by decide) copy
    have c := samePart 132 (by decide) copy
    have d := samePart 198 (by decide) copy
    simp only [Nat.reduceAdd,Nat.add_zero] at a b c d
    rw [a,b,c,d]
    exact (fourWay _ _ _ _ _ p q (partBound ..) (partBound ..) cert.nonzero cert.equation).mpr
      (by rw [←input])
  apply sub_eq_zero.mp
  rw [←sub_eq_zero.mpr law] -- replace the zero by the difference of the two combinations
  have neg : image (-q) = -(image q) := by rw [image_eq,image_eq,zsmul_neg]
  change FourWindows.partialSum p (-q) w 64 - FourWindows.correction p (-q) w = _
  unfold FourWindows.signed FourWindows.partialSum FourWindows.correction combine
  simp only [Nat.reduceSub,Nat.reduceAdd,sub_zsmul,zsmul_neg,neg]
  abel

private theorem readShift {v w : Nat → Bool} (h : ∀ k<255,w (511+k)=v (1+k)) :
    natAt w 511=natAt v 1 := by
  unfold natAt Canonical.value
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decode_bit _ _ hi,consecutive,parity,h i hi]

private theorem oneDigit {b out} (cert : Digit.check b out) (run : Digit.schedule b)
    (p n : G) (w v) (j : Fin 65) :
    ∃ u, Agree 6125 (args (initial p n w v) j) u ∧ b.LocalHolds u ∧
      ∀ k : Fin 765, u (outPin k.val)=packed (FourWindows.bitSum p n (initial p n w v) j.val) k.val := by
  let a := args (initial p n w v) j
  have src : PointAt a (5+765*(Digit.index a).val) (forget (FourWindows.entry p n (Digit.index a))) := by
    intro k
    exact (tableBit p n w v j _ k.val (by omega)).trans (by simp only [packed,dite_eq_left k.isLt])
  obtain ⟨u,keep,gates,_⟩ := Digit.complete cert run a rfl src.reads.2
  have one : u 0=true := (keep 0 (by decide)).symm
  have bit (i : Fin 8) (k : Nat) (hk : k<765) : u (5+765*i.val+k)=packed (FourWindows.entry p n i) k :=
    (keep _ (by omega)).symm.trans (tableBit p n w v j i k hk)
  let q := FourWindows.entry p n (Digit.index u)
  have point : PointAt u (5+765*(Digit.index u).val) (forget q) := by
    intro k
    exact (bit _ k.val (by omega)).trans (by simp only [packed,dite_eq_left k.isLt,q])
  have tangent : FourAdd.TangentAt u (5+765*(Digit.index u).val+510) q := by
    intro k
    rw [Nat.add_assoc]
    exact (bit _ (510+k.val) (by omega)).trans (by
      simp only [packed,dite_eq_right (by omega : ¬510+k.val<510),Nat.add_sub_cancel_left,q])
  have law : (if u 2 then q else -q) = FourWindows.bitSum p n (initial p n w v) j.val := by
    rw [FourWindows.selected u one p n,←keep 1 (by decide),←keep 2 (by decide),←keep 3 (by decide),←keep 4 (by decide)]
    rfl
  refine ⟨u,keep,gates,fun k => ?_⟩
  have h := Digit.selectedPoint gates one cert (fun x => FourAdd.triple (x*x)) point tangent k
  have bus := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cert).2
  rw [bus,Array.getElem?_ofFn,dite_eq_left k.isLt] at h
  simp only [Option.getD_some,law] at h
  unfold outPin packed
  split_ifs at h ⊢ <;> simpa only [parity,Bool.xor_false] using h

/-- Construct both sides of the split return bus, the input and result of
each of the 65 lookups, and the mathematical accumulator equality. -/
theorem construct {b out} (cert : Digit.check b out) (run : Digit.schedule b)
    (p : G) (w v : Nat → Bool) (input : ∀ k<255,w (511+k)=v (1+k)) :
    ∃ parent split digit, Ready b w v p parent split digit := by
  obtain ⟨s,keep,scalar⟩ := splitPins v
  let n := -((natAt w 511:Int) • p)
  let base := initial p n w s
  choose digit argsOK sat result using oneDigit cert run p n w s
  let looked := BusWriter.write region (fun j k => digit j (outPin k)) base
  let data (i : Fin 64) := packed (FourWindows.partialSum p n base (i.val+1))
  let parent := BusWriter.write sumsBus data looked
  have noSum (k : Nat) (h : k<27863) : parent k=looked k := by
    apply BusWriter.unchanged
    apply List.all_eq_true.mpr
    intro i _
    have before : ¬29393+1275*i.val≤k := by omega
    simp only [sumsBus,BusWriter.Region.contains,before,false_and,decide_false,Bool.not_false]
  have early (i : Nat) (hi : i<27863) : parent i=base i := by
    rw [noSum i hi]
    apply BusWriter.unchanged
    apply List.all_eq_true.mpr
    intro j _
    simp only [BusWriter.Region.contains,region,digitStart]
    split <;> simp <;> omega
  have copy (i : Nat) (hi : i<264) : parent (27599+i)=s (256+i) := by
    rw [early _ (by omega)]
    simp only [base,initial,ite_eq_right (by omega : ¬27599+i<9191),
      ite_eq_right (by omega : ¬27599+i<27599),Nat.add_sub_cancel_left]
  have ret (j : Fin 65) (k : Nat) (hk : k<765) : parent (digitStart j+k)=digit j (outPin k) := by
    have apart : BusWriter.outside sumsBus (digitStart j+k) := by
      apply List.all_eq_true.mpr
      intro i _
      simp only [sumsBus,BusWriter.Region.contains,digitStart]
      split <;> simp <;> omega
    exact (BusWriter.unchanged (data:=data) (old:=looked) apart).trans (BusWriter.atBit regions _ _ j k hk)
  refine ⟨parent,s,digit,⟨?_,?_,?_,fun i hi => (keep i hi).symm,scalar,copy,fun j => (argsOK j 0 (by decide)).symm,sat,?_,ret,?_,?_,?_⟩⟩
  · intro i hi
    rw [early i (by omega)]
    exact (ite_eq_left (by omega : i<9191)).symm
  · intro i k
    have eqn := tableBit p n w s 0 i k.val (by omega)
    have pos : source 0 (5+765*i.val+k.val-1)=9191+2301*i.val+k.val := by
      simp only [source];split_ifs <;> omega
    rw [early _ (by omega)]
    simp only [args,ite_eq_right (show ¬5+765*i.val+k.val=0 by omega),pos,packed,dite_eq_left k.isLt] at eqn
    exact eqn
  · intro i k
    have eqn := tableBit p n w s 0 i (510+k.val) (by omega)
    have pos : source 0 (5+765*i.val+(510+k.val)-1)=9191+2301*i.val+2046+k.val := by
      simp only [source];split_ifs <;> omega
    rw [early _ (by omega)]
    simp only [args,ite_eq_right (show ¬5+765*i.val+(510+k.val)=0 by omega),pos] at eqn
    exact eqn
  · intro j k hk
    rw [early _ (source_lt j k hk),←argsOK j _ (by omega)]
    simp [args,base]
  · intro j k hk
    rw [ret j k hk,result j ⟨k,hk⟩]
    simp only [FourWindows.bitSum,early _ (show 27599+j.val<27863 by omega),
      early _ (show 27665+j.val<27863 by omega),early _ (show 27731+j.val<27863 by omega),
      early _ (show 27797+j.val<27863 by omega),n,base]
  · intro i k hk
    rw [preserveSum early _ _ _ (by omega)]
    exact BusWriter.atBit sumsValid data looked i k hk
  · exact equality scalar p _ (readShift fun i hi => (input i hi).trans (keep (1+i) (by omega)).symm) copy

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
