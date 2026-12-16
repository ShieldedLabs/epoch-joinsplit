import Proofs.Hash.Sinsemilla.Sequential.Frame

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PackedAdder Reduction PointFrame ResidueIdentity ResidueFold FieldTrace
open RecoveryJoinSplit.PallasGroup
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : Fact baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 10000

private theorem carry {w z : Nat → Bool} {p q : Point} (keep : Agree 1531 w z)
    (left : PointAt w 1 p) (right : PointAt w 511 q) : InputPoints z (coordinates p) (coordinates q) := by
  have a : PointAt z 1 p := fun k => (keep _ (by omega)).symm.trans (left k)
  have b : PointAt z 511 q := fun k => (keep _ (by omega)).symm.trans (right k)
  exact ⟨a.reads.1,a.reads.2,b.reads.1,b.reads.2⟩

theorem fillSlope {b : ChipBody} (f : Frame b) {w : Nat → Bool} (one : w 0=true)
    {p t : G} (ht : t ≠ 0) (left : PointAt w 1 (forget p)) (right : PointAt w 511 (forget t))
    (twice : PointAt w 1021 (forget (t+t))) (legal : allowed p t) :
    let a := xy p
    let d := xy t
    let slope := RecoveryJoinSplit.Chord.honestSlope a d
    ∃ v, Agree 1531 w v ∧ ∀ z, Agree 4081 v z → PrefixHolds b z 2299 ∧
      Reads z 2549 (d.2-a.2) ∧ Reads z 3060 (d.1-a.1) ∧ Reads z 3315 slope ∧ Reads z 3826 (slope*(d.1-a.1)) := by
  let a := xy p
  let d := xy t
  let slope := RecoveryJoinSplit.Chord.honestSlope a d
  let prod := slope*(d.1-a.1)
  have gates := f.slope
  simp only [slopeCheck,Bool.and_eq_true,and_assoc] at gates
  obtain ⟨ySub,xSub,range,eqGate⟩ := gates
  obtain ⟨s0,k0,ctr⟩ := (controlsExact f.control one ht left right twice).mpr legal
  have args := carry k0 left right
  have u0 := (k0 0 (by decide)).symm.trans one
  obtain ⟨s1,k1,num⟩ := FieldSub.complete ySub (by decide) s0 u0 (by decide) (by decide)
    d.2.val a.2.val args.v args.y (ZMod.val_lt _) (ZMod.val_lt _)
  have a1 := agree_trans k0 (agree_lower k1 (by decide))
  have x := carry a1 left right
  have u1 := (a1 0 (by decide)).symm.trans one
  obtain ⟨s2,k2,den⟩ := FieldSub.complete xSub (by decide) s1 u1 (by decide) (by decide)
    d.1.val a.1.val x.u x.x (ZMod.val_lt _) (ZMod.val_lt _)
  let s3 := install s2 3315 slope.val
  have k3 : Agree 3315 s2 s3 := install_keep s2 3315 slope.val
  have slope3 : Reads s3 3315 slope := installField slope (fun _ _ => rfl)
  have a3 := agree_trans a1 (agree_trans (agree_lower k2 (by decide)) (agree_lower k3 (by decide)))
  obtain ⟨s4,k4,canon⟩ := Canonical.complete range s3 ((a3 0 (by decide)).symm.trans one) (by decide)
    slope.val slope3 (ZMod.val_lt _) (by decide)
  let s5 := install s4 3826 prod.val
  have k5 : Agree 3826 s4 s5 := install_keep s4 3826 prod.val
  refine ⟨s5,agree_trans a3 (agree_trans (agree_lower k4 (by decide)) (agree_lower k5 (by decide))),fun z ext => ?_⟩
  have z4 : Agree 3826 s4 z := agree_trans k5 (agree_lower ext (by decide))
  have z3 : Agree 3570 s3 z := agree_trans k4 (agree_lower z4 (by decide))
  have z2 : Agree 3315 s2 z := agree_trans k3 (agree_lower z3 (by decide))
  have z1 : Agree 2804 s1 z := agree_trans k2 (agree_lower z2 (by decide))
  have z0 : Agree 2293 s0 z := agree_trans k1 (agree_lower z1 (by decide))
  have old := agree_trans k0 (agree_lower z0 (by decide))
  have numZ := num z z1
  have denZ := den z z2
  have nRead : Reads z 2549 (d.2-a.2) := numZ.1.trans (subValue ..)
  have dRead : Reads z 3060 (d.1-a.1) := denZ.1.trans (subValue ..)
  have sRead : Reads z 3315 slope := installField slope z3
  have pRead : Reads z 3826 prod := installField prod ext
  refine ⟨?_,nRead,dRead,sRead,pRead⟩
  intro i hi
  by_cases ct : i<765
  · exact ctr z z0 i ct
  by_cases ny : i<1276
  · exact (show 765+(i-765)=i by omega) ▸ numZ.2 (i-765) (by omega)
  by_cases dx : i<1787
  · exact (show 1276+(i-1276)=i by omega) ▸ denZ.2 (i-1276) (by omega)
  by_cases check : i<2044
  · exact (show 1787+(i-1787)=i by omega) ▸ canon z z4 (i-1787) (by omega)
  rw [show i=2044+(i-2044) by omega]
  have small : i-2044<255 := by omega
  apply (gateAt_iff (List.all_eq_true.mp eqGate _ (List.mem_range.mpr small)) z).mpr
  cases active : parity z (ResidueMajority.inv f.c.xx.output)
  · rfl
  · have ne : a.1≠d.1 := (flag (p:=p) (t:=t) f.control ((old 0 (by decide)).symm.trans one)
      (fun j hj => ctr z z0 j (by omega)) (fun k => (old _ (by omega)).symm.trans (left k))
      (fun k => (old _ (by omega)).symm.trans (right k))).mp active
    have law : prod=d.2-a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ne))
    simp only [parity,Bool.xor_false,readBit pRead small,readBit nRead small,law,Bool.xor_self,Bool.and_false]

structure SquareWriter (b : ChipBody) : Type where
  run : ∀ (w : Nat → Bool) (s : F), w 0=true → Reads w 3315 s →
    ∃ v, Agree 4081 w v ∧ ∀ z, Agree 28736 v z →
      Segment b z 2299 27072 ∧ Reads z 4336 (s*s)

private theorem stopEq {b : ChipBody} {P Q : ResidueIdentity.Condition} {a a' : Address}
    (eqn : a=a') (block : Block b a P Q) : (eqn ▸ block : Block b a' P Q).stop=block.stop := by
  cases eqn;rfl

def squareWriter? {b : ChipBody} (f : Frame b) : Option (SquareWriter b) := do
  let block ← fieldBlocks b squareLeaf f.square
  if shape : f.square.canonicalGate=2299 ∧ f.square.canonicalPin=4591 ∧
      block.stop.1=27072 ∧ block.stop.2=28736 then
    return ⟨by
      intro w s one input
      have start : (f.square.canonicalGate,f.square.canonicalPin)=(2299,4081+510) := by rw [shape.1,shape.2.1]
      let c : Block b (2299,4081+510) squareLeaf.validInput (fun _ => True) := start ▸ block
      have endl : c.stop=block.stop := stopEq start block
      have prod (z : Nat → Bool) (ext : Agree 4081 w z) : squareLeaf.lhs z=s.val*s.val := by
        have val : ResidueSplit.word w 3315 255=s.val := input
        simp only [squareLeaf,Leaf.lhs,Product.value,linearValue,List.map_nil,List.sum_nil,Nat.add_zero,Span.read,
          preserveWord ext (by decide : 3315+255≤4081),val]
      have fits := (PastaResidues.pairProductHonest s s).1
      obtain ⟨v,keep,done⟩ := divisionRegion (l:=squareLeaf) (pin:=4081) c rfl rfl (by decide) w one _ prod fits
      refine ⟨v,keep,fun z ext => ?_⟩
      have ends : c.stop.2=28736 := endl ▸ shape.2.2.2
      obtain ⟨gates,_,square⟩ := done z (ends ▸ ext)
      have endg : c.stop.1=27072 := endl ▸ shape.2.2.1
      exact ⟨endg ▸ gates,square⟩⟩
  else none

private structure Facts (z : Nat → Bool) (a d : F × F) (s : F) : Prop where
  args : InputPoints z a d
  den : Reads z 3060 (d.1-a.1)
  slope : Reads z 3315 s
  mult : Reads z 3826 (s*(d.1-a.1))
  square : Reads z 4336 (s*s)

/-- Build all parent gates and both residue multiplication invocations.
Inputs are preserved, including the independently selected double. -/
theorem frameComplete {b : ChipBody} (f : Frame b) (square : SquareWriter b) {defn : ChipDef}
    (mul : ProductFrame defn false) {w : Nat → Bool} (one : w 0=true)
    {p t : G} (ht : t ≠ 0) (left : PointAt w 1 (forget p)) (right : PointAt w 511 (forget t))
    (twice : PointAt w 1021 (forget (t+t))) (legal : allowed p t) :
    ∃ parent den diff, Agree 1531 w parent ∧ b.LocalHolds parent ∧
      ChordFrame.ProductConnection defn false parent 3315 3060 3826 den ∧
      ChordFrame.ProductConnection defn false parent 3315 30014 30269 diff ∧
      PointAt parent 31035 (forget (p+t)) := by
  let a := xy p
  let d := xy t
  let s := RecoveryJoinSplit.Chord.honestSlope a d
  have initial : FieldTrace.Trace b 1531 28736 27072 w (fun z => Facts z a d s) := by
    obtain ⟨u,ku,old⟩ := fillSlope f one ht left right twice legal
    obtain ⟨v,kv,next⟩ := square.run u s ((ku 0 (by decide)).symm.trans one) (old u (fun _ _ => rfl)).2.2.2.1
    refine ⟨v,agree_trans ku (agree_lower kv (by decide)),fun z ext => ?_⟩
    have keep := agree_trans kv (agree_lower ext (by decide))
    have wk := agree_trans ku (agree_lower keep (by decide))
    obtain ⟨g0,_,den,sl,ret⟩ := old z keep
    obtain ⟨g1,sq⟩ := next z ext
    refine ⟨fun j hj => ?_,⟨carry wk left right,den,sl,ret,sq⟩⟩
    by_cases lo : j<2299
    · exact g0 j lo
    · exact g1 j (by omega) hj
  have tail := f.tail
  simp only [tailCheck,Bool.and_eq_true,and_assoc] at tail
  obtain ⟨sub1,sub2,sub3,sub4,_,mux,pad⟩ := tail
  let rx := s*s-a.1-d.1
  let dx := a.1-rx
  have v1 := takeSub initial one (by decide) (by decide) sub1 (by decide) (by decide) (s*s) a.1
    (fun _ h => ⟨h.square,h.args.x⟩)
  have v2 := takeSub v1 one (by decide) (by decide) sub2 (by decide) (by decide) (s*s-a.1) d.1
    (fun _ h => ⟨h.2,h.1.args.u⟩)
  have v3 := takeSub v2 one (by decide) (by decide) sub3 (by decide) (by decide) a.1 rx
    (fun _ h => ⟨h.1.1.args.x,h.2⟩)
  have v4 := takeField v3 (by decide) (s*dx)
  have v5 := takeSub v4 one (by decide) (by decide) sub4 (by decide) (by decide) (s*dx) a.2
    (fun _ h => ⟨h.2,h.1.1.1.1.args.y⟩)
  obtain ⟨v,kv,all⟩ := takeMux v5 (by decide) mux
  obtain ⟨gates,facts⟩ := all v (fun _ _ => rfl)
  have info := facts.1.1.1.1.1
  have dif := facts.1.1.2
  have ret := facts.1.2
  have prod : Products v := by
    exact ⟨fun x y hx hy => by
      rw [(PointFrame.same hx info.slope).mp rfl,(PointFrame.same hy info.den).mp rfl]; exact info.mult,
      fun x y hx hy => by rw [(PointFrame.same hx info.slope).mp rfl,(PointFrame.same hy dif).mp rfl]; exact ret⟩
  have sat : b.LocalHolds v := by
    intro i
    by_cases actual : i.val<29626
    · exact gates i.val actual
    · have h := List.all_eq_true.mp pad (i.val-29626) (List.mem_range.mpr (by have := i.isLt;omega))
      rw [show 29626+(i.val-29626)=i.val by omega] at h
      exact (gateAt_iff h v).mpr rfl
  obtain ⟨den,cd⟩ := ChordFrame.connectProduct mul info.slope info.den info.mult
  obtain ⟨diff,cx⟩ := ChordFrame.connectProduct mul info.slope dif ret
  have out := frameSound (w:=v) (p:=p) f ((kv 0 (by decide)).symm.trans one) sat prod ht
    (fun k => (kv _ (by omega)).symm.trans (left k)) (fun k => (kv _ (by omega)).symm.trans (right k))
    (fun k => (kv _ (by omega)).symm.trans (twice k))
  exact ⟨v,den,diff,kv,sat,cd,cx,out.2⟩

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
