import Proofs.Curve.Addition.Chord.ChildWitness
import Proofs.Curve.Addition.BatchPorts

namespace Ironwood.R1CS.Circuit.JoinSplit.PointFrame
open PackedAdder Reduction PointSelectors
open RecoveryJoinSplit.PointAddition (F)

/-- The validated-add frame starts with the affine unit, four coordinates
and the caller's cached x square, followed immediately by its control outputs. -/
def controlSchedule (b : ChipBody) (c : Controls) : Bool :=
  Forward.check b 0 1276 1784 &&
    [c.leftZero,c.rightZero,c.sameX,c.sameY,c.zeroY].all (·.gatesBefore 1784)

theorem completeBranchControls {b : ChipBody} {c : Controls} {t : Tail} {a q : F × F}
    (checked : c.check b t) (schedule : controlSchedule b c) (w : Nat → Bool)
    (unit : w 0=true) (inputs : Inputs w a q) :
    ∃ u, Agree 1276 w u ∧ ∀ z, Agree 3060 u z →
      PrefixHolds b z 1784 ∧ Inputs z a q ∧ Branches z c t a q := by
  obtain ⟨run,trees⟩ := Bool.and_eq_true_iff.mp schedule
  obtain ⟨u,keep,gates⟩ := Forward.complete run w
  refine ⟨u,keep,fun z ext => ?_⟩
  have pre : PrefixHolds b z 1784 := fun i hi => by simpa only [Nat.zero_add] using gates z ext i hi
  have agree := agree_trans keep (agree_lower ext (by decide))
  have rd {pin} {x : F} (h : pin+255 ≤ 1276) (initial : Reads w pin x) : Reads z pin x :=
    (congrArg BitVec.toNat (FieldAdd.read_keep agree h)).symm.trans initial
  have args : Inputs z a q := ⟨⟨rd (by decide) inputs.x,rd (by decide) inputs.y,
    rd (by decide) inputs.u,rd (by decide) inputs.v⟩,rd (by decide) inputs.squareX⟩
  have one := (agree 0 (by decide)).symm.trans unit
  exact ⟨pre,args,branches (Controls.fromControlGates one checked
    (fun node member _ h => ProductTree.matchesPrefix pre (List.all_eq_true.mp trees node member) h)
    (fun e he _ _ _ h => (gateAt_iff h z).mp (pre e he))) args⟩

open FieldTrace
open RecoveryJoinSplit (baseModulus)
open RecoveryJoinSplit.PointAddition (coordinates numerator denominator honestSlope)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

def operandSchedule (b : ChipBody) := Forward.check b 3831 5107 255 && Forward.check b 5365 6641 255

private abbrev Flags (z : Nat → Bool) (c : Controls) (t : Tail) (a q : F×F) :=
  Inputs z a q ∧ Branches z c t a q

/-- Construct the field operands that the active slope equation checks, on
both the tangent and secant branches of the exported frame. -/
theorem completeOperands {b : ChipBody} {c : Controls} {t : Tail} {a q : F × F}
    (checked : c.check b t) (controlRun : controlSchedule b c) (ok : slopeGates b c)
    (muxRun : operandSchedule b) (w : Nat → Bool) (one : w 0=true) (args : Inputs w a q) :
    Trace b 1276 6896 5620 w (fun z => Flags z c t a q ∧ Reads z 5107 (numerator a q) ∧ Reads z 6641 (denominator a q)) := by
  simp only [slopeGates,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨subY,twice,three,nmux,subX,doubleY,dmux,_,_⟩ := ok
  obtain ⟨numRun,denRun⟩ := Bool.and_eq_true_iff.mp muxRun
  have init : Trace b 1276 3060 1784 w (fun z => Flags z c t a q) :=
    completeBranchControls checked controlRun w one args
  have ys := takeSub init one (by decide) (by decide) subY (by decide) (by decide)
    q.2 a.2 (fun _ h => ⟨h.1.v,h.1.y⟩)
  let xx := a.1*a.1
  have xs := takeAdd ys one (by decide) (by decide) twice (by decide) (by decide)
    xx xx (fun _ h => ⟨h.1.1.squareX,h.1.1.squareX⟩)
  have triple := takeAdd xs one (by decide) (by decide) three (by decide) (by decide)
    xx (xx+xx) (fun _ h => ⟨h.1.1.1.squareX,h.2⟩)
  have num := takeWordMux triple (by decide) nmux numRun (q.2-a.2) (xx+(xx+xx)) (decide (a.1=q.1))
    (fun _ h => ⟨h.1.1.2,h.2,h.1.1.1.2.sameX⟩)
  have keepNum : Trace b 1276 5362 4086 w (fun z => Flags z c t a q ∧ Reads z 5107 (numerator a q)) := by
    apply num.map; intro z _ h
    exact ⟨h.1.1.1.1,by simpa [numerator,xx] using h.2⟩
  have dx := takeSub keepNum one (by decide) (by decide) subX (by decide) (by decide)
    q.1 a.1 (fun _ h => ⟨h.1.1.u,h.1.1.x⟩)
  have dy := takeAdd dx one (by decide) (by decide) doubleY (by decide) (by decide)
    a.2 a.2 (fun _ h => ⟨h.1.1.1.y,h.1.1.1.y⟩)
  have den := takeWordMux dy (by decide) dmux denRun (q.1-a.1) (a.2+a.2) (decide (a.1=q.1))
    (fun _ h => ⟨h.1.2,h.2,h.1.1.1.2.sameX⟩)
  apply den.map
  intro z _ h
  exact ⟨h.1.1.1.1,h.1.1.1.2,by simpa [denominator] using h.2⟩

structure SlopeValues (z : Nat → Bool) (a q : F×F) : Prop where
  args : Inputs z a q
  den : Reads z 6641 (denominator a q)
  slope : Reads z 6896 (honestSlope a q)
  mul : Reads z 7407 (honestSlope a q * denominator a q)

/-- Install the canonical slope hint and the first child return. The enabled
equation holds for distinct points and for doubling. The selectors also
disable it on either identity and on vertical pairs. -/
theorem completeValidatedSlope {b : ChipBody} {c : Controls} {t : Tail} {p q : RecoveryJoinSplit.Point}
    (checked : c.check b t) (controlRun : controlSchedule b c) (ok : slopeGates b c)
    (muxRun : operandSchedule b) (w : Nat → Bool) (one : w 0=true) (hp : p.onCurve)
    (args : Inputs w (coordinates p) (coordinates q)) :
    Trace b 1276 7662 6132 w (fun z => SlopeValues z (coordinates p) (coordinates q)) := by
  let a := coordinates p
  let d := coordinates q
  let s := honestSlope a d
  have raw := completeOperands checked controlRun ok muxRun w one args
  simp only [slopeGates,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,_,_,_,_,_,canon,eqn⟩ := ok
  have hint := takeField raw (by decide) s
  have bounded := takeCanonical hint one (by decide) (by decide) canon (by decide) s (fun _ h => h.2)
  have product := takeField bounded (by decide) (s*denominator a d)
  obtain ⟨v,keep,done⟩ := product
  refine ⟨v,keep,fun z ext => ?_⟩
  obtain ⟨prior,⟨⟨⟨flag,num,den⟩,slope⟩,prod⟩⟩ := done z ext
  refine ⟨fun i hi => ?_,⟨flag.1,den,slope,prod⟩⟩
  by_cases low : i<5877
  · exact prior i low
  rw [show i = 5877+(i-5877) by omega]
  apply equalWhen_complete eqn _ _ (by omega)
  intro enabled
  have active := flag.2.active.symm.trans enabled
  obtain ⟨pa,pb,pv⟩ := of_decide_eq_true active
  have expected := RecoveryJoinSplit.PointAddition.honestEquation p q hp pa pb pv
  exact (PointFrame.same prod num).mpr expected

def finishSchedule (b : ChipBody) : Bool :=
  Forward.check b 8176 10216 1530 &&
    (List.range (64*b.packets-9706)).all fun i => gateAt b (9706+i) [] [] []

def deltaX (a d : F×F) : F :=
  let s := honestSlope a d
  a.1 - (s*s-a.1-d.1)

structure ProductBuses (z : Nat → Bool) (a d : F×F) : Prop extends SlopeValues z a d where
  square : Reads z 7662 (honestSlope a d * honestSlope a d)
  delta : Reads z 9195 (deltaX a d)
  deltaProduct : Reads z 9450 (honestSlope a d * deltaX a d)

theorem completeParent {b : ChipBody} {c : Controls} {t : Tail} {out : Bus}
    (ctl : c.check b t) (tail : t.check b out) (slope : slopeGates b c) (formula : formulaGates b t)
    (ctrlRun : controlSchedule b c) (muxRun : operandSchedule b) (finish : finishSchedule b)
    (w : Nat → Bool) (one : w 0=true) {p q : RecoveryJoinSplit.Point} (hp : p.onCurve) (hq : q.onCurve)
    (args : Inputs w (coordinates p) (coordinates q)) :
    ∃ v, Agree 1276 w v ∧ ∀ z, Agree 11746 v z → b.LocalHolds z ∧
      ProductBuses z (coordinates p) (coordinates q) ∧
      ∀ k : Fin 510, parity z (out[k.val]?.getD #[]).toList = coordBit (coordinates (p.add q)) k := by
  let a := coordinates p
  let d := coordinates q
  let s := honestSlope a d
  let rx := s*s-a.1-d.1
  let dx := a.1-rx
  have checks := formula
  simp only [formulaGates,Bool.and_eq_true,and_assoc] at checks
  obtain ⟨sub1,sub2,sub3,sub4,_⟩ := checks
  obtain ⟨mux,pad⟩ := Bool.and_eq_true_iff.mp finish
  have init := completeValidatedSlope ctl ctrlRun slope muxRun w one hp args
  have sq := takeField init (by decide) (s*s)
  have u1 := takeSub sq one (by decide) (by decide) sub1 (by decide) (by decide)
    (s*s) a.1 (fun _ h => ⟨h.2,h.1.args.x⟩)
  have u2 := takeSub u1 one (by decide) (by decide) sub2 (by decide) (by decide)
    (s*s-a.1) d.1 (fun _ h => ⟨h.2,h.1.1.args.u⟩)
  have u3 := takeSub u2 one (by decide) (by decide) sub3 (by decide) (by decide)
    a.1 rx (fun _ h => ⟨h.1.1.1.args.x,h.2⟩)
  have u4 := takeField u3 (by decide) (s*dx)
  have u5 := takeSub u4 one (by decide) (by decide) sub4 (by decide) (by decide)
    (s*dx) a.2 (fun _ h => ⟨h.2,h.1.1.1.1.1.args.y⟩)
  obtain ⟨v,keep,accept⟩ := takeMux u5 (by decide) mux
  refine ⟨v,keep,fun z ext => ?_⟩
  obtain ⟨gates,facts⟩ := accept z ext
  have buses : ProductBuses z a d := ⟨facts.1.1.1.1.1.1,facts.1.1.1.1.1.2,facts.1.1.2,facts.1.2⟩
  have sat : b.LocalHolds z := by
    intro i
    by_cases low : i.val<9706
    · exact gates i.val low
    · have h := List.all_eq_true.mp pad (i.val-9706) (List.mem_range.mpr (by have := i.isLt;omega))
      rw [show 9706+(i.val-9706)=i.val by omega] at h
      exact (gateAt_iff h z).mpr rfl
  have unit := ((keep 0 (by decide)).trans (ext 0 (by decide))).symm.trans one
  refine ⟨sat,buses,sound sat unit ctl tail slope formula hp hq buses.args ?_⟩
  intro x hx
  rw [(PointFrame.same hx buses.slope).mp rfl]
  exact ⟨fun y hy => (PointFrame.same hy buses.den).mp rfl ▸ buses.mul,
    buses.square,fun y hy => (PointFrame.same hy buses.delta).mp rfl ▸ buses.deltaProduct⟩

def seedOperands (a d : F×F) : Nat → Bool :=
  let w := install (fun _ => true) 1 a.1.val
  let w := install w 256 a.2.val
  let w := install w 511 d.1.val
  let w := install w 766 d.2.val
  install w 1021 (a.1*a.1).val

theorem seedReads (a d : F×F) : Inputs (seedOperands a d) a d := by
  let x := install (fun _ => true) 1 a.1.val
  let y := install x 256 a.2.val
  let u := install y 511 d.1.val
  let v := install u 766 d.2.val
  have k1 := install_keep x 256 a.2.val
  have k2 := install_keep y 511 d.1.val
  have k3 := install_keep u 766 d.2.val
  have k4 := install_keep v 1021 (a.1*a.1).val
  have ev := agree_trans k3 (agree_lower k4 (by decide))
  have eu := agree_trans k2 (agree_lower ev (by decide))
  exact ⟨⟨installField a.1 (agree_trans k1 (agree_lower eu (by decide))),
    installField a.2 eu,installField d.1 ev,installField d.2 k4⟩,
    installField (a.1*a.1) (fun _ _ => rfl)⟩

structure HonestAddition (C : ChipCircuit) extends PositionalPorts.AdditionFamily C where
  controlRun : controlSchedule member.group.body c
  operandRun : operandSchedule member.group.body
  finishRun : finishSchedule member.group.body

def honestAddition {C : ChipCircuit} (f : PositionalPorts.AdditionFamily C) : Option (HonestAddition C) := do
  if h : controlSchedule f.member.group.body f.c && operandSchedule f.member.group.body &&
      finishSchedule f.member.group.body then
    let ⟨first,finish⟩ := Bool.and_eq_true_iff.mp h
    let ⟨controls,operands⟩ := Bool.and_eq_true_iff.mp first
    return ⟨f,controls,operands,finish⟩
  else none

theorem HonestAddition.parent {C : ChipCircuit} (f : HonestAddition C)
    {p q : RecoveryJoinSplit.Point} (hp : p.onCurve) (hq : q.onCurve) :
    ∃ v, v 0=true ∧ f.member.group.body.LocalHolds v ∧ ProductBuses v (coordinates p) (coordinates q) ∧
      ∀ k : Fin 510, parity v (f.chip.output[k.val]?.getD #[]).toList = coordBit (coordinates (p.add q)) k := by
  obtain ⟨v,keep,done⟩ := completeParent f.controls f.result f.slope f.formula f.controlRun f.operandRun
    f.finishRun _ rfl hp hq (seedReads (coordinates p) (coordinates q))
  exact ⟨v,(keep 0 (by decide)).symm,done v (fun _ _ => rfl)⟩

/-- Both products and the square use the same parent assignment, with each
of their 255-bit operand and return buses linked bit for bit. -/
theorem HonestAddition.withProducts {C : ChipCircuit} (f : HonestAddition C) {m sq : ChipDef}
    (multiply : ResidueIdentity.ProductFrame m false) (square : ResidueIdentity.ProductFrame sq true)
    {p q : RecoveryJoinSplit.Point} (hp : p.onCurve) (hq : q.onCurve) :
    ∃ v c₁ c₂ c₃, v 0=true ∧ f.member.group.body.LocalHolds v ∧
      ProductBuses v (coordinates p) (coordinates q) ∧
      ChordFrame.ProductConnection m false v 6896 6641 7407 c₁ ∧
      ChordFrame.ProductConnection sq true v 6896 6896 7662 c₂ ∧
      ChordFrame.ProductConnection m false v 6896 9195 9450 c₃ ∧
      ∀ k : Fin 510, parity v (f.chip.output[k.val]?.getD #[]).toList = coordBit (coordinates (p.add q)) k := by
  obtain ⟨v,unit,sat,b,ret⟩ := f.parent hp hq
  obtain ⟨c₁,h₁⟩ := ChordFrame.connectProduct multiply b.slope b.den b.mul
  obtain ⟨c₂,h₂⟩ := ChordFrame.connectProduct square b.slope b.slope b.square
  obtain ⟨c₃,h₃⟩ := ChordFrame.connectProduct multiply b.slope b.delta b.deltaProduct
  exact ⟨v,c₁,c₂,c₃,unit,sat,b,h₁,h₂,h₃,ret⟩

end Ironwood.R1CS.Circuit.JoinSplit.PointFrame
