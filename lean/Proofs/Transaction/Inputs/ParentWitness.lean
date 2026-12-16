import Proofs.Transaction.Inputs.ParentData

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit PoseidonProof PositionalPorts PointFrame PointSelectors PackedAdder Reduction
set_option maxRecDepth 400
attribute [local irreducible] permutation psi Orchard.parameters openNote openInput keys

structure InputWriter (b : ChipBody) (p : ReturnPins) where
  gd : PrivatePoint.Writer VariableBase.inputGd b
  gdClear : clear (inputRegion p) 1281 3835
  rhoClear : clear (inputRegion p) 4417 4673
  scalarClear : clear (inputRegion p) 6203 7226
  high : equalityGate b 2049 4416 none
  rho : Canonical.check b 2050 4161 4417 baseModulus
  select : wordMux b 2307 [766] 256 511 4673
  cm : p.inputCmx=5438
  add : FieldAdd.check b 2562 6203 5948 6458 6714 6971 baseModulus
  padding : (List.range (64*b.packets-3330)).all fun i => gateAt b (3330+i) [] [] []

def inputWriter? (b : ChipBody) (p : ReturnPins) : Option (InputWriter b p) := do
  let gd ← PrivatePoint.writer? VariableBase.inputGd b
  if ok : clear (inputRegion p) 1281 3835 ∧ clear (inputRegion p) 4417 4673 ∧ clear (inputRegion p) 6203 7226 ∧
      equalityGate b 2049 4416 none ∧ Canonical.check b 2050 4161 4417 baseModulus ∧
      wordMux b 2307 [766] 256 511 4673 ∧ p.inputCmx=5438 ∧ FieldAdd.check b 2562 6203 5948 6458 6714 6971 baseModulus ∧
      (List.range (64*b.packets-3330)).all (fun i => gateAt b (3330+i) [] [] []) then
    let ⟨c1,c2,c3,hi,r,sel,cm,add,pad⟩ := ok
    return ⟨gd,c1,c2,c3,hi,r,sel,cm,add,pad⟩
  else none

structure InputProducts (t : Transfer) (j : Fin 2) (w : Nat → Bool) : Prop where
  coordinates : PrivatePoint.Products VariableBase.inputGd (t.inputs j).gd w
  poseidon : Reads w 6203 (permutation t j)
  scalar : Reads w 6971 (permutation t j+psi t j)

private theorem onlyChange {k endPin : Nat} (w a : Nat → Bool) (keep : Agree k w a)
    (order : k≤endPin) :
    let u := fun p => if p<endPin then a p else w p
    (∀ p, p<k ∨ endPin≤p → u p=w p) ∧ Agree endPin a u := by
  constructor
  · intro p whereAt
    rcases whereAt with lo|hi
    · simp [show p<endPin by omega,keep p lo]
    · simp [show ¬p<endPin by omega]
  · intro p hp; simp [hp]

private theorem allGates {b : ChipBody} {p} (wr : InputWriter b p) (u : Nat → Bool)
    (pointOK : PrefixHolds b u 2049) (high : u 4416=false)
    (rangeOK : ∀ i<257, HoldsAt b u (2050+i)) (selectOK : ∀ i<255, HoldsAt b u (2307+i))
    (addOK : ∀ i<768, HoldsAt b u (2562+i)) : b.LocalHolds u := by
  intro eqn
  by_cases gd : eqn.val<2049
  · exact pointOK _ gd
  by_cases hi : eqn.val=2049
  · obtain ⟨_,x,y,z⟩ := of_decide_eq_true wr.high
    change ((b.localA.pins eqn.val).foldl _ false && (b.localB.pins eqn.val).foldl _ false)=(b.localC.pins eqn.val).foldl _ false
    simp [hi,x,y,z,high]
  by_cases ro : eqn.val<2307
  · have cert := rangeOK (eqn.val-2050) (by omega)
    rwa [show 2050+(eqn.val-2050)=eqn.val by omega] at cert
  by_cases select : eqn.val<2562
  · have cert := selectOK (eqn.val-2307) (by omega)
    rwa [show 2307+(eqn.val-2307)=eqn.val by omega] at cert
  by_cases sum : eqn.val<3330
  · have eqnAt := addOK (eqn.val-2562) (by omega)
    rwa [show 2562+(eqn.val-2562)=eqn.val by omega] at eqnAt
  · have padding := List.all_eq_true.mp wr.padding (eqn.val-3330) (List.mem_range.mpr (by have := eqn.isLt;omega))
    rw [show 3330+(eqn.val-3330)=eqn.val by omega] at padding
    exact (gateAt_iff padding u).mpr rfl

private theorem throughRho {g : RootGroups} (wr : InputWriter g.input.body g.pins) {s t j}
    (h : transferRules Orchard.parameters s t) (w : Nat → Bool) (unit : w 0=true) (raw : InputValues g.pins t j w) :
    ∃ c : Nat → Bool, c 0=true ∧ InputValues g.pins t j c ∧ ∀ u, Agree 4673 c u →
      PrivatePoint.Products VariableBase.inputGd (t.inputs j).gd u ∧ PrefixHolds g.input.body u 2049 ∧
      ∀ i<257, HoldsAt g.input.body u (2050+i) := by
  obtain ⟨a,keep,point⟩ := PrivatePoint.splice wr.gd w unit (inputGd (g:=g) raw (h.2.2 j).1)
    (by intro z eqn k hk;exact (Nat.not_lt_zero _ hk).elim)
  have unitA : a 0=true := (keep _ (Or.inl (by decide))).trans unit
  have args : InputValues g.pins t j a := fun i k hk => (keep _ (clearPin wr.gdClear i hk)).trans (raw i k hk)
  obtain ⟨b,kb,good⟩ := Canonical.complete wr.rho a unitA (by decide) _ (rhoRead args) (t.inputs j).rho.isLt (by decide)
  let c := fun p => if p<4673 then b p else a p
  have clip := onlyChange (endPin:=4673) a b kb (by decide)
  have argsC : InputValues g.pins t j c := fun i k hk => (clip.1 _ (clearPin wr.rhoClear i hk)).trans (args i k hk)
  refine ⟨c,(clip.1 0 (Or.inl (by decide))).trans unitA,argsC,fun u ext => ?_⟩
  have fromB := agree_trans clip.2 ext
  have fromA : Agree 4417 a u := agree_trans kb (agree_lower fromB (by decide))
  obtain ⟨gates,products⟩ := point u (agree_lower fromA (by decide))
  exact ⟨products,gates,good u fromB⟩

private theorem sumRead {w : Nat → Bool} {pin : Nat} (x y : Base)
    (value : (Canonical.value w pin).toNat=(x.val+y.val)%baseModulus) : Reads w pin (x+y) := value

private theorem scalarBlock {g : RootGroups} (wr : InputWriter g.input.body g.pins) (c : Nat → Bool)
    (one : c 0=true) (x y : Base) (ys : Reads c 5948 y) :
    ∃ u : Nat → Bool, (∀ a, a<6203 ∨ 7226≤a → u a=c a) ∧ Reads u 6203 x ∧ Reads u 6971 (x+y) ∧
      ∀ i<768, HoldsAt g.input.body u (2562+i) := by
  let d := Reduction.install c 6203 x.val
  have kd : Agree 6203 c d := install_keep _ _ _
  have ps : Reads d 6203 x := installField x (w:=c) (fun _ _ => rfl)
  have psid : Reads d 5948 y := (congrArg BitVec.toNat (FieldAdd.read_keep (x:=5948) (width:=255) kd (by decide))).symm.trans ys
  obtain ⟨e,ke,last⟩ := FieldAdd.complete wr.add (by decide) d ((kd 0 (by decide)).symm.trans one)
    (by decide) (by decide) x.val y.val ps psid x.isLt y.isLt
  let u := fun p => if p<7226 then e p else c p
  have clipE := onlyChange (endPin:=7226) c e (agree_trans kd (agree_lower ke (by decide))) (by decide)
  have fromD : Agree 6458 d u := agree_trans ke (agree_lower clipE.2 (by decide))
  obtain ⟨scalar,addGates⟩ := last u clipE.2
  have perm : Reads u 6203 x :=
    (congrArg BitVec.toNat (FieldAdd.read_keep (x:=6203) (width:=255) fromD (by decide))).symm.trans ps
  exact ⟨u,clipE.1,perm,sumRead x y scalar,addGates⟩

/-- Construct a whole input parent with the independently derived recipient,
Poseidon result and note randomness, including the scalar consumed by the
nullifier fixed-base multiplication. -/
theorem completeInput {g : RootGroups} (wr : InputWriter g.input.body g.pins) {s t j}
    (h : transferRules Orchard.parameters s t) (w : Nat → Bool) (unit : w 0=true) (raw : InputValues g.pins t j w) :
    ∃ u, u 0=true ∧ g.input.body.LocalHolds u ∧ InputValues g.pins t j u ∧ InputProducts t j u := by
  obtain ⟨c,one,argsC,early⟩ := throughRho wr h w unit raw
  have psiC : Reads c 5948 (psi t j) := by simpa only [wr.cm] using psiRead argsC
  obtain ⟨u,keep,perm,sum,add⟩ := scalarBlock wr c one (permutation t j) (psi t j) psiC
  have argsU : InputValues g.pins t j u := fun i k hk => (keep _ (clearPin wr.scalarClear i hk)).trans (argsC i k hk)
  obtain ⟨products,point,range⟩ := early u (fun k hk => (keep k (Or.inl (by omega))).symm)
  exact ⟨u,(keep 0 (Or.inl (by decide))).trans one,allGates wr u point (rhoHigh argsU) range (selectViewing wr.select argsU) add,
    argsU,⟨products,perm,sum⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
