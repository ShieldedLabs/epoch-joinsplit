import Proofs.Curve.FixedBase.Caller
import Proofs.Arithmetic.Binary.ForwardGates

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder Reduction PositionalPorts ParameterCheck RecoveryJoinSplit.PallasGroup

private def length (width j : Nat) := (2^(bits width j+1)-4)+resultBits width j

/-- Pin immediately after the last output bit of this lookup. A noninitial
window reserves the next 510 pins for its called point sum. -/
def sumPin (width j : Nat) := (cursor width j).1+length width j

private def step (b : ChipBody) (width j : Nat) :=
  Forward.check b (cursor width j).2 (cursor width j).1 (length width j)

private theorem cursor_next (width j : Nat) :
    cursor width (j+1)=(sumPin width j+(if j=0 then 0 else 510),(cursor width j).2+length width j) := rfl

private theorem program {b : ChipBody} (width n : Nat) (steps : ∀ j<n, step b width j=true)
    (points : Nat → RecoveryJoinSplit.Point) (seed : Nat → Bool) :
    ∃ v, Agree 256 seed v ∧ ∀ z, Agree (cursor width n).1 v z →
      PrefixHolds b z (cursor width n).2 ∧ ∀ j<n, 0<j → PointAt z (sumPin width j) (points j) := by
  induction n with
  | zero => exact ⟨seed,fun _ _ => rfl,fun _ _ => ⟨fun i hi => by simp [cursor] at hi,
      fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩⟩
  | succ n ih =>
    obtain ⟨v,seedOK,previous⟩ := ih (fun j hj => steps j (by omega))
    obtain ⟨w,old,lookup⟩ := Forward.complete (steps n (by omega)) v
    let ret := sumPin width n
    let u := install w ret (pointWord (points n))
    have inputSpace (j : Nat) : 256≤(cursor width j).1 := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ih => rw [cursor_next];dsimp [sumPin];omega
    have low : (cursor width n).1≤ret := Nat.le_add_right ..
    have top : ret≤(cursor width (n+1)).1 := by rw [cursor_next];exact Nat.le_add_right ..
    have keep := install_keep w ret (pointWord (points n))
    refine ⟨u,agree_trans seedOK (agree_lower (agree_trans old (agree_lower keep low)) (inputSpace n)),?_⟩
    intro z hz
    have same := agree_trans keep (agree_lower hz top)
    obtain ⟨prefixGates,prefixPoints⟩ := previous z (agree_trans old (agree_lower same low))
    refine ⟨?_,?_⟩
    · intro e he
      rw [cursor_next] at he
      by_cases before : e<(cursor width n).2
      · exact prefixGates e before
      · have h := lookup z same (e-(cursor width n).2) (by dsimp only at he;omega)
        simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt before)] using h
    · intro j hj positive
      by_cases before : j<n
      · exact prefixPoints j before positive
      · have eqn : j=n := by omega
        subst j
        intro k
        have endPin : (cursor width (n+1)).1=ret+510 := by
          rw [cursor_next,ite_eq_right (by omega : n≠0)]
        rw [←hz _ (by rw [endPin];have := k.isLt;change ret+k.val<ret+510;omega)]
        simpa only [u,ret,install,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left]
          using pointWordBit (points n) k

structure FrameWriter {C params width base} (f : Family C params width base) : Prop where
  steps : ∀ j : Fin (count width), step f.member.group.body width j.val
  padding : ∀ i : Fin (64*f.member.group.body.packets-(cursor width (count width)).2),
    gateAt f.member.group.body ((cursor width (count width)).2+i.val) [] [] []
  returns : f.chip.output=Array.ofFn fun k : Fin 510 => #[sumPin width (count width-1)+k.val]
  sites : ∀ j : Fin (count width-1), ∃ site ∈ f.chip.calls[j.val]?.toList,
    site.retPin=sumPin width (j.val+1) ∧ site.retBits=510

def frameWriter? {C params width base} (f : Family C params width base) : Option (PLift (FrameWriter f)) := do
  if ok : (∀ j : Fin (count width), step f.member.group.body width j.val=true) ∧
      (∀ i : Fin (64*f.member.group.body.packets-(cursor width (count width)).2),
        gateAt f.member.group.body ((cursor width (count width)).2+i.val) [] [] []=true) ∧
      f.chip.output=Array.ofFn (fun k : Fin 510 => #[sumPin width (count width-1)+k.val]) ∧
      (∀ j : Fin (count width-1), (f.chip.calls[j.val]?).any fun site =>
        site.retPin==sumPin width (j.val+1) && site.retBits==510) then
    return ⟨⟨ok.1,ok.2.1,ok.2.2.1,by
      intro j
      have found := ok.2.2.2 j
      cases h : f.chip.calls[j.val]? with
      | none => simp [h] at found
      | some s => exact ⟨s,by simp,by simpa [h] using found⟩⟩⟩
  else none

structure FixedFrame {C params width base} (f : Family C params width base) (seed w : Nat → Bool) : Prop where
  inputs : Agree 256 seed w
  gates : f.member.group.body.LocalHolds w
  accumulators : ∀ j : Fin (count width), 0<j.val → PointAt w (sumPin width j.val) (prefixPoint width (j.val+1) base w)
  lookups : ∀ j : Fin (count width), PointAt w (windowAt width j.val).output (entry width j.val base w) ∧
    (resultBits width j.val=765 → SquareAt w ((windowAt width j.val).output+510) (entry width j.val base w))
  result : ∀ k : Fin 510, parity w (f.chip.output[k.val]?.getD #[]).toList =
    PointFrame.coordBit (RecoveryJoinSplit.PointAddition.coordinates
      (((bases RecoveryJoinSplit.Orchard.parameters).get base).scale (RecoveryJoinSplit.scalar (scalar seed)))) k

theorem FrameWriter.complete {C params width base pos} {f : Family C params width base} (plan : FrameWriter f)
    (parameters : ParameterCheck.check params width pos) (hw : width=4 ∨ width=8)
    (seed : Nat → Bool) (unit : seed 0=true) : ∃ w, FixedFrame f seed w := by
  let n := count width
  have many : 1<n := by rcases hw with rfl|rfl <;> decide
  let points := fun j => prefixPoint width (j+1) base seed
  obtain ⟨w,keep,ready⟩ := program width n (fun j hj => plan.steps ⟨j,hj⟩) points seed
  obtain ⟨prefixGates,sums⟩ := ready w (fun _ _ => rfl)
  have scalarSame : scalar w=scalar seed := by
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
    exact (keep (1+i) (by omega)).symm
  have sat : f.member.group.body.LocalHolds w := by
    intro e
    change HoldsAt _ _ _
    by_cases h : e.val<(cursor width n).2
    · exact prefixGates _ h
    · have hg := plan.padding ⟨e.val-(cursor width n).2,by have := e.isLt;change e.val-(cursor width n).2<64*f.member.group.body.packets-(cursor width n).2;omega⟩
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at hg
      exact (gateAt_iff hg w).mpr rfl
  refine ⟨w,keep,sat,?_,?_,?_⟩
  · intro j hj
    simpa only [points,prefixPoint,scalarSame] using sums j.val j.isLt hj
  · intro j
    apply entryPins
    have check := List.all_eq_true.mp f.windows j (List.mem_finRange _)
    cases table : params.fixedTables[base.val]?.bind (·[j.val]?) with
    | none => simp [table] at check
    | some t =>
      simp only [table] at check
      exact windowValue parameters hw base j table check sat ((keep 0 (by decide)).symm.trans unit)
  · intro k
    have last := sums (n-1) (by omega) (by omega) k
    rw [plan.returns,Array.getElem?_ofFn,dite_eq_left k.isLt]
    change (w (sumPin width (n-1)+k.val) ^^ false)=_
    rw [Bool.xor_false,last]
    simp only [points,prefixPoint,show n-1+1=n by omega,n,prefix_end hw,asStatement]

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
