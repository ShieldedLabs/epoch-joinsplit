import Proofs.Arithmetic.Binary.ForwardGates

namespace Ironwood.R1CS.Circuit.JoinSplit.Forward
open PackedAdder Reduction

private def restB (b : ChipBody) (e dst : Nat) := (b.localB.pins e).toList.erase dst
private def cForm (b : ChipBody) (e : Nat) := (b.localC.pins e).toList

/-- A physical linear equality with the fresh pin on its B side and the
global unit as its A side. -/
def linear (b : ChipBody) (e dst : Nat) : Bool :=
  let r := restB b e dst
  let c := cForm b e
  (r++c).all (·<dst) && gateAt b e [0] (dst::r) c

private theorem oldParity {u z : Nat → Bool} {p : Nat} (keep : Agree p u z) (f : List Nat)
    (old : f.all (·<p)) : parity u f=parity z f := by
  induction f with
  | nil => rfl
  | cons q f ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at old
    simp only [parity,keep q old.1,ih old.2]

private theorem linearWitness {b : ChipBody} {e p : Nat} (ok : linear b e p) (w : Nat → Bool)
    (one : w 0=true) (positive : 0<p) :
    ∃ v, Agree p w v ∧ ∀ z, Agree (p+1) v z → HoldsAt b z e := by
  let val := parity w (restB b e p) ^^ parity w (cForm b e)
  let v := fun k => if k=p then val else w k
  have keep : Agree p w v := fun k hk => by simp [v,show k≠p by omega]
  refine ⟨v,keep,fun z ext => ?_⟩
  have old := agree_trans keep (agree_lower ext (by omega : p≤p+1))
  have unit := (old 0 positive).symm.trans one
  have pivot : z p=val := by rw [←ext p (by omega)];simp [v]
  simp only [linear,List.all_append,Bool.and_eq_true] at ok
  apply (gateAt_iff ok.2 z).mpr
  simp only [parity,unit,Bool.xor_false,Bool.true_and,pivot,val,←oldParity old _ ok.1.1,←oldParity old _ ok.1.2]
  generalize parity w (restB b e p)=a
  generalize parity w (cForm b e)=c
  cases a <;> cases c <;> rfl

def checkPivots (b : ChipBody) (e p n : Nat) : Bool :=
  (List.range n).all fun i => gate b (e+i) (p+i) || linear b (e+i) (p+i)

/-- Construct any run of ordered fresh outputs, including both AND gates
and the unit-times-linear equations used in aligned masked additions. -/
theorem completePivots {b : ChipBody} {e p n : Nat} (ok : checkPivots b e p n) (w : Nat → Bool)
    (one : w 0=true) (positive : 0<p) :
    ∃ v, Agree p w v ∧ ∀ z, Agree (p+n) v z → ∀ i<n, HoldsAt b z (e+i) := by
  induction n with
  | zero => exact ⟨w,fun _ _ => rfl,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have prev : checkPivots b e p n := List.all_eq_true.mpr fun i hi =>
      List.all_eq_true.mp ok i (List.mem_range.mpr (by have := List.mem_range.mp hi;omega))
    obtain ⟨v,kv,gv⟩ := ih prev
    have next := Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok n (List.mem_range.mpr (by omega)))
    have extend : ∃ u, Agree (p+n) v u ∧ ∀ z, Agree (p+n+1) u z → HoldsAt b z (e+n) := by
      rcases next with prod|affine
      · have run : check b (e+n) (p+n) 1 := by simpa [check] using prod
        obtain ⟨u,keep,last⟩ := complete run v
        exact ⟨u,keep,fun z h => by simpa only [Nat.add_zero] using last z h 0 (by decide)⟩
      · exact linearWitness affine v ((kv 0 positive).symm.trans one) (by omega)
    obtain ⟨u,ku,gu⟩ := extend
    refine ⟨u,agree_trans kv (agree_lower ku (by omega)),fun z h i hi => ?_⟩
    have hk : Agree (p+n+1) u z := by simpa only [Nat.add_assoc] using h
    by_cases small : i<n
    · exact gv z (agree_trans ku (agree_lower hk (by omega))) i small
    · exact (show i=n by omega) ▸ gu z hk

end Ironwood.R1CS.Circuit.JoinSplit.Forward
