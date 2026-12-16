import Proofs.Hash.Sinsemilla.Positional.Double

/-! Field equations of jsPositional. These quantify over the slope, including
its unconstrained value in the equal-point branch. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open RecoveryJoinSplit RecoveryJoinSplit.PallasGroup Sequential
open RecoveryJoinSplit.PointAddition (coordinates formula)
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
noncomputable section

abbrev XY := F × F
def xy (p : G) := coordinates (forget p)

def guard (a b d : XY) : Prop :=
  a.2 ≠ 0 ∧ a.1 ≠ d.1 ∧ (a.1 = b.1 → a.2.val.testBit 0 = b.2.val.testBit 0)

def equations (a b d : XY) (s : F) (out : XY) : Prop :=
  guard a b d ∧ (a.1 ≠ b.1 → s * (b.1-a.1) = b.2-a.2) ∧
  out = if a.1 = b.1 then d else formula a b s

theorem y_ne (p : G) : (xy p).2 ≠ 0 ↔ p ≠ 0 := by
  cases p with
  | zero => simp [xy,forget,coordinates,show (0:G)=.zero from rfl]
  | some x y h =>
    exact iff_of_true (affine_y_ne_zero ((nonsingular x y).mp h)) (by intro e; cases e)

theorem dx {p t : G} (hp : p ≠ 0) (ht : t ≠ 0) :
    (xy p).1 ≠ (xy t).1 ↔ distinctX (forget p) (forget t) := by
  cases p with
  | zero => exact (hp rfl).elim
  | some x y _ =>
    cases t with
    | zero => exact (ht rfl).elim
    | some u v _ => exact (bne_iff_ne (a:=x) (b:=u)).symm

private theorem same {p t : G} (hp : p ≠ 0) (ht : t ≠ 0) (h : (xy p).1 = (xy t).1) :
    (xy p).2.val.testBit 0 = (xy t).2.val.testBit 0 ↔ p=t := by
  refine ⟨fun parity => ?_,by rintro rfl; rfl⟩
  by_contra ne
  have different : forget p ≠ forget t := by
    intro e
    apply ne
    cases p <;> cases t <;> simp_all [forget]
    exact Point.affine.inj e
  have test := (Chord.admissible_iff _ _ (forget_onCurve p) (forget_onCurve t)).mpr (.inl different)
  exact test ((y_ne p).mpr hp) ((y_ne t).mpr ht) h parity

theorem double_ne {t : G} (ht : t ≠ 0) : t+t ≠ 0 :=
  ((distinct _ _).mp (equal_allowed ht).1.1).2.1

theorem guard_iff (p t : G) (ht : t ≠ 0) :
    guard (xy p) (xy t) (xy (t+t)) ↔ allowed p t := by
  constructor
  · rintro ⟨nz,dd,par⟩
    have hp := (y_ne _).mp nz
    refine ⟨(dx hp (double_ne ht)).mp dd,?_⟩
    intro opposite
    have xx : (xy p).1 = (xy t).1 := by
      by_contra fail
      exact ((distinct _ _).mp ((dx hp ht).mp fail)).2.2.2 opposite
    have eq := (same hp ht xx).mp (par xx)
    exact double_ne ht (add_eq_zero_iff_eq_neg.mpr (eq.symm.trans opposite))
  · rintro ⟨diff,ne⟩
    have hp := ((distinct _ _).mp diff).1
    refine ⟨(y_ne _).mpr hp,(dx hp (double_ne ht)).mpr diff,fun xx => ?_⟩
    apply (same hp ht xx).mpr
    by_contra neq
    exact (dx hp ht).mpr ((distinct p t).mpr ⟨hp,ht,neq,ne⟩) xx

theorem stepExact (p t : G) (ht : t ≠ 0) (out : XY) :
    (∃ s, equations (xy p) (xy t) (xy (t+t)) s out) ↔
      allowed p t ∧ out = xy (p+t) := by
  have value (ok : allowed p t) (s : F)
      (slope : (xy p).1 ≠ (xy t).1 → s*((xy t).1-(xy p).1)=(xy t).2-(xy p).2) :
      (if (xy p).1=(xy t).1 then xy (t+t) else formula (xy p) (xy t) s) = xy (p+t) := by
    have hp := ((distinct _ _).mp ok.1).1
    split
    · rename_i xx
      rw [(same hp ht xx).mp (((guard_iff p t ht).mpr ok).2.2 xx)]
    · rename_i xx
      have h := Chord.correct _ _ (forget_onCurve p) (forget_onCurve t) s
        (fun _ _ e => (xx e).elim) (fun _ _ => slope)
      change Chord.output (xy p) (xy t) s = _ at h
      rw [Chord.output,ite_eq_right ((y_ne _).mpr hp),ite_eq_right ((y_ne _).mpr ht),ite_eq_right xx] at h
      exact h.trans (congrArg coordinates (forget_add p t).symm)
  constructor
  · rintro ⟨s,control,slope,r⟩
    have ok := (guard_iff p t ht).mp control
    exact ⟨ok,r.trans (value ok s slope)⟩
  · rintro ⟨ok,rfl⟩
    have control := (guard_iff p t ht).mpr ok
    have slope := Chord.honestEquation (xy p) (xy t) control.1 ((y_ne _).mpr ht)
    exact ⟨_,control,slope,(value ok _ slope).symm⟩

end
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
