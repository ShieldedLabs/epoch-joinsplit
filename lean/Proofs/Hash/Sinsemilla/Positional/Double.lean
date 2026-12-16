import Spec.RecoveryJoinSplit
import Proofs.Hash.Sinsemilla.Positional.Domain

/-! The positional evaluation of the *partial* sequential hash.
The table entry T and its double must be selected by the same digit.
These are group-level results independent of any exported circuit. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open RecoveryJoinSplit RecoveryJoinSplit.PallasGroup Sequential
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
noncomputable section

/-- Two finite points with the same x coordinate are equal or inverses. -/
theorem distinct (a b : G) : distinctX (forget a) (forget b) ↔
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b := by
  cases a with
  | zero => simp [forget,distinctX,show (0:G)=.zero from rfl]
  | some x y ha =>
    cases b with
    | zero => simp [forget,distinctX,show (0:G)=.zero from rfl]
    | some u v hb =>
      have h : y*y=x*x*x+5 := (nonsingular x y).mp ha
      have k : v*v=u*u*u+5 := (nonsingular u v).mp hb
      have ny : curve.negY u v = -v := by simp [curve,WeierstrassCurve.Affine.negY]
      have neg : -(.some u v hb : G) = .some u (curve.negY u v) _ := rfl
      rw [neg]
      have test (p q : Base) : (p != q) = true ↔ p ≠ q := bne_iff_ne
      rw [show distinctX (forget (.some x y ha)) (forget (.some u v hb)) = true ↔ x ≠ u from test x u]
      simp only [show (0:G)=.zero from rfl,ny]
      by_cases e : x=u
      · subst u
        have sq : y^2=v^2 := by simpa only [pow_two] using h.trans k.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq <;> simp [eq]
      · simp [e]

private theorem twice_injective : Function.Injective (fun a : G => (2:Nat) • a) := by
  intro a b he
  dsimp only at he
  by_contra ne
  have h : (2:Nat) • (a-b)=(0:Nat) • (a-b) := by rw [nsmul_sub,he,sub_self,zero_nsmul]
  have ht := nsmul_inj_mod.mp h
  rw [order_of_nonzero _ (sub_ne_zero.mpr ne),Nat.mod_eq_of_lt (by decide : 2<scalarModulus),
    Nat.zero_mod] at ht
  contradiction

private theorem scale_injective (n : Nat) : Function.Injective (fun a : G => (2^n : Nat) • a) := by
  induction n with
  | zero => simp [Function.Injective]
  | succ n ih =>
    intro x y h
    dsimp only at h
    rw [pow_succ',mul_nsmul,mul_nsmul] at h
    exact twice_injective (ih h)

def allowed (p t : G) : Prop :=
  distinctX (forget p) (forget (t+t)) ∧ p ≠ -t

theorem allowed_iff (a s : G) (n : Nat) :
    allowed ((2^(n+1) : Nat) • a) ((2^n : Nat) • s) ↔
      (distinctX (forget a) (forget s) && distinctX (forget (a+s)) (forget a)) := by
  let k : Nat := 2^n
  have inj : Function.Injective (fun x : G => k • x) := scale_injective n
  have nz (x : G) : k • x = 0 ↔ x=0 := by simpa using inj.eq_iff (a:=x) (b:=0)
  have dn (x : G) : (2:Nat) • x = 0 ↔ x=0 := by simpa using twice_injective.eq_iff (a:=x) (b:=0)
  have flip : a+s = -a ↔ (2:Nat) • a = -s := by
    rw [←add_eq_zero_iff_eq_neg,←add_eq_zero_iff_eq_neg,two_smul]
    rw [add_right_comm]
  rw [allowed,Bool.and_eq_true,distinct,distinct,distinct,pow_succ',mul_nsmul,←nsmul_add,←two_smul ℕ s]
  change (k • ((2:Nat) • a) ≠ 0 ∧ k • ((2:Nat) • s) ≠ 0 ∧
    k • ((2:Nat) • a) ≠ k • ((2:Nat) • s) ∧ k • ((2:Nat) • a) ≠ -(k • ((2:Nat) • s))) ∧
    k • ((2:Nat) • a) ≠ -(k • s) ↔ _
  simp only [ne_eq,nz,dn,←neg_nsmul,inj.eq_iff,twice_injective.eq_iff,flip,add_eq_left,
    add_eq_zero_iff_eq_neg]
  tauto

/-- In the exceptional branch the selected table point is the accumulator.
The other equal-x possibility is excluded by the second guard. -/
def step (p t : G) : G :=
  if distinctX (forget p) (forget t) then p+t else t+t

theorem step_eq {p t : G} (ok : allowed p t) : step p t = p+t := by
  obtain ⟨h,notInv⟩ := ok
  obtain ⟨hp,hd,_⟩ := (distinct _ _).mp h
  have ht : t ≠ 0 := fun e => hd (by simp [e])
  by_cases same : p=t
  · subst p
    simp [step]
  · rw [step,ite_eq_left ((distinct p t).mpr ⟨hp,ht,same,notInv⟩)]

/-- A nonzero equal pair must succeed locally, even under the sequential guards. -/
theorem equal_allowed {t : G} (h : t ≠ 0) : allowed t t ∧ step t t = t+t := by
  have small (m : Nat) (lo : 0 < m) (hi : m < scalarModulus) : m • t ≠ 0 := by
    intro z
    rw [←zero_nsmul t] at z
    have k := nsmul_inj_mod.mp z
    rw [order_of_nonzero _ h,Nat.mod_eq_of_lt hi,Nat.zero_mod] at k
    exact (Nat.ne_of_gt lo) k
  have two : t+t ≠ 0 := by rw [←two_smul ℕ]; exact small 2 (by decide) (by decide)
  have three := small 3 (by decide) (by decide)
  rw [show (3:Nat)=2+1 from rfl,add_nsmul,two_smul,one_nsmul,_root_.add_assoc] at three
  have ok : allowed t t := by
    refine ⟨(distinct _ _).mpr ⟨h,two,?_,?_⟩,?_⟩
    · exact fun e => h (add_eq_left.mp e.symm)
    · exact mt add_eq_zero_iff_eq_neg.mpr three
    · exact mt add_eq_zero_iff_eq_neg.mpr two
  exact ⟨ok,step_eq ok⟩

open scoped Classical in
def evaluate (p : G) : List (List Bool) → Option Point
  | [] => some (forget p)
  | x::xs =>
    let t := (2^xs.length : Nat) • Domain.generator (chunkDigit x)
    if allowed p t then evaluate (step p t) xs else none

private theorem update (n : Nat) (a s : G) :
    (2^(n+1) : Nat) • a + (2^n : Nat) • s = (2^n : Nat) • ((a+s)+a) := by
  rw [pow_succ',mul_nsmul,two_smul,←nsmul_add,add_right_comm]

attribute [local irreducible] Orchard.parameters

/-- Equality includes failure, for every initial point and every message.
Digits are exactly those of the independent Orchard specification. -/
theorem chain_eq (xs : List (List Bool)) (a : G) :
    evaluate ((2^xs.length : Nat) • a) xs = chain Orchard.parameters (forget a) xs := by
  induction xs generalizing a with
  | nil => simp [evaluate,chain]
  | cons x xs ih =>
    let s := Domain.generator (chunkDigit x)
    have sg : forget s = Orchard.parameters.sinsemilla (chunkDigit x) := by
      simp only [s,Domain.generator,forget_lift]
    rw [List.length_cons,evaluate,chain,←sg,←forget_add]
    split
    · rename_i ok
      rw [ite_eq_left ((allowed_iff a s xs.length).mp ok),step_eq ok,update,ih,forget_add,forget_add]
    · rename_i reject
      rw [ite_eq_right (mt (allowed_iff a s xs.length).mpr reject)]

theorem hash_eq (a : G) (msg : List Bool) :
    let xs := msg.toChunks 10
    evaluate ((2^xs.length : Nat) • a) xs = Sequential.hash Orchard.parameters (forget a) msg :=
  chain_eq _ a

end
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
