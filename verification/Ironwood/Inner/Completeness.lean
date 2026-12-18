module
public import Ironwood.Inner.Reduction
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary BinaryR1CS Polynomial Finset
open scoped Classical

variable {Q : Type} {O : Q → Type} (draw : ∀ q, O q)

/-- Run the actual Drift algorithm at an arbitrary fixed, admissible oracle. -/
def run {X : Type} : Algo O X → X
  | .done x => x
  | .query q next => run (next (draw q))

@[simp] theorem run_bind {X Y : Type} (a : Algo O X) (f : X → Algo O Y) :
    run draw (a.bind f) = run draw (f (run draw a)) := by
  induction a with
  | done => rfl
  | query q next ih => exact ih (draw q)

variable {A B C U V W M L : Type} {p : A → U → Prop} {q : B → V → Prop} {r : C → W → Prop}

def Correct (R : Reduction (O := O) (.input p U) (.input q V) M) :=
  ∀ x w, p x w →
    let mv := run draw (R.prove x w)
    q (run draw (R.reduce x mv.1)) mv.2

theorem Correct.compose {R : Reduction (O := O) (.input p U) (.input q V) M}
    {S : Reduction (O := O) (.input q V) (.input r W) L}
    (h : Correct draw R) (g : Correct draw S) : Correct draw (R.compose S) := by
  intro x w ok
  simp only [Reduction.compose,run_bind,run]
  exact g _ _ (h x w ok)

variable {F H E : Type} [Field F] {b n s t N : ℕ}

section SC
open Sumcheck
variable (src : Sumcheck.Source H W F b) (replies : E → Type)

theorem endpoints_of_holds (x : State H F b (n+1)) (w : W) (ok : holds src x w) :
    x.target = (1-x.y 0) * (actual src x w).eval 0 + x.y 0 * (actual src x w).eval 1 := by
  rw [ok.2,actual_eval,actual_eval,Sumcheck.split _ x.y]
  simp only [Tables.atPath, Path.apply, Binary.fold, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add]
  ring

theorem quadratic (g : F[X]) (deg : g.natDegree ≤ 2) :
    g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * X +
        Polynomial.C (g.coeff 2) * X^2 := by
  simpa [sum_range_succ] using g.as_sum_range_C_mul_X_pow' (n := 3) (by omega)

theorem recover (x : State H F b (n+1)) (w : W) (ok : holds src x w) :
    let g := actual src x w
    proposed x (g.coeff 1,g.coeff 2) = g := by
  have deg : (actual src x w).natDegree ≤ 2 := by
    rw [ok.1.1]
    exact (degrees src (x,0,0)).2
  have h := endpoints_of_holds src x w ok
  let g := actual src x w
  have e := quadratic g deg
  change x.target = (1-x.y 0) * g.eval 0 + x.y 0 * g.eval 1 at h
  rw [e] at h
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow] at h
  have c : x.target - x.y 0 * (g.coeff 1 + g.coeff 2) = g.coeff 0 := by linear_combination h
  change Polynomial.C (x.target - x.y 0 * (g.coeff 1 + g.coeff 2)) + _ + _ = g
  rw [c]
  exact e.symm

variable (o : ∀ q, Sumcheck.Answer (H := H) (F := F) (b := b) replies q)

theorem sc_round : Correct o (Sumcheck.round src replies n) := by
  intro x w ok
  let g := actual src x w
  let m := (g.coeff 1,g.coeff 2)
  let v := o (.step n (x,m))
  change holds src (Sumcheck.advance (x,m) v) w
  refine ⟨ok.1,?_⟩
  have eq : proposed x m = actual src x w := recover src x w ok
  simp only [Sumcheck.advance,eq,actual_eval]
  ring

theorem sc_rounds (k : ℕ) : Correct o (Sumcheck.rounds src replies k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact Correct.compose o (sc_round src replies o) ih

theorem sc_plain : Correct o (plain src replies) := by
  refine Correct.compose o ?_ (sc_rounds src replies o b)
  intro x w h
  change holds src (Sumcheck.start x.handle x.y x.target) w
  exact ⟨h.1,by simpa [Sumcheck.start,Tables.atPath,Path.apply] using h.2⟩
end SC

variable (P : Prefix F) (I : Instance H (N*128) (7+s) t) (fixed : H → Bits (N*128))
  (nodes : LaneSkip.Nodes F) (later : E → Type)
  (o : ∀ q, Answer (H := H) (N := N) (s := s) (t := t) nodes later q)

theorem packet_complete [CharP F 2] : Correct o (packet P I fixed nodes later) := by
  intro h w ok
  refine ⟨ok.1,fun i => ?_,fun i => ?_⟩
  · have gate (a b : Bool) : (bit a * bit b + bit (a && b) : F) = 0 := by
      cases a <;> cases b <;> simp [bit,CharTwo.add_self_eq_zero]
    simp only [packet,run,gates,lanes,Sumcheck.Tables.sum,← ok.2.1,gate,mul_zero,sum_const_zero]
  · simp [packet,run,copies,ok.2.2,bit]

theorem skip_complete : Correct o (skip I fixed nodes (reply H F N s t later)) := by
  intro x w ok
  let src := gates (F := F) I fixed
  let g := LaneSkip.actual nodes src x w
  let m := fun i => g.eval (nodes (.inr i))
  let z := (o (.prior (.skip (x,m)))).val
  have eq : g = LaneSkip.proposed nodes m := by
    have deg : g.natDegree ≤ 126 := by
      unfold g
      rw [ok.1.1]
      exact (LaneSkip.degrees nodes src (x,m)).2
    apply Lagrange.eq_interpolate_of_eval_eq _ nodes.injective.injOn
    · exact degree_le_natDegree.trans_lt (by simp; exact_mod_cast (show g.natDegree < 127 by omega))
    · rintro (i|i) _
      · exact (LaneSkip.actual_lane nodes src x w i).trans (ok.2.1 i)
      · rfl
  change Sumcheck.statement (source I fixed nodes) (advance nodes (x,m) z) w
  refine ⟨⟨ok.1.1,ok.1.2,?_⟩,?_⟩
  · simp [advance,copyValue,ok.2.2,LaneSkip.extend]
  · change (LaneSkip.proposed nodes m).eval z = _
    rw [← eq]
    exact LaneSkip.actual_eval nodes src x w z

theorem batch_complete [CharP F 2] : Correct o (batch I fixed nodes (reply H F N s t later)) := by
  intro x w h
  rw [Sumcheck.terminal] at h
  let v := values I nodes x w
  let m := (v.a default,v.b default)
  let r : Mix F := o (.prior (.mix x m))
  change linear I fixed (transpose I nodes x m r) w
  refine ⟨⟨h.1.1,h.1.2.1⟩,?_⟩
  have eq : x.target = x.scale * (v.a default * v.b default + v.c default) := h.2
  have copy : copyValue I nodes x.handle.1 x.handle.2 w = 0 := h.1.2.2
  refine (contraction I nodes x m r w).trans ?_
  change lhs I nodes x r w = rhs x m r
  simp only [lhs,rhs,m,copy,eq,show values I nodes x w = v from rfl]
  rw [mul_add x.scale,add_right_comm (x.scale * _),CharTwo.add_self_eq_zero]
  ring

section Switch
open Frobenius
variable [Fintype F] [CharP F 2] (B : Frobenius.Basis F)
  (keep : H → Bits (N*128) → Prop) (oracle : Oracle H F N O)

theorem switch_rounds (k : ℕ) : Correct draw (rounds B fixed keep oracle k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    refine Correct.compose draw ?_ ih
    intro x W ok
    let a := Request.mk k x (upper x W)
    change holds B fixed keep (Frobenius.advance x (upper x W) (oracle.draw a (draw (oracle.key a)))) W
    refine ⟨ok.1,?_⟩
    rw [step,CharTwo.add_self_eq_zero,mul_zero,add_zero,← Frobenius.split]
    exact ok.2

theorem switch_complete : Correct draw (Frobenius.protocol B fixed keep oracle) := by
  have enterOK : Correct (O := O) draw (enter B fixed keep) := by
    intro d w h
    change holds B fixed keep (Frobenius.start B d) (pack B w)
    refine ⟨⟨congrArg (pack B) h.1.1,by rw [unpack_pack]; exact h.1.2⟩,?_⟩
    rw [entry,h.2,CharTwo.add_self_eq_zero]
  intro d w h
  have ok := Correct.compose draw enterOK (switch_rounds draw fixed B keep oracle 7) d w h
  simp only [Frobenius.protocol,Reduction.repack,run_bind,run,Equiv.symm_apply_apply]
  exact ⟨ok.1,(finish _ _).mp ok.2⟩

theorem complete : Correct o (protocol P I fixed nodes later B) :=
  Correct.compose o
    (Correct.compose o
      (Correct.compose o (packet_complete P I fixed nodes later o) (skip_complete I fixed nodes later o))
      (Correct.compose o (sc_plain _ _ o) (batch_complete I fixed nodes later o)))
    (switch_complete o fixed B (publicHolds I) (BinaryR1CS.ToPacked.oracle nodes (extra F s t later)))

end Switch
end Ironwood.Inner
