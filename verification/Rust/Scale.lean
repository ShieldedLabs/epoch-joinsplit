import Rust.Evaluation

/-! The two products used when a deferred query is evaluated after
the remaining binary folds. A code query has factors (1, x), whereas
an equality probe has factors (1+p, p). -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Ironwood.Verifier.Arithmetic
set_option maxHeartbeats 900000

theorem mul_base (a : F128) (t : U64) :
    a.mul_gf64 t ⦃ out => out = a * embed t ⦄ := by
  simp only [F128.mul_gf64,reducer_new,twiddle_new,bind_ok]
  apply spec_bind (mul_unred t a)
  intro p hp
  rw [mul_comm]
  exact reduce_gf64 hp

theorem add_one (t : U64) : embed (1#u64 ^^^ t) = 1 + embed t := by
  rw [embed,word,UScalar.val_xor,eval_xor,show evalWord (1#u64).val = 1 by
    change evalWord 1 = 1; simp [evalWord],map_add,map_one]
  rfl

def codeScale (rs : List F128) (cs : List U64) :=
  (List.zipWith (fun r x => 1 + r * (1 + embed x)) rs cs).prod

theorem scale (rs : Slice F128) (cs : Slice U64) (same : rs.val.length = cs.val.length)
    (w : F128) :
    Domain.folded_value_loop rs cs w 0#usize ⦃ out =>
      out = w * codeScale rs.val cs.val ⦄ := by
  let factors := List.zipWith (fun r x => 1 + r * (1 + embed x)) rs.val cs.val
  have len : factors.length = rs.val.length := by simp [factors,same]
  unfold Domain.folded_value_loop
  apply loop.spec_decr_nat (fun q => rs.val.length - q.2.val)
    (fun q => q.2.val ≤ rs.val.length ∧ q.1 = w * (factors.take q.2.val).prod)
  · rintro ⟨z,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [Domain.folded_value_loop.body]
    split
    · have lt : i.val < rs.val.length := by scalar_tac
      step as ⟨r,hr⟩
      step as ⟨x,hx⟩
      simp only [lift,bind_ok]
      apply spec_bind (mul_base _ _)
      rintro _ rfl
      simp only [F128.ONE,xor_eq,mul_ok,bind_ok]
      step as ⟨k,inc⟩
      refine ⟨by omega,?_,by omega⟩
      rw [inc,List.take_succ_eq_append_getElem (by omega),List.prod_append,List.prod_singleton,
        ← mul_assoc,← inv,add_one]
      simp only [factors,List.getElem_zipWith,hr,hx]
    · have stop : i.val = factors.length := by scalar_tac
      apply (spec_ok _).mpr
      rw [inv,stop,List.take_length]
      rfl
  · simp

def probeScale (ps rs : List F128) :=
  (List.zipWith (fun p r => 1 + p + r) ps rs).prod

theorem equality (ps rs : Slice F128) (same : ps.val.length = rs.val.length) :
    eq.eq_eval ps rs ⦃ out => out = probeScale ps.val rs.val ⦄ := by
  let factors := List.zipWith (fun p r => 1 + p + r) ps.val rs.val
  have len : factors.length = ps.val.length := by simp [factors,same]
  unfold eq.eq_eval
  have size : ps.len = rs.len := UScalar.eq_of_val_eq same
  simp only [size,massert,ite_true,F128.ONE,bind_ok,eq.eq_eval_loop]
  apply loop.spec_decr_nat (fun q => ps.val.length - q.2.val)
    (fun q => q.2.val ≤ ps.val.length ∧ q.1 = (factors.take q.2.val).prod)
  · rintro ⟨z,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [eq.eq_eval_loop.body]
    split
    · have lt : i.val < ps.val.length := by scalar_tac
      step as ⟨p,hp⟩
      step as ⟨r,hr⟩
      simp only [eq.eq_bit,F128.ONE,xor_eq,mul_ok,bind_ok]
      step as ⟨k,inc⟩
      refine ⟨by omega,?_,by omega⟩
      rw [inc,List.take_succ_eq_append_getElem (by omega),List.prod_append,List.prod_singleton,← inv]
      simp only [factors,List.getElem_zipWith,hp,hr]
    · have stop : i.val = factors.length := by scalar_tac
      apply (spec_ok _).mpr
      rw [inv,stop,List.take_length]
      rfl
  · simp

end Ironwood.Verifier.Rust.Native
