import Rust.Subfield

/-! Terminal evaluations use a single final reduction. The terminal word
is reused for all positions, in the order returned by the sampler. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.domain
set_option maxHeartbeats 750000

theorem eval_weights (x : Slice F128) (coords : Slice U64) (w : alloc.vec.Vec U64)
    (weights : eq.monomial_weights_gf64 coords = ok w)
    (same : w.val.length = x.val.length) :
    Domain.evaluate x coords ⦃ z =>
      z = (List.zipWith (fun t a => embed t * a) w.val x.val).sum ⦄ := by
  simp only [Domain.evaluate,bind_ok,weights,twiddle_new,reducer_new]
  apply spec_bind (show F128.ZERO ⦃ z => z = 0 ⦄ from (spec_ok _).mpr rfl)
  rintro _ rfl
  apply spec_bind (mul_unred _ _)
  intro acc start
  rw [mul_zero] at start
  apply spec_bind (terminal_loop w x same acc start)
  intro result h
  exact reduce_gf64 h

theorem terminal_value (domain : Domain) (x : Slice F128) (i : Usize)
    (coords w : alloc.vec.Vec U64)
    (read : domain.coords i 0#usize domain.tw.len = ok coords)
    (weights : eq.monomial_weights_gf64 coords.deref = ok w)
    (same : w.val.length = x.val.length) :
    domain.terminal_value x i ⦃ z =>
      z = (List.zipWith (fun t a => embed t * a) w.val x.val).sum ⦄ := by
  rw [Domain.terminal_value,read,bind_ok]
  exact eval_weights x _ w weights same

theorem terminal_values (domain : Domain) (x : Slice F128) (positions : Slice Usize)
    (eval : Usize → F128)
    (point : ∀ i ∈ positions.val, domain.terminal_value x i ⦃ z => z = eval i ⦄) :
    domain.terminal_values x positions ⦃ ys => ys.val = positions.val.map eval ⦄ := by
  unfold Domain.terminal_values Domain.terminal_values_loop
  apply loop.spec_decr_nat (fun p => positions.val.length - p.2.val)
    (fun p => p.2.val ≤ positions.val.length ∧
      p.1.val = (positions.val.take p.2.val).map eval)
  · rintro ⟨ys,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [Domain.terminal_values_loop.body]
    split
    · rename_i lt
      have bound : i.val < positions.val.length := lt
      have room : ys.val.length < Usize.max := by
        rw [inv,List.length_map,List.length_take,min_eq_left le]
        exact bound.trans_le positions.property
      step as ⟨j,hj⟩
      apply spec_bind (point j (by rw [hj]; exact List.getElem_mem _))
      rintro _ rfl
      apply spec_bind (alloc.vec.Vec.push_spec ys _ room)
      intro after data
      step as ⟨k,inc⟩
      refine ⟨by omega,?_,by omega⟩
      rw [data,inv,inc,List.take_succ_eq_append_getElem bound,List.map_append,List.map_singleton,hj]
    · rename_i ge
      have eq : i.val = positions.val.length := le_antisymm le (le_of_not_gt ge)
      simpa [eq] using inv
  · simp [alloc.vec.Vec.with_capacity]

end Ironwood.Verifier.Rust.Native
