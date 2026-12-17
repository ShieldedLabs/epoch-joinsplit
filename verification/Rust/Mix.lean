import Rust.FoldValue

/-! The deferred verifier updates the batch target immediately. It moves
the same evaluations into the probe list for later linear evaluation. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open DriftLab Binary
open Native (xor_eq mul_ok)
set_option maxHeartbeats 1000000

theorem mix {m n k : ℕ} (d : Deferred) (s : Binary.Sum F128 m n)
    (eqs : alloc.vec.Vec outer.probes.Evaluation) (weights : Slice F128)
    (a : Fin k → Evaluation F128 m n) (w : Fin k → F128)
    (target : d.target = s.target) (input : All eqs.slice a)
    (fields : weights.val = List.ofFn w) (fit : d.probes.val.length + k ≤ Usize.max) :
    d.mix eqs weights ⦃ y => y.target = (s.batch a w).target ∧ y.folds = d.folds ∧
      y.links = d.links ∧ y.probes.val = d.probes.val ++ eqs.val.zip weights.val ⦄ := by
  have len : eqs.val.length = k := input.1
  have width : weights.val.length = k := by rw [fields,List.length_ofFn]
  let terms := List.ofFn fun j => w j * (a j).value
  let pairs := eqs.val.zip weights.val
  have l : terms.length = k := List.length_ofFn
  have p : pairs.length = k := by simp [pairs,len,width]
  unfold Deferred.mix Deferred.mix_loop
  step
  apply loop.spec_decr_nat (fun q => k - q.2.2.val)
    (fun q => q.2.2.val ≤ k ∧ q.2.1.val.length = k ∧
      q.2.1.val.drop q.2.2.val = eqs.val.drop q.2.2.val ∧
      q.1.target = s.target + (terms.take q.2.2.val).sum ∧
      q.1.folds = d.folds ∧ q.1.links = d.links ∧
      q.1.probes.val = d.probes.val ++ pairs.take q.2.2.val)
  · rintro ⟨acc,rest,i⟩ ⟨le,size,tail,sum,folds,links,prev⟩
    dsimp only at *
    simp only [Deferred.mix_loop.body]
    split
    · have hi : i.val < k := by scalar_tac
      have room : acc.probes.val.length < Usize.max := by
        rw [prev,List.length_append,List.length_take,p,min_eq_left le]
        omega
      have get : rest.val[i.val]'(by omega) = eqs.val[i.val]'(by omega) := by
        have eq := congrArg List.head? tail
        simpa [List.head?_drop,List.getElem?_eq_getElem (by omega : i.val < rest.val.length),
          List.getElem?_eq_getElem (by omega : i.val < eqs.val.length)] using eq
      step as ⟨e,back,he,hback⟩
      step as ⟨u,hu⟩
      simp only [xor_eq,mul_ok,bind_ok]
      apply spec_bind (alloc.vec.Vec.push_spec acc.probes _ room)
      intro ys pushed
      step as ⟨next,inc⟩
      refine ⟨by omega,by simp [hback,size],?_,?_,folds,links,?_,by omega⟩
      · rw [hback,alloc.vec.Vec.set_val_eq,inc,List.drop_set_of_lt (by omega)]
        simpa only [List.drop_drop] using congrArg (List.drop 1) tail
      · obtain ⟨v,hv,_,val⟩ := input.2 ⟨i.val,hi⟩
        change eqs.val[i.val]? = some v at hv
        rw [List.getElem?_eq_getElem (by omega),← get,← he] at hv
        rw [sum,inc,List.take_succ_eq_append_getElem (by omega),List.sum_append,
          List.sum_singleton,← add_assoc,hu,Option.some.inj hv,val]
        simp only [terms,fields,List.getElem_ofFn]
      · rw [pushed,prev,inc,List.take_succ_eq_append_getElem (by omega),List.append_assoc,
          he,get,hu]
        simp only [pairs,List.getElem_zip]
    · have done : i.val = k := by scalar_tac
      apply (spec_ok _).mpr
      rw [done,List.take_of_length_le l.le] at sum
      rw [done,List.take_of_length_le p.le] at prev
      exact ⟨by simpa only [terms,List.sum_ofFn,Binary.Sum.batch] using sum,folds,links,prev⟩
  · simp [len,target]

end Ironwood.Verifier.Rust.Fold
