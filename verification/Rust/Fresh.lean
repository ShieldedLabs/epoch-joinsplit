import Rust.FoldValue

/-! Fresh probes consume adjacent endpoint pairs. A point buffer is
moved into its evaluation exactly when the matching pair is used. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128
open DriftLab Binary
open Native (xor_eq mul_ok)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {m n k : ℕ}

def pairs (a : Fin k → F128 × F128) :=
  (List.ofFn a).flatMap fun p => [p.1,p.2]

theorem pair_at (a : Fin k → F128 × F128) (i : Fin k) :
    (pairs a)[2*i.val]? = some (a i).1 ∧
    (pairs a)[2*i.val+1]? = some (a i).2 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [pairs,List.ofFn_succ,List.flatMap_cons]
    cases i using Fin.cases with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      rw [Fin.val_succ,Nat.mul_succ,show 2*i.val+2+1 = 2*i.val+1+2 by omega]
      exact ih (Fin.tail a) i

theorem fresh (points : alloc.vec.Vec (alloc.vec.Vec F128)) (answers : Slice F128)
    (r : F128) (p : Fin k → Point F128 m n) (a : Fin k → F128 × F128)
    (coords : points.val.map alloc.vec.Vec.val = List.ofFn (fun i => Wire.coordinates (p i)))
    (fields : answers.val = pairs a) :
    outer.probes.fresh points answers r ⦃ out =>
      All out.slice (fun i => ⟨p i,(1-r)*(a i).1+r*(a i).2⟩) ⦄ := by
  have length : points.val.length = k := by
    simpa only [List.length_map,List.length_ofFn] using congrArg List.length coords
  have width : answers.val.length = 2*k := by
    rw [fields,pairs,List.length_flatMap]
    simp [Function.comp_def,Nat.mul_comm]
  have fit := answers.property
  rw [width] at fit
  unfold outer.probes.fresh outer.probes.fresh_loop
  step
  step
  let expect (i : Fin k) : Evaluation F128 m n := ⟨p i,(1-r)*(a i).1+r*(a i).2⟩
  apply loop.spec_decr_nat (fun q => k - q.2.2.val)
    (fun q => q.2.2.val ≤ k ∧ q.1.val.length = k ∧
      q.1.val.drop q.2.2.val = points.val.drop q.2.2.val ∧
      q.2.1.val.length = q.2.2.val ∧
      ∀ j : Fin k, j.val < q.2.2.val → ∃ e, q.2.1.val[j.val]? = some e ∧ Packed e (expect j))
  · rintro ⟨rest,out,i⟩ ⟨le,size,tail,len,prev⟩
    dsimp only at *
    simp only [outer.probes.fresh_loop.body]
    split
    · have hi : i.val < k := by scalar_tac
      let j : Fin k := ⟨i.val,hi⟩
      have get : rest.val[i.val]'(by omega) = points.val[i.val]'(by omega) := by
        have eq := congrArg List.head? tail
        simpa [List.head?_drop,List.getElem?_eq_getElem (by omega : i.val < rest.val.length),
          List.getElem?_eq_getElem (by omega : i.val < points.val.length)] using eq
      step as ⟨lo,low⟩
      step as ⟨u,hu⟩
      step as ⟨hi',high⟩
      step as ⟨v,hv⟩
      step as ⟨buf,back,hbuf,hback⟩
      simp only [xor_eq,mul_ok,bind_ok]
      step as ⟨out',hout⟩
      step as ⟨next,hn⟩
      refine ⟨by omega,by simp [hback,size],?_,by simp [hout,len,hn],?_,by omega⟩
      · rw [hback,alloc.vec.Vec.set_val_eq,hn,List.drop_set_of_lt (by omega)]
        simpa only [List.drop_drop] using congrArg (List.drop 1) tail
      intro l lt
      rw [hout]
      by_cases eq : l = j
      · subst l
        have first : u = (a j).1 := by
          have h := (pair_at a j).1
          rw [← fields,← low,List.getElem?_eq_getElem (by omega),← hu] at h
          exact Option.some.inj h
        have second : v = (a j).2 := by
          have h := (pair_at a j).2
          rw [← fields,← low,← high,List.getElem?_eq_getElem (by omega),← hv] at h
          exact Option.some.inj h
        rw [List.getElem?_append_right (by change out.val.length ≤ i.val; omega),
          show j.val - out.val.length = 0 by change i.val - _ = _; omega]
        refine ⟨_,rfl,?_,?_⟩
        · have h := congrArg (fun xs => xs[i.val]?) coords
          simp only [List.getElem?_map,List.getElem?_eq_getElem (by omega : i.val < points.val.length),
            List.getElem?_ofFn,dite_eq_left hi,Option.map_some] at h
          rw [hbuf,get]
          exact Option.some.inj h
        · simp only [first,second,expect,Outer.Wire.fresh]
      · have ne : l.val ≠ i.val := fun h => eq (Fin.ext h)
        rw [List.getElem?_append_left (by omega)]
        exact prev l (by omega)
    · have done : i.val = k := by scalar_tac
      apply (spec_ok _).mpr
      exact ⟨len.trans done,fun j => prev j (done.symm ▸ j.isLt)⟩
  · simp [alloc.vec.Vec.with_capacity,length]

end Ironwood.Verifier.Rust.Fold
