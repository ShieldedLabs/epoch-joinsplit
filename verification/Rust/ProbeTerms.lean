import Rust.Scale
import Rust.Equality
import Rust.Accumulator
import Rust.First

/-! Evaluate deferred probes directly on the terminal word. The prefix
of each point contracts with exactly the last remaining challenges. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Drift.Binary
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

abbrev ProbeTerm := outer.probes.Evaluation × F128

def probePoint (xs : List F128) (i : Fin 7) := xs[i.val]?.getD 0

def probeTerm (rs : List F128) (a : Cube 7 F128) (pair : ProbeTerm) :=
  let ps := pair.1.point.val
  let n := ps.length - 7
  pair.2 * probeScale (ps.take n) (rs.drop (rs.length - n)) *
    ∑ b, basis (probePoint (ps.drop n)) b * a b

def Fits (rs : List F128) (pair : ProbeTerm) :=
  7 ≤ pair.1.point.val.length ∧ pair.1.point.val.length ≤ rs.length + 7

private theorem point_table (ps : Slice F128) (len : ps.val.length = 7) :
    eq.eq_table_boolean ps ⦃ v => v.deref.val = List.ofFn (fun i =>
      basis (probePoint ps.val) ((Drift.Coding.index 7).symm i)) ⦄ := by
  let r (i : ℕ) := ps.val[i]?.getD 0
  apply spec_mono (Equality.table ps r (by omega) (fun i hi => by
    simp [r,List.getElem?_eq_getElem hi]))
  rintro v ⟨sz,vals⟩
  rw [len] at sz vals
  simp only [alloc.vec.Vec.deref,Slice.from_val]
  apply List.ext_getElem (by rw [sz,List.length_ofFn])
  intro i hi hj
  rw [vals i hi,List.getElem_ofFn]
  have ok := Equality.basis_eq r ((Drift.Coding.index 7).symm ⟨i,hi.trans_eq sz⟩)
  rw [Equiv.apply_symm_apply] at ok
  exact ok

theorem probes (d : Deferred) (h : Slice F128) (a : Cube 7 F128)
    (data : h.val = List.ofFn (a ∘ (Drift.Coding.index 7).symm))
    (fit : ∀ p ∈ d.probes.val, Fits d.folds.val p) :
    d.probes_value h ⦃ out => out = (d.probes.val.map (probeTerm d.folds.val a)).sum ⦄ := by
  let terms := d.probes.val.map (probeTerm d.folds.val a)
  have size : terms.length = d.probes.val.length := List.length_map _
  simp only [Deferred.probes_value,F128.ZERO,bind_ok,Deferred.probes_value_loop]
  apply loop.spec_decr_nat (fun q => d.probes.val.length - q.2.val)
    (fun q => q.2.val ≤ d.probes.val.length ∧ q.1 = (terms.take q.2.val).sum)
  · rintro ⟨y,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [Deferred.probes_value_loop.body]
    split
    · have lt : i.val < d.probes.val.length := by scalar_tac
      apply spec_bind (alloc.vec.Vec.index_usize_spec d.probes i lt)
      rintro ⟨e,w⟩ eq
      obtain ⟨lo,hi⟩ := fit (e,w) (by rw [eq]; exact List.getElem_mem lt)
      dsimp only at lo hi
      apply spec_bind (First.floor_log (v := outer.TERMINAL) (n := 7) (by unfold outer.TERMINAL; rfl))
      intro log seven
      step as ⟨n,sub⟩
      have dim : n.val = e.point.val.length - 7 := by rw [sub,seven]; rfl
      have orig : e.point.deref.val = e.point.val := by simp [alloc.vec.Vec.deref]
      apply spec_bind (core.slice.Slice.split_at.spec e.point.deref n
        (by rw [Slice.length,orig]; omega))
      rintro ⟨ps,tail⟩ ⟨left,right,front,suffix⟩
      change ps.val.length = n.val at left
      change tail.val.length = e.point.deref.val.length - n.val at right
      have width : tail.val.length = 7 := by rw [right,orig]; omega
      step as ⟨k,idx⟩
      step as ⟨rem,rest,_⟩
      apply spec_bind (equality ps rem (by rw [rest,List.length_drop]; scalar_tac))
      rintro _ rfl
      rw [mul_ok,bind_ok]
      apply spec_bind (point_table tail width)
      intro v table
      apply spec_bind (dot_sum (Drift.Coding.index 7).symm a (basis (probePoint tail.val)) h v.deref data table)
      rintro _ rfl
      rw [mul_ok,bind_ok,xor_eq,bind_ok]
      step as ⟨next,inc⟩
      refine ⟨by omega,?_,by omega⟩
      rw [inc,List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton,← inv]
      have atK : k.val = d.folds.val.length - n.val := by rw [idx,← left]; rfl
      simp only [terms,List.getElem_map,← eq,probeTerm,front,suffix,rest,atK,orig,dim]
    · have stop : i.val = terms.length := by scalar_tac
      apply (spec_ok _).mpr
      rw [inv,stop,List.take_length]
  · simp

end Ironwood.Verifier.Rust.Native
