import Rust.Masks
import Rust.Accumulator
import Boundary.Compression.BridgeProgram

/-! The marked-address iterator and NEON accumulator implement the
inner product with the scattered public weights. -/
noncomputable section
namespace Ironwood.Verifier.Rust.MaskRuns
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.outer.layout epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Privacy.Mask Ironwood.Boundary.Simulator.Flow
open Ironwood.Commitment.Address
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def terms (w : Fin 2696 → GF128) (v : ℕ → GF128) :=
  List.ofFn fun j => w j * v (Weights.order j).val.val

variable {T : Type} (fn : core.ops.function.Fn T Usize F128) (env : T)
    (v : ℕ → GF128) (w : Fin 2696 → GF128)
    (call : ∀ a : Usize, a.val < 2^20 → fn.call env a ⦃ y => y = v a.val ⦄)

attribute [local irreducible] addresses terms

open core.iter.adapters.enumerate in
private theorem numbered {it} {i : Usize} (walk : walks it (addresses.drop i.val)) :
    IteratorEnumerate.next Marked.Insts.CoreIterTraitsIteratorIteratorUsize ⟨it,i⟩
      ⦃ r => match r.1 with
        | none => 2696 ≤ i.val
        | some (j,a) => j = i ∧ ∃ lt : i.val < 2696,
          a.val = (Weights.order ⟨i.val,lt⟩).val.val ∧ r.2.count.val = i.val+1 ∧
          walks r.2.iter (addresses.drop (i.val+1)) ⦄ := by
  have len : addresses.length = 2696 := by rw [addresses,List.length_ofFn]
  unfold IteratorEnumerate.next
  apply spec_bind (advance walk)
  rintro ⟨_|a,t⟩ post
  · change addresses.drop i.val = [] at post
    apply (spec_ok _).mpr
    exact len.ge.trans (List.drop_eq_nil_iff.mp post)
  · obtain ⟨xs,eq,tail⟩ := post
    change addresses.drop i.val = a.val :: xs at eq
    have lt : i.val < addresses.length := by
      have := congrArg List.length eq
      rw [List.length_drop,List.length_cons] at this
      omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at eq
    have pos := eq.1
    simp only [addresses,List.getElem_ofFn] at pos
    step as ⟨j,hj⟩
    exact ⟨by omega,pos.symm,hj,eq.2.symm ▸ tail⟩

include call in
private theorem loop_eq {it} (h : walks it addresses) {s : Slice F128}
    (weights : s.val = List.ofFn w) {acc} (zero : Native.Represents acc 0) :
    Marked.dot_loop fn ⟨it,0#usize⟩ s env acc
      ⦃ out => Native.Represents out (terms w v).sum ⦄ := by
  have size : s.val.length = 2696 := by rw [weights,List.length_ofFn]
  have width : (terms w v).length = 2696 := by rw [terms,List.length_ofFn]
  unfold Marked.dot_loop
  apply loop.spec_decr_nat (fun p => 2696 - p.1.count.val)
    (fun p => walks p.1.iter (addresses.drop p.1.count.val) ∧
      Native.Represents p.2 ((terms w v).take p.1.count.val).sum)
  · rintro ⟨⟨iter,i⟩,sum⟩ ⟨walk,inv⟩
    dsimp only at walk inv
    unfold Marked.dot_loop.body
    apply spec_bind (numbered walk)
    rintro ⟨_|⟨j,a⟩,t⟩ post
    · change 2696 ≤ i.val at post
      rw [List.take_of_length_le (show (terms w v).length ≤ i.val by omega)] at inv
      exact (spec_ok _).mpr inv
    · obtain ⟨rfl,lt,pos,hj,tail⟩ := post
      have bound : a.val < 2^20 := by rw [pos]; exact Fin.isLt _
      step as ⟨x,hx⟩
      apply spec_bind (call a bound)
      rintro _ rfl
      apply spec_bind (Native.mac inv x (v a.val))
      intro z hz
      apply (spec_ok _).mpr
      dsimp only
      rw [hj]
      refine ⟨tail,?_,by omega⟩
      rw [List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton]
      simp only [terms,List.getElem_ofFn]
      simp only [hx,weights,List.getElem_ofFn,pos,terms] at hz
      exact hz
  · refine ⟨h,?_⟩
    simpa using zero

theorem scattered : (terms w v).sum =
    Outer.Equation.dot (Weights.place w) (fun i j => v (flat i j)) := by
  let p (x : DriftLab.Binary.Bits 4 × DriftLab.Binary.Bits 16) := marked 13 (flat x.1 x.2)
  let f (x : DriftLab.Binary.Bits 4 × DriftLab.Binary.Bits 16) :=
    Weights.place w x.1 x.2 * v (flat x.1 x.2)
  have base : Outer.Equation.dot (Weights.place w) (fun i j => v (flat i j)) = ∑ x, f x := by
    rw [Fintype.sum_prod_type]; rfl
  rw [base,← Fintype.sum_subtype_add_sum_subtype p f]
  have zero : ∑ x : {x // ¬p x}, f x.val = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have no := x.property
    unfold p at no
    simp [f,Weights.place,no]
  rw [zero,add_zero,terms,List.sum_ofFn,← Weights.slot.symm.sum_comp (fun i => f i.val)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let x := Weights.slot.symm i
  have ix : flat x.val.1 x.val.2 = (Weights.order i).val.val := by
    have same : Weights.linear x = Weights.order i :=
      Weights.order.symm.injective ((Weights.slot.apply_symm_apply i).trans
        (Weights.order.symm_apply_apply i).symm)
    rw [← same]
    exact (address_val x.val.1 x.val.2).symm
  change _ = Weights.place w x.val.1 x.val.2 * v (flat x.val.1 x.val.2)
  rw [ix]
  have h : marked 13 (flat x.val.1 x.val.2) := x.property
  simp only [Weights.place_eq,scatter,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h]
  exact congrArg (fun k => w k * v (Weights.order i).val.val)
    (Weights.slot.apply_symm_apply i).symm

include call in
theorem evaluate {m : MaskWeights} (p : Prepared m.schedule)
    (weights : m.weights.val = List.ofFn w) :
    MaskWeights.evaluate fn m env ⦃ y =>
      y = Outer.Equation.dot (Weights.place w) (fun i j => v (flat i j)) ⦄ := by
  have data : m.weights.deref.val = List.ofFn w := by simpa only [alloc.vec.Vec.deref,Slice.from_val] using weights
  unfold MaskWeights.evaluate
  apply spec_bind p.iterator
  intro it h
  unfold Marked.dot
  apply spec_bind Native.empty
  intro acc zero
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  apply spec_bind (loop_eq fn env v w call h data zero)
  intro z sum
  rw [scattered] at sum
  exact Native.finish sum

end Ironwood.Verifier.Rust.MaskRuns
