import Rust.PolyReduction

/-! A reduced product paired with any compatible sequence is the
double sum with the sequence evaluated at the sum of the indices. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600

def pairSum (a b w : Coeff) := ∑ i ∈ range 64, ∑ j ∈ range 64, a i * b j * w (i+j)

theorem raw (a b w : Coeff) : dot w (prodAt 64 a b) 127 = pairSum a b w := by
  simp only [dot,prodAt,pairSum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  simp [term,ite_mul,sum_ite_eq,show i+j < 127 by omega]

open poly64_mul.closure.Insts in
private theorem reduce {wide : Std.Array UnredAcc 128#usize} {v : Coeff}
    (data : Holds wide.val 128 v) :
    core.array.from_fn 128#usize CoreOpsFunctionFnMutTupleUsizeF128 wide
      ⦃ red => Reads red.val 128 v ⦄ := by
  apply spec_mono (core.array.from_fn.spec 128#usize CoreOpsFunctionFnMutTupleUsizeF128 wide
    (fun _ c => c = wide) (fun i z => z = v i) rfl ?_)
  · exact fun _ h => ⟨by simp,h⟩
  rintro i c lt rfl
  change CoreOpsFunctionFnMutTupleUsizeF128.call_mut c i ⦃ r => r.1 = v i.val ∧ r.2 = c ⦄
  unfold CoreOpsFunctionFnMutTupleUsizeF128.call_mut
  step as ⟨u,hu⟩
  rw [hu]
  apply spec_bind (finish (data.2 i.val _))
  rintro _ rfl
  exact (spec_ok _).mpr ⟨rfl,rfl⟩

theorem dot_reads {xs : List F128} {n : ℕ} {a : Coeff} (data : Reads xs n a)
    (w : Coeff) (m : ℕ) (lt : m ≤ n) : dot w (lookup xs) m = dot w a m := by
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [get (by rw [data.1]; omega),data.2]

open poly64_mul.closure_1.Insts in
private theorem take (s : Wide) :
    core.array.from_fn 64#usize CoreOpsFunctionFnMutTupleUsizeF128 s
      ⦃ red => Reads red.val 64 (lookup s.val) ⦄ := by
  apply spec_mono (core.array.from_fn.spec 64#usize CoreOpsFunctionFnMutTupleUsizeF128 s
    (fun _ c => c = s) (fun i z => z = lookup s.val i) rfl ?_)
  · exact fun _ h => ⟨by simp,h⟩
  rintro i c lt rfl
  change CoreOpsFunctionFnMutTupleUsizeF128.call_mut c i ⦃ r => r.1 = lookup c.val i.val ∧ r.2 = c ⦄
  unfold CoreOpsFunctionFnMutTupleUsizeF128.call_mut
  step as ⟨x,hx⟩
  rw [hx,get (by scalar_tac)]

theorem multiply {a b : Poly} {p q : Coeff} (x : Reads a.val 64 p) (y : Reads b.val 64 q)
    {w : Coeff} (ok : Recurs w) :
    poly64_mul a b ⦃ c => dot w (lookup c.val) 64 = pairSum p q w ⦄ := by
  unfold poly64_mul
  apply spec_bind empty
  intro u hu
  simp only [lift,bind_ok,Array.to_slice_mut]
  apply spec_bind (sixtyFour (a := p) (b := q)
    (by simpa only [Array.val_to_slice] using x)
    (by simpa only [Array.val_to_slice] using y)
    (by
      simp only [Array.val_to_slice,Array.repeat,Array.from_val]
      exact ⟨by simp,fun i _ => by rw [List.getElem_replicate]; exact hu⟩))
  intro s hs
  apply spec_bind (reduce (v := prodAt 64 p q) (by
    rw [Array.from_slice_val _ _ hs.1]; exact hs))
  intro red hred
  apply spec_bind (fold w ok red)
  intro t eq
  apply spec_mono (take t)
  intro c hc
  rw [dot_reads hc _ _ le_rfl,eq,dot_reads hred _ _ (by decide),raw]

end Ironwood.Verifier.Rust.Native.Convolution
