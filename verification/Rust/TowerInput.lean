import Rust.Transpose64

/-! Splitting the tower coordinates, and encoding the two factors and
their sum for the three products. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 750000
set_option maxRecDepth 4600

abbrev Input := Std.Array F128 128#usize

def Parts (a : Input) (p q : Coeff) : Prop :=
  ∀ i, i < 64 → lookup a.val i = p i ∧ lookup a.val (64+i) = q i

theorem blockAt {a : Input} {p : Coeff} (l r : Usize) (len : r.val = l.val+64)
    (fit : r.val ≤ 128) (data : ∀ i, i < 64 → lookup a.val (l.val+i) = p i) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice F128)) a ⟨l,r⟩
      ⦃ s => Reads s.val 64 p ⦄ := by
  step as ⟨s,hs,sz⟩
  simp only [hs,List.slice,Array.val_to_slice]
  refine ⟨by simp; omega,fun i hi => ?_⟩
  rw [List.getElem_take,List.getElem_drop]
  rw [← get, data _ (by simp at hi; omega)]

theorem first {a : Input} {p q : Coeff} (data : Parts a p q) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice F128)) a ⟨0#usize,64#usize⟩
      ⦃ s => Reads s.val 64 p ⦄ :=
  blockAt (a := a) (p := p) 0#usize 64#usize rfl (by decide)
    (fun i h => by simpa using (data i h).1)

theorem second {a : Input} {p q : Coeff} (data : Parts a p q) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice F128)) a ⟨64#usize,128#usize⟩
      ⦃ s => Reads s.val 64 q ⦄ :=
  blockAt (a := a) (p := q) 64#usize 128#usize rfl (by decide)
    (fun i h => (data i h).2)

theorem unpack {s : Slice F128} {p : Coeff} (data : Reads s.val 64 p) :
    core.array.TryFromSharedArraySlice.try_from 64#usize s
      ⦃ r => ∃ a, r = .Ok a ∧ Reads a.val 64 p ⦄ := by
  have h : s.len = 64#usize := by have := data.1; scalar_tac
  rw [core.array.TryFromSharedArraySlice.try_from,dite_eq_left h,spec_ok]
  exact ⟨_,rfl,by rw [Array.from_val]; exact data⟩

open encode_omega.closure.Insts in
theorem combineInputs {a b : Poly} {p q : Coeff} (x : Reads a.val 64 p) (y : Reads b.val 64 q) :
    core.array.from_fn 64#usize CoreOpsFunctionFnMutTupleUsizeF128 (a,b)
      ⦃ v => Reads v.val 64 (p+q) ⦄ := by
  apply spec_mono (core.array.from_fn.spec 64#usize CoreOpsFunctionFnMutTupleUsizeF128
    (a,b) (fun _ c => c = (a,b)) (fun i z => z = p i + q i) rfl ?_)
  · exact fun _ h => ⟨by simp,h⟩
  intro i c lt eq
  subst c
  change CoreOpsFunctionFnMutTupleUsizeF128.call_mut (a,b) i
    ⦃ r => r.1 = p i.val + q i.val ∧ r.2 = (a,b) ⦄
  simp only [CoreOpsFunctionFnMutTupleUsizeF128.call_mut]
  step as ⟨u,hu⟩
  step as ⟨v,hv⟩
  rw [xor_eq,bind_ok,spec_ok,hu,hv,x.2,y.2]
  exact ⟨rfl,rfl⟩

def Prepared (e : EncodedOmega) (p q : Coeff) : Prop :=
  Encodes e.e0 p ∧ Encodes e.e1 q ∧ Encodes e.e01 (p+q)

theorem prepare {a : Input} {p q : Coeff} (data : Parts a p q) (hp : Recurs p) (hq : Recurs q) :
    encode_omega a ⦃ e => Prepared e p q ⦄ := by
  unfold encode_omega
  apply spec_bind (first data)
  intro s hs
  apply spec_bind (unpack hs)
  rintro _ ⟨u,rfl,hu⟩
  simp only [core.result.Result.unwrap,bind_ok]
  apply spec_bind (encode hu hp)
  intro x hx
  apply spec_bind (second data)
  intro t ht
  apply spec_bind (unpack ht)
  rintro _ ⟨v,rfl,hv⟩
  simp only [bind_ok]
  apply spec_bind (encode hv hq)
  intro y hy
  apply spec_bind (combineInputs (a := x) (b := y) (p := lookup x.val) (q := lookup y.val)
    ⟨by simp,fun _ h => (get h).symm⟩ ⟨by simp,fun _ h => (get h).symm⟩)
  intro z hz
  exact (spec_ok _).mpr ⟨hx,hy,sum_encoded hx hy hz⟩

end Ironwood.Verifier.Rust.Native.Convolution
