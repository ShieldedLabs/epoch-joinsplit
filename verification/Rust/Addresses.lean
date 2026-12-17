import Rust.PadEval

/-! Knowledge extraction only needs the actual addresses. It places
no injectivity requirement on them. Completeness and privacy use
additional properties of the placement. -/
noncomputable section
namespace Ironwood.Verifier.Rust.PadSum
open Aeneas Aeneas.Std epoch_joinsplit.composition.layout
open Ironwood.Boundary Simulator.Flow Ironwood.Composition
set_option maxHeartbeats 750000
set_option maxRecDepth 5100

def Fits (x : Usize) := x.val < 2^20

def slot (x : Usize) (h : Fits x) : Slot :=
  (Privacy.Mask.address 16 4).symm ⟨x.val,h⟩

theorem decode (x : Usize) (h : Fits x) : x.val = address (slot x h) := by
  rw [address,← Privacy.Mask.address_val,Prod.mk.eta,slot,Equiv.apply_symm_apply]

structure Bounds (l : CompositionLayout) : Prop where
  depth : l.log_block_size.val = 13
  a : Fits l.addr_pad_a
  b : Fits l.addr_pad_b
  helpers : ∀ x ∈ l.helpers.val, Fits x
  frob : ∀ x ∈ l.addr_pad_frob.val, Fits x
  skip : ∀ x ∈ l.addr_pad_skip.val, Fits x
  count : l.addr_pad_sumcheck.val.length = 21
  pairs : ∀ x ∈ l.addr_pad_sumcheck.val, Fits x.1 ∧ Fits x.2

private theorem convert {X Y Z : Type} {n : ℕ} {P : X → Prop} {xs : List X}
    (len : xs.length = n) (fit : ∀ x ∈ xs, P x)
    (read : X → Z) (write : Y → Z)
    (change : ∀ x, P x → ∃ y, read x = write y) :
    ∃ ys : Fin n → Y, xs.map read = (List.ofFn ys).map write := by
  have ok (i : Fin n) : ∃ y, read xs[i.val] = write y :=
    change _ (fit _ (List.getElem_mem (by omega)))
  choose ys hy using ok
  refine ⟨ys,?_⟩
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,List.getElem_ofFn]
  exact hy ⟨i,by simpa using hj⟩

theorem place {l : CompositionLayout} (b : Bounds l) (p : Fin N → Option Slot) :
    ∃ L, Placed l L ∧ L.privateAt = p := by
  have single (x : Usize) (h : Fits x) : ∃ y, x.val = address y :=
    ⟨slot x h,decode x h⟩
  obtain ⟨s,hs⟩ := convert (n := 63) (by simp) b.skip UScalar.val address single
  obtain ⟨f,hf⟩ := convert (n := 7) (by simp) b.frob UScalar.val address single
  obtain ⟨u,hu⟩ := convert (n := 3) (by simp) b.helpers UScalar.val address single
  obtain ⟨r,hr⟩ := convert b.count b.pairs (Prod.map UScalar.val UScalar.val)
    (Prod.map address address) (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact ⟨(slot x hx,slot y hy),Prod.ext (decode x hx) (decode y hy)⟩)
  let L : Layout := ⟨p,⟨s,Tagged.messages 21 r,slot _ b.a,slot _ b.b,Tagged.messages 7 f⟩,
    u 0,u 1,u 2⟩
  refine ⟨L,⟨b.depth,decode _ b.a,decode _ b.b,?_,?_,hs,?_⟩,rfl⟩
  · rw [hu,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    rfl
  · exact hf.trans (congrArg (List.map address) (Driver.flatten_messages 7 f).symm)
  · exact hr.trans (congrArg (List.map (Prod.map address address))
      (Driver.flatten_messages 21 r).symm)

end Ironwood.Verifier.Rust.PadSum
