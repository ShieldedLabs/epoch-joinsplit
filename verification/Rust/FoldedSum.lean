import Rust.FoldedValue
import Rust.Positions

/-! The retained positions select normalized additive basis factors
from the checked domain, in the same order as their sampled weights. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Ironwood.Verifier.Arithmetic Drift.Binary
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {n m k b : ℕ}

def atPosition (i : Fin (2^b)) (j : ℕ) : F128 :=
  algebraMap GF64 GF128 (Subspace.value j (evalWord i.val))

theorem folded_sum {d : Domain} (table : Table (n+m) b d)
    (small : b < 32) (fits : n+m ≤ b)
    (v : Slice F128) (a : Cube m F128)
    (data : v.val = List.ofFn (a ∘ (Drift.Coding.index m).symm))
    (folds : Slice F128) (r : Fin n → F128) (rs : folds.val = List.ofFn r)
    (ids : Slice Usize) (p : Fin k → Fin (2^b))
    (order : ids.val = List.ofFn fun j => Positions.index small (p j))
    (ws : Slice F128) (w : Fin k → F128) (draw : ws.val = List.ofFn w) :
    d.folded_sum v ids ws folds ⦃ z => z =
      ∑ i, w i * foldedValue (atPosition (p i)) r a ⦄ := by
  let terms := List.ofFn (fun i => w i * foldedValue (atPosition (p i)) r a)
  have len : terms.length = k := List.length_ofFn
  have size : ids.val.length = k := by rw [order,List.length_ofFn]
  have same : ws.val.length = k := by rw [draw,List.length_ofFn]
  simp only [Domain.folded_sum,F128.ZERO,bind_ok,Domain.folded_sum_loop]
  apply loop.spec_decr_nat (fun q => k - q.2.val)
    (fun q => q.2.val ≤ k ∧ q.1 = (terms.take q.2.val).sum)
  · rintro ⟨z,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [Domain.folded_sum_loop.body]
    split
    · have lt : i.val < k := by scalar_tac
      let j : Fin k := ⟨i.val,lt⟩
      step as ⟨pos,hp⟩
      step as ⟨y,hy⟩
      have index : pos.val = (p j).val := by
        simp only [hp,order,List.getElem_ofFn]
        rfl
      have coords := table.coordinates fits (by omega) pos (by rw [index]; exact (p j).isLt)
      rw [index] at coords
      apply spec_bind (folded coords table.depth v a data folds r rs y)
      rintro _ rfl
      rw [xor_eq,bind_ok]
      step as ⟨i',inc⟩
      refine ⟨by omega,?_,by omega⟩
      rw [inc,List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton,← inv]
      simp only [terms,List.getElem_ofFn,hy,draw,j]
      rfl
    · have stop : i.val = terms.length := by scalar_tac
      apply (spec_ok _).mpr
      rw [inv,stop,List.take_length,List.sum_ofFn]
  · simp

theorem link_value {code : outer.encoder.Encoder} (table : Table (n+m) b code.domain)
    (small : b < 32) (fits : n+m ≤ b)
    (v : Slice F128) (a : Cube m F128)
    (data : v.val = List.ofFn (a ∘ (Drift.Coding.index m).symm))
    (l : outer.claim.Link) (folds : Slice F128) (r : Fin n → F128)
    (depth : l.depth.val ≤ folds.val.length)
    (rs : folds.val.drop l.depth.val = List.ofFn r)
    (p : Fin k → Fin (2^b))
    (order : l.positions.val = List.ofFn fun j => Positions.index small (p j))
    (w : Fin k → F128) (bound : l.split.val ≤ l.weights.val.length)
    (draw : l.weights.val.drop l.split.val = List.ofFn w) :
    l.value code v folds ⦃ z => z = ∑ i, w i * foldedValue (atPosition (p i)) r a ⦄ := by
  unfold outer.claim.Link.value
  step as ⟨ws,hw,_⟩
  step as ⟨fs,hf,_⟩
  exact folded_sum table small fits v a data fs r (hf.trans rs) l.positions.deref p
    (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using order) ws w (hw.trans draw)

end Ironwood.Verifier.Rust.Native
