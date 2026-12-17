import Rust.Precomp

/-! Arithmetic on augmented equations. A skipped prefix of a pivot
is already zero, so the Rust suffix updates are full field operations. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Gauss
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.terminal
open Native (Multiplier)
set_option maxHeartbeats 880000

abbrev Line := alloc.vec.Vec F128
abbrev Matrix := Slice Line

variable {n : ℕ} {v : Line} {a b : Fin n → F128}

private def written (a b : Fin n → F128) (k : ℕ) :=
  List.ofFn fun i => if i.val < k then b i else a i

private theorem beginAt {k : ℕ} (eq : ∀ i : Fin n, i.val < k → a i = b i) :
    List.ofFn a = written a b k := by
  unfold written
  congr 1
  funext i
  split
  · exact eq i (by assumption)
  · rfl

private theorem done : written a b n = List.ofFn b := by simp [written]

private theorem write (i : Fin n) :
    (written a b i.val).set i.val (b i) = written a b (i.val+1) := by
  apply List.ext_getElem (by simp [written])
  intro j h h'
  by_cases hit : i.val = j
  · subst j
    rw [List.getElem_set_self]
    simp [written]
  · rw [List.getElem_set_ne hit]
    simp only [written,List.getElem_ofFn,show j < i.val+1 ↔ j < i.val by omega]

theorem normalize (data : v.val = List.ofFn a) (j : Usize) (lt : j.val < n)
    (zero : ∀ i : Fin n, i.val < j.val → a i = 0)
    {r : F128} {p : PrecompR} (mul : Multiplier r p) :
    eliminate_loop0 v p j ⦃ w => w.val = List.ofFn (fun i => r * a i) ⦄ := by
  let b := fun i => r * a i
  unfold eliminate_loop0
  apply loop.spec_decr_nat (fun q => n - q.2.val)
    (fun q => q.2.val ≤ n ∧ q.1.val = written a b q.2.val)
  · rintro ⟨line,k⟩ ⟨le,inv⟩
    dsimp only at le inv
    have len : line.val.length = n := by rw [inv,written,List.length_ofFn]
    simp only [eliminate_loop0.body]
    split
    · have hi : k.val < n := by scalar_tac
      let i : Fin n := ⟨k.val,hi⟩
      step as ⟨x,hx⟩
      apply spec_bind (mul x)
      rintro _ rfl
      step as ⟨_,back,_,hback⟩
      step as ⟨next,inc⟩
      have get : x = a i := by simp [hx,inv,written,i]
      refine ⟨by omega,?_,by omega⟩
      rw [inc,hback,alloc.vec.Vec.set_val_eq,inv,get]
      exact write i
    · have endAt : k.val = n := by scalar_tac
      exact (spec_ok _).mpr (inv.trans (endAt.symm ▸ done))
  · refine ⟨lt.le,data.trans (beginAt fun i h => ?_)⟩
    simp [b,zero i h]

theorem cancel (data : v.val = List.ofFn a) {pivot : Line} (base : pivot.val = List.ofFn b)
    (j : Usize) (lt : j.val < n) (zero : ∀ i : Fin n, i.val < j.val → b i = 0)
    {r : F128} {p : PrecompR} (mul : Multiplier r p) :
    eliminate_loop1_loop0 pivot v p j ⦃ w =>
      w.val = List.ofFn (fun i => a i + r * b i) ⦄ := by
  have size : pivot.val.length = n := by rw [base,List.length_ofFn]
  let c := fun i => a i + r * b i
  unfold eliminate_loop1_loop0
  apply loop.spec_decr_nat (fun q => n - q.2.val)
    (fun q => q.2.val ≤ n ∧ q.1.val = written a c q.2.val)
  · rintro ⟨line,k⟩ ⟨le,inv⟩
    dsimp only at le inv
    have len : line.val.length = n := by rw [inv,written,List.length_ofFn]
    simp only [eliminate_loop1_loop0.body]
    split
    · have hi : k.val < n := by scalar_tac
      let i : Fin n := ⟨k.val,hi⟩
      step as ⟨x,hx⟩
      step as ⟨y,hy⟩
      apply spec_bind (mul y)
      rintro _ rfl
      rw [Native.xor_eq,bind_ok]
      step as ⟨_,back,_,hback⟩
      step as ⟨next,inc⟩
      have get : x = a i := by simp [hx,inv,written,i]
      have value : y = b i := by simp [hy,base,i]
      refine ⟨by omega,?_,by omega⟩
      rw [inc,hback,alloc.vec.Vec.set_val_eq,inv,get,value]
      exact write i
    · have endAt : k.val = n := by scalar_tac
      exact (spec_ok _).mpr (inv.trans (endAt.symm ▸ done))
  · refine ⟨lt.le,data.trans (beginAt fun i h => ?_)⟩
    simp [c,zero i h]

end Ironwood.Verifier.Rust.Gauss
