import Rust.LowWeights
import Rust.Equality
import Review.Protocol.Basis

/-! Interpret the deferred basis correction at the actual terminal word.
The quotient selects the word coordinate, and the remainder selects its
equality weight in the suffix of the fold challenges. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.shear outer.claim
open Ironwood.Inner Ironwood.Outer.Shear Drift.Binary
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {s : Outer.Schedule} {n : ℕ}

def Tapped (code : outer.encoder.Encoder) (t : Taps s) :=
  ∃ taps, outer.shear.Encoder.schedule code = ok taps ∧ taps.count.val = s.queries ∧
    ∀ i : Usize, ∀ j : Fin s.queries, i.val = j.val →
      outer.shear.Taps.source taps i ⦃ x => x.val = (t.atQuery j).val ⦄

def pulledAt (n : ℕ) (rs : List F128) (a : Cube 7 F128) (i : ℕ) :=
  Equality.weight (lookup rs) n (i % 2^n) *
    lookup (List.ofFn (a ∘ (Drift.Coding.index 7).symm)) (i / 2^n)

def adjustment (n : ℕ) (t : Taps s) (z : F128) (rs : List F128) (a : Cube 7 F128)
    (low : ℕ → F128) :=
  ∑ i : Fin s.queries, z * low i.val * pulledAt n rs a (t.atQuery i).val

theorem corrected {code : outer.encoder.Encoder} {t : Taps s}
    (tapped : Tapped code t) (dim : s.shape.m = n+7)
    (v : Slice F128) (a : Cube 7 F128) (data : v.val = List.ofFn (a ∘ (Drift.Coding.index 7).symm))
    (rs : List F128) {eq : Equality.Buffer} (table : Equality.Holds eq (2^n) (Equality.weight (lookup rs) n))
    {low : Low} {f : ℕ → F128} (weights : LowAt low s.queries f) (cap : s.queries ≤ 64)
    (z y : F128) :
    (do let taps ← outer.shear.Encoder.schedule code
        Link.correct taps v z eq.deref low y) ⦃ out => out = y + adjustment n t z rs a f ⦄ := by
  obtain ⟨taps,make,count,source⟩ := tapped
  let terms := List.ofFn (fun i : Fin s.queries => z * f i.val * pulledAt n rs a (t.atQuery i).val)
  have len : terms.length = s.queries := List.length_ofFn
  have ev : eq.deref.val = eq.val := by simp [alloc.vec.Vec.deref]
  have es : eq.deref.val.length = 2^n := by rw [ev,table.1]
  have vs : v.val.length = 128 := by rw [data,List.length_ofFn]; rfl
  simp only [make,bind_ok,Link.correct,Link.correct_loop]
  apply loop.spec_decr_nat (fun p => s.queries - p.2.val)
    (fun p => p.2.val ≤ s.queries ∧ p.1 = y + (terms.take p.2.val).sum)
  · rintro ⟨u,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [Link.correct_loop.body]
    split
    · have lt : i.val < s.queries := by scalar_tac
      let j : Fin s.queries := ⟨i.val,lt⟩
      apply spec_bind (source i j rfl)
      intro src idx
      have bound : src.val < 2^n * 128 := by
        rw [idx,show 128 = 2^7 by decide,← pow_add,← dim]; exact (t.atQuery j).isLt
      have pos := Nat.two_pow_pos n
      have rem := Nat.mod_lt src.val pos
      have div : src.val / 2^n < 128 := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [mul_comm])
      step as ⟨w,hw⟩
      rw [mul_ok,bind_ok]
      step as ⟨r,hr⟩
      step as ⟨e,he⟩
      rw [mul_ok,bind_ok]
      step as ⟨d,hd⟩
      step as ⟨h,hh⟩
      rw [mul_ok,bind_ok,xor_eq,bind_ok]
      step as ⟨next,inc⟩
      refine ⟨by omega,?_,by omega⟩
      have hw' : w = f i.val := by
        rw [hw,← weights i.val lt,lookup,List.getElem?_eq_getElem (by scalar_tac),Option.getD_some]
      have he' : e = Equality.weight (lookup rs) n (src.val % 2^n) := by
        rw [he]
        simp only [ev,table.2,hr,Slice.len,table.1]
        rfl
      have hh' : h = lookup (List.ofFn (a ∘ (Drift.Coding.index 7).symm)) (src.val / 2^n) := by
        rw [hh,← data,lookup,List.getElem?_eq_getElem (by omega),Option.getD_some]
        simp [hd,Slice.len,es]
      rw [inc,List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton,
        inv,hw',he',hh',idx,add_assoc,mul_assoc (z * f i.val)]
      simp only [terms,List.getElem_ofFn,pulledAt,j]
    · have stop : i.val = terms.length := by scalar_tac
      apply (spec_ok _).mpr
      rw [inv,stop,List.take_length,List.sum_ofFn]; rfl
  · simp

end Ironwood.Verifier.Rust.Native
