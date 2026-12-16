import Rust.Verifier

/-! Specialize the trait defaults to one field and prove the round
filter, including the actual Rust closure and scalar extraction. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Driver
open Aeneas Aeneas.Std Result WP epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.Channel
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Verifier.Rust.FieldTrial
open Ironwood.Verifier.Rust.Positions (digest)
open Ironwood.Verifier.Rust.Framing (Stored compress)
open Ironwood.Security (Game Digest Key)
set_option maxRecDepth 5100
set_option maxHeartbeats 900000


variable {A : Type} (f : Channel.Table)

abbrev avoid := epoch_joinsplit.inner.replay.verify_rounds.closure.Insts.CoreOpsFunctionFnTupleF128Bool
  (methods f)

theorem avoid_eq (x y : F128) : (avoid f).call y x = ok (decide (x ≠ y)) := by
  change core.cmp.PartialEq.ne.trait_default F128.Insts.CoreCmpPartialEqF128 x y = _
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Native.compare_eq]

def first (xs : List F128) := xs.headD 0

theorem first_eq (p : Predicate A) (a : A) (allow : F128 → Bool)
    (filter_eq : ∀ x, p.call a x = ok (allow x)) (v : Output) (single : v.val.length = 1) :
    (firstOnly p).call a (alloc.vec.Vec.deref v) = ok (allow (first v.val)) := by
  change (do let x ← Slice.index_usize (alloc.vec.Vec.deref v) 0#usize
             p.call a x) = _
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp single
  simp [Slice.index_usize,first,h,alloc.vec.Vec.deref,filter_eq]

abbrev Then := Digest → F128 → Game Bool
def one (s : Stage) (one : s.count = 1) (allow : F128 → Bool) (next : Then) : Tagged.Next s :=
  fun d v =>
    let x := v ⟨0,by omega⟩
    if allow x then next d x else .done false

def Done (allow : F128 → Bool) (next : Then)
    (expected : Speculation.RawLog × Bool) (r : Status F128 × Live) :=
  match r.1 with
  | .Ok x => Valid f r.2 ∧ allow x ∧ play f (next (cv r.2) x) r.2 = expected
  | .Err _ => (r.2.history,false) = expected

theorem gate (s : Stage) (single : s.count = 1) (allow : F128 → Bool) (next : Then) :
    InnerDraw.checked s (allow ∘ first) (fun d xs => next d (first xs)) =
      one s single allow next := by
  funext d v
  have val : first (List.ofFn v) = v ⟨0,by omega⟩ := by
    rw [first,List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_ofFn,
      dite_eq_left (show 0 < s.count by omega)]
    rfl
  simp only [InnerDraw.checked,one,val,Function.comp_apply]

theorem popped (s : Stage) (single : s.count = 1) (allow : F128 → Bool) (next : Then)
    {e : Speculation.RawLog × Bool} {o : Status Output} {t : Live}
    (h : Arrived f s (allow ∘ first) (fun d xs => next d (first xs)) e (o,t)) :
    pop o t ⦃ r => Done f allow next e r ⦄ := by
  cases o with
  | Err err =>
    rw [error]
    exact (WP.spec_ok _).mpr h
  | Ok v =>
    obtain ⟨valid,len,pass,same⟩ := h
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp (len.trans single)
    rw [scalar hx]
    have eq : x = first v.val := by rw [hx]; rfl
    apply (WP.spec_ok _).mpr
    rw [eq]
    exact ⟨valid,pass,same⟩

theorem single (s : Stage) (small : s.count = 1) (accept : Accept A) (a : A)
    (allow : F128 → Bool) (next : Then)
    (filter_eq : ∀ v : Output, v.val.length = 1 →
      accept.call a (alloc.vec.Vec.deref v) = ok (allow (first v.val)))
    {t : Live} (valid : Valid f t) (xs : Slice F128)
    (room : (absorb f (empty (cv t)) (Entry.fields xs.val)).pending.length ≤ 56)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat) :
    let g := Tagged.game s (cv t) (Entry.fields xs.val) i (one s small allow next)
    Std.bind (observe f t xs) (fun u =>
      Std.bind (many f accept u n (InnerDraw.width s) InnerDraw.limit 1#usize a)
        (fun r => pop r.1 r.2)) ⦃ r => Done f allow next (play f g t) r ⦄ := by
  intro g
  have count : InnerDraw.fields s = 1#usize := UScalar.eq_of_val_eq ((InnerDraw.size s).trans small)
  have h := arrive f s accept a (allow ∘ first) (fun d xs => next d (first xs))
    (by rw [small]; exact filter_eq) valid xs room eq
  dsimp only at h
  rw [count,gate s small] at h
  rw [← Std.bind_assoc]
  apply WP.spec_bind h
  rintro ⟨o,y⟩ hp
  exact popped f s small allow next hp

theorem filtered (s : Stage) (small : s.count = 1) (p : Predicate A) (a : A)
    (allow : F128 → Bool) (next : Then) (filter_eq : ∀ x, p.call a x = ok (allow x))
    {t : Live} (valid : Valid f t) (xs : Slice F128)
    (room : (absorb f (empty (cv t)) (Entry.fields xs.val)).pending.length ≤ 56)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat) :
    let g := Tagged.game s (cv t) (Entry.fields xs.val) i (one s small allow next)
    Std.bind ((methods f).observe_slice t xs) (fun u =>
      (methods f).verify_and_sample_filtered p u n (InnerDraw.width s) a)
       ⦃ r => Done f allow next (play f g t) r ⦄ := by
  exact single f s small (firstOnly p) a allow next (first_eq p a allow filter_eq) valid xs room eq

theorem frobenius (j : ℕ) (next : Then) {t : Live} (valid : Valid f t) (x : F128)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat) :
    let g := Tagged.game (.frob j) (cv t) (Entry.fields [x]) i
      (fun d vs => next d (vs (0 : Fin 1)))
    Std.bind ((methods f).observe t x) (fun u =>
      (methods f).verify_and_sample u n 4#u32)
       ⦃ r => Done f (fun _ => true) next (play f g t) r ⦄ := by
  let xs : Slice F128 := .from [x] (by scalar_tac)
  have short : xs.val.length ≤ 3 := by simp [xs]
  have h := single f (.frob j) rfl allFields () (fun _ => true) next (by intros; rfl)
    valid xs (InnerDraw.room f (cv t) xs.val short) eq
  simp only [methods,unfiltered,core.slice.raw.from_ref,bind_ok]
  exact h


end Ironwood.Verifier.Rust.Driver
