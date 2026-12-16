module
public import Rust.Simd
public import Ironwood.Verifier.Leaf

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.outer.leaf epoch_joinsplit.field.gf128
open Ironwood.Verifier.Leaf
open scoped Classical
set_option maxHeartbeats 1000000

private abbrev Buffer := Aeneas.Std.Array F128 32#usize

/-- At iteration i the first i destinations have been computed, while
the unread input starts at 2*i. The intervening cells are dead. -/
private def PairInv (xs : List F128) (r : F128) (v : Buffer) (i : Nat) :=
  i ≤ xs.length / 2 ∧ (∀ j, j < i → v.val[j]? = (pairs xs r)[j]?) ∧
  ∀ k, 2*i ≤ k → k < xs.length → v.val[k]? = xs[k]?

private theorem half (xs : List F128) (r : F128) (v : Buffer) (len : Usize)
    (fits : xs.length ≤ 32) (size : len.val = xs.length / 2)
    (start : v.val.take xs.length = xs) :
    fold_leaf_loop0_loop0 v len r 0#usize ⦃ w => w.val.take len.val = pairs xs r ⦄ := by
  unfold fold_leaf_loop0_loop0
  apply loop.spec_decr_nat (fun p => len.val - p.2.val) (fun p => PairInv xs r p.1 p.2.val)
  · rintro ⟨buf,i⟩ ⟨hi,done,live⟩
    dsimp only at hi done live
    simp only [fold_leaf_loop0_loop0.body]
    split
    · rename_i lt
      simp only [Native.xor_eq]
      step*
      have ilt : i.val < len.val := lt
      have av : a = xs[i1.val]'(by omega) := by
        have h := live i1.val (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega)] at h
        exact a_post.trans (Option.some.inj h)
      have fv : f = xs[i2.val]'(by omega) := by
        have h := live i2.val (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega)] at h
        exact f_post.trans (Option.some.inj h)
      refine ⟨⟨by omega,?_,?_⟩,by omega⟩
      · intro j hj
        rw [a1_post, Std.Array.set_val_eq]
        by_cases eq : j = i.val
        · subst j
          rw [List.getElem?_set_self (by simp; omega),
            List.getElem?_eq_getElem (by rw [length_pairs]; omega), get_pairs _ _ _ _ (by omega)]
          simp only [f2_post,av,fv,i2_post,i1_post]
        · rw [List.getElem?_set_ne (by omega)]
          exact done j (by omega)
      · intro k hk h
        rw [a1_post, Std.Array.set_val_eq, List.getElem?_set_ne (by omega)]
        exact live k (by omega) h
    · simp only [spec_ok]
      rename_i ge
      have eq : i.val = len.val := Nat.le_antisymm (by omega) (le_of_not_gt ge)
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_take]
      split
      · exact done k (by omega)
      · rw [List.getElem?_eq_none (by rw [length_pairs]; omega)]
  · refine ⟨Nat.zero_le _,fun j h => by simp at h,?_⟩
    intro k _ hk
    simpa [List.getElem?_take,hk] using congrArg (fun l => l[k]?) start

private theorem rounds (rs : Slice F128) (v : Buffer) (len : Usize) (fits : len.val ≤ 32) :
    fold_leaf_loop0 rs v len 0#usize ⦃ out =>
      ∃ n, out.val.take n = rs.val.foldl pairs (v.val.take len.val) ⦄ := by
  unfold fold_leaf_loop0
  apply loop.spec_decr_nat (fun p => rs.val.length - p.2.2.val)
    (fun p => p.2.1.val ≤ 32 ∧
      (rs.val.drop p.2.2.val).foldl pairs (p.1.val.take p.2.1.val) =
        rs.val.foldl pairs (v.val.take len.val))
  · rintro ⟨buf,n,i⟩ ⟨bound,inv⟩
    dsimp only at bound inv
    simp only [fold_leaf_loop0.body]
    split
    · rename_i lt
      have h : i.val < rs.val.length := lt
      step
      step
      have size : (buf.val.take n.val).length = n.val := by simp [min_eq_left bound]
      step with half (buf.val.take n.val) r buf len1 (by omega)
        (by rw [size,len1_post]) (by rw [size])
      step*
      rw [List.drop_eq_getElem_cons h,List.foldl_cons] at inv
      exact ⟨by omega,by rw [values1_post,round1_post,r_post]; exact inv,by omega⟩
    · rename_i ge
      have h : rs.val.length ≤ i.val := le_of_not_gt ge
      simp only [spec_ok]
      exact ⟨n.val, by simpa [List.drop_eq_nil_of_le h] using inv⟩
  · exact ⟨fits,by simp⟩

theorem inverse (rs : Slice F128) :
    inverse_first_weight rs ⦃ out => out = if weight rs.val = 0 then none
      else some (weight rs.val)⁻¹ ⦄ := by
  have calcWeight : inverse_first_weight_loop 1 rs 1 0#usize ⦃ w => w = weight rs.val ⦄ := by
    unfold inverse_first_weight_loop
    apply loop.spec_decr_nat (fun p => rs.val.length - p.2.val)
      (fun p => (rs.val.drop p.2.val).foldl (fun x y => x * (1+y)) p.1 = weight rs.val)
    · rintro ⟨w,i⟩ inv
      dsimp only at inv
      simp only [inverse_first_weight_loop.body,Native.xor_eq]
      split
      · rename_i lt
        have h : i.val < rs.val.length := lt
        step*
        rw [List.drop_eq_getElem_cons h,List.foldl_cons] at inv
        exact ⟨by rw [i2_post,weight2_post,f_post]; exact inv,by omega⟩
      · rename_i ge
        have h : rs.val.length ≤ i.val := le_of_not_gt ge
        simpa [List.drop_eq_nil_of_le h] using inv
    · simp [weight]
  simp only [inverse_first_weight,F128.ONE]
  step with calcWeight
  step with Native.inv_eq
  simp_all

private theorem final_size (rs xs : List F128) (shape : xs.length = 2^rs.length) :
    (rs.foldl pairs xs).length = 1 := by
  induction rs generalizing xs with
  | nil => simpa using shape
  | cons r rs ih =>
    apply ih
    simp [shape,pow_succ]

theorem fold (rs xs : Slice F128) (size : xs.val.length ≤ 32)
    (shape : xs.val.length = 2^rs.val.length) :
    fold_leaf rs xs ⦃ y => y = projectList rs.val xs.val ⦄ := by
  simp only [fold_leaf,F128.ZERO]
  step*
  step with rounds rs (index_mut_back s1) xs.len size
  step*
  have copied : (index_mut_back s1).val.take xs.len.val = xs.val := by
    rw [s_post2,s1_post]
    simp [List.setSlice!,min_eq_left size,Slice.len]
  rw [copied] at values2_post
  have len := congrArg List.length values2_post
  rw [List.length_take,Std.Array.property,final_size _ _ shape] at len
  have hn : n = 1 := by simp at len; omega
  rw [projectList,← values2_post,hn,y_post]
  simp [List.head?_eq_getElem?]

theorem reconstruct_leaf_eq (rs sent dst : Slice F128) (inv y : F128)
    (size : dst.val.length = sent.val.length + 1) (fits : dst.val.length ≤ 32)
    (shape : dst.val.length = 2^rs.val.length) :
    reconstruct_leaf rs inv y sent dst ⦃ out => out.val = reconstruct rs.val inv y sent.val ⦄ := by
  simp only [reconstruct_leaf,F128.ZERO,Native.xor_eq]
  step
  step
  have h : s.length = sent.length := by
    rw [s_post1,f_post]
    simp [Slice.length,size]
  step
  have copied : (index_mut_back s1).val = 0 :: sent.val := by
    rw [s_post2,s1_post,f_post,Slice.set_val_eq]
    simp [List.setSlice!,size]
    cases e : dst.val with
    | nil => simp [e] at size
    | cons => rfl
  step with fold rs (index_mut_back s1) (by rw [copied,List.length_cons,← size]; exact fits)
    (by rw [copied,List.length_cons,← size]; exact shape)
  step*
  rw [out_post, Slice.set_val_eq, f3_post, f1_post, copied]; rfl

/-- Compose the two extracted functions in the order used by Entry::open.
The caller reuses the inverse across all queries for one path. -/
def run (rs sent dst : Slice F128) (y : F128) : Result (Option (List F128)) := do
  let w ← inverse_first_weight rs
  match w with
  | none => ok none
  | some w =>
    let out ← reconstruct_leaf rs w y sent dst
    ok (some out.val)

theorem refines (rs sent dst : Slice F128) (y : F128)
    (size : dst.val.length = sent.val.length + 1) (fits : dst.val.length ≤ 32)
    (shape : dst.val.length = 2^rs.val.length) :
    run rs sent dst y ⦃ out => out = Leaf.check rs.val y sent.val ⦄ := by
  unfold run
  apply spec_bind (inverse rs)
  intro inv e
  subst inv
  unfold Leaf.check
  by_cases z : weight rs.val = 0
  · simp [z]
  · rw [ite_eq_right z]
    apply spec_bind (reconstruct_leaf_eq rs sent dst _ _ size fits shape)
    intro out h
    simp [h,z,← size,← shape,not_lt.mpr fits]

open DriftLab.Binary Ironwood.Commitment.Projection

/-- The successful output is exactly the tuple hashed by Opening.check.
All scratch contents are arbitrary. A zero leading weight returns None. -/
theorem restore_eq {b : ℕ} (p : Path F128 b 0) (rs sent dst : Slice F128) (y : F128)
    (coins : rs.val = draws p) (size : sent.val.length + 1 = 2^b)
    (space : dst.val.length = 2^b) (fits : 2^b ≤ 32) :
    run rs sent dst y ⦃ out => out = if coefficient p = 0 then none else
      some (lanes (restore p y (decode b sent.val))) ⦄ := by
  have shape : dst.val.length = 2^rs.val.length := by
    rw [coins,show (draws p).length = b by simpa using length_draws p,space]
  apply spec_mono (refines rs sent dst y (space.trans size.symm) (space ▸ fits) shape)
  intro out h
  rw [h,coins,check_eq p y sent.val size fits]

/-- Every successful restoration projects back to the claimed scalar,
even for adversarial transmitted lanes. -/
theorem projects {b : ℕ} (p : Path F128 b 0) (rs sent dst : Slice F128) (y : F128)
    (coins : rs.val = draws p) (size : sent.val.length + 1 = 2^b)
    (space : dst.val.length = 2^b) (fits : 2^b ≤ 32) :
    run rs sent dst y ⦃ out => out.map (projectList rs.val) =
      if coefficient p = 0 then none else some y ⦄ := by
  apply spec_mono (restore_eq p rs sent dst y coins size space fits)
  intro out h
  rw [h,coins]
  split
  · rfl
  · rename_i ok
    rw [Option.map_some,project_eq,project p ok]

end Ironwood.Verifier.Rust
