import Rust.SkipDomain

/-! Prove the extracted seven-coordinate friendly prefix and 21-coordinate
full packet evaluation point. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.gf8 epoch_joinsplit.inner.skip
open Ironwood.Inner Ironwood.Commitment Ironwood.Verifier.Arithmetic
open Ironwood.Boundary Ironwood.Boundary.Simulator.Flow
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem friendly_unit (i : Fin 7) : 1 + monbijouFriendlyGen i ≠ 0 := by
  intro h0
  have hpt : monbijouFriendlyPt i = 0 := by simp [monbijouFriendlyPt, h0]
  let b : Fin 7 → Bool := fun j => decide (j = i)
  have hbasis : DriftLab.Binary.basis monbijouFriendlyPt b = 0 := by
    unfold DriftLab.Binary.basis
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [b, hpt]
  let f : (Fin 7 → Bool) → Bool := fun m => decide (m = b)
  have hsum : (∑ m : Fin 7 → Bool, DriftLab.Binary.basis monbijouFriendlyPt m *
      DriftLab.R1CS.bit (f m)) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = b
    · subst hm; simp [hbasis]
    · simp [f, hm, DriftLab.R1CS.bit]
  have hf := monbijouFriendlyPt_linIndep f hsum b
  simp [f] at hf

private theorem gen_array_eq :
    let a1 := ALPHA_8
    ∀ {a2 a4 i0 i1 i2 : U64},
      word a2 = word a1 * word a1 →
      word a4 = word a2 * word a2 →
      i0.val = 2 → i1.val = 4 → i2.val = 16 →
      [embed a1, embed a2, embed a4, embed i0, embed i1, embed i2,
       LaneCodec.bits.symm ((1#u64).bv ++ (0#u64).bv)] = List.ofFn monbijouFriendlyGen := by
  intro a1 a2 a4 i0 i1 i2 ha2 ha4 hi0 hi1 hi2
  have h1 : embed a1 = monbijouFriendlyGen 0 := by
    change gf64Hom (word a1) = gf8Hom monbijouX8
    rw [alpha8_word]; simp [gf8Hom]
  have h2 : embed a2 = monbijouFriendlyGen 1 := by
    change gf64Hom (word a2) = gf8Hom (monbijouX8 ^ 2)
    rw [ha2, alpha8_word, sq]; simp [gf8Hom]
  have h4 : embed a4 = monbijouFriendlyGen 2 := by
    change gf64Hom (word a4) = gf8Hom (monbijouX8 ^ 4)
    rw [ha4, ha2, alpha8_word]
    have hp : monbijouAlpha8 * monbijouAlpha8 * (monbijouAlpha8 * monbijouAlpha8) =
        monbijouAlpha8 ^ 4 := by ring
    rw [hp]; simp [gf8Hom]
  have hx1 : embed i0 = monbijouFriendlyGen 3 := by
    have e : evalWord (1 <<< 1) = monbijouX64 := by
      rw [eval_shift, pow_one, show evalWord 1 = 1 by simp [evalWord], one_mul]
    change gf64Hom (evalWord i0.val) = gf64Hom monbijouX64
    rw [hi0]; exact congrArg gf64Hom e
  have hx2 : embed i1 = monbijouFriendlyGen 4 := by
    have e : evalWord (1 <<< 2) = monbijouX64 ^ 2 := by
      rw [eval_shift, show evalWord 1 = 1 by simp [evalWord], one_mul]
    change gf64Hom (evalWord i1.val) = gf64Hom (monbijouX64 ^ 2)
    rw [hi1]; exact congrArg gf64Hom e
  have hx4 : embed i2 = monbijouFriendlyGen 5 := by
    have e : evalWord (1 <<< 4) = monbijouX64 ^ 4 := by
      rw [eval_shift, show evalWord 1 = 1 by simp [evalWord], one_mul]
    change gf64Hom (evalWord i2.val) = gf64Hom (monbijouX64 ^ 4)
    rw [hi2]; exact congrArg gf64Hom e
  have hy : LaneCodec.bits.symm ((1#u64).bv ++ (0#u64).bv) = monbijouFriendlyGen 6 := by
    rw [pack]
    change Arithmetic.pair (evalWord 0) (evalWord 1) = monbijouY128
    simp [Arithmetic.pair, evalWord]
  rw [h1, h2, h4, hx1, hx2, hx4, hy]
  rfl

theorem friendly_coords_eq :
    friendly_coords ⦃ a => a.val = List.ofFn monbijouFriendlyPt ⦄ := by
  unfold friendly_coords
  step as ⟨a2, ha2⟩
  step as ⟨a4, ha4⟩
  simp only [from_gf64, new_eq, F128.ZERO, bind_ok]
  step as ⟨i0, hi0⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  let gens := Array.make 7#usize
    [embed ALPHA_8, embed a2, embed a4, embed i0, embed i1, embed i2,
     LaneCodec.bits.symm ((1#u64).bv ++ (0#u64).bv)]
  have hgens : gens.val = List.ofFn monbijouFriendlyGen := by
    change [embed ALPHA_8, embed a2, embed a4, embed i0, embed i1, embed i2,
      LaneCodec.bits.symm ((1#u64).bv ++ (0#u64).bv)] = _
    exact gen_array_eq ha2 ha4 (by scalar_tac) (by scalar_tac) (by scalar_tac)
  unfold friendly_coords_loop
  apply loop.spec_decr_nat (fun p => 7 - p.2.val)
    (fun p => p.2.val ≤ 7 ∧ ∀ j : Fin 7, j.val < p.2.val → p.1.val[j.val]? = some (monbijouFriendlyPt j))
  · rintro ⟨out, k⟩ ⟨kle, hdone⟩
    dsimp only at kle hdone
    simp only [friendly_coords_loop.body]
    split
    · have hk7 : k.val < 7 := by scalar_tac
      step as ⟨gk, hgk⟩
      have hgk_eq : gk = monbijouFriendlyGen ⟨k.val, hk7⟩ := by
        have h1 : gens.val[k.val]? = some gk := by
          rw [List.getElem?_eq_getElem (by scalar_tac), hgk]
        rw [hgens, List.getElem?_ofFn, dite_eq_left hk7] at h1
        exact Option.some.inj h1.symm
      simp only [F128.ONE, bind_ok, xor_eq]
      apply WP.spec_bind (inv_eq (1 + gk))
      intro o ho
      have hne : 1 + gk ≠ 0 := hgk_eq ▸ friendly_unit ⟨k.val, hk7⟩
      rw [ite_eq_right hne] at ho
      subst ho
      have hexp : core.option.Option.expect (some (1 + gk)⁻¹) (toStr "1 + g_k != 0") =
          ok (1 + gk)⁻¹ := rfl
      rw [hexp, bind_ok]
      apply WP.spec_bind (tower_mul gk (1 + gk)⁻¹)
      intro prod hprod
      step*
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [k1_post] at hj
      rw [a_post, Array.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [List.getElem?_set_ne (by omega)]
        exact hdone j hlt
      · have hj_eq : j = ⟨k.val, hk7⟩ := Fin.ext heq
        subst hj_eq
        rw [List.getElem?_set_self (by scalar_tac), hprod, hgk_eq]
        exact congrArg some (div_eq_mul_inv _ _).symm
    · have hk7 : k.val = 7 := by scalar_tac
      apply (WP.spec_ok _).mpr
      apply List.ext_getElem
      · rw [out.property, List.length_ofFn]; rfl
      · intro j hj1 hj2
        rw [List.length_ofFn] at hj2
        rw [List.getElem_ofFn]
        have h := hdone ⟨j, hj2⟩ (by omega)
        rw [List.getElem?_eq_getElem hj1] at h
        exact Option.some.inj h
  · exact ⟨by decide, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem friendly_eq_coords_eq :
    friendly_eq_coords ⦃ a => a.val = List.ofFn monbijouFriendlyPt ⦄ :=
  friendly_coords_eq

theorem extend_f128 (v : alloc.vec.Vec F128) (s : Slice F128)
    (fit : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice F128.Insts.CoreCloneClone v s
      ⦃ out => out.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have h : v.length + s.length ≤ Usize.max := fit
  rw [dite_eq_left h]
  apply WP.spec_bind (List.clone_spec (fun _ _ => rfl))
  intro l hl
  simp [hl.1]

theorem full_packet_point_eq (y_outer : Slice F128) (fit : 7 + y_outer.val.length ≤ Usize.max) :
    full_packet_point y_outer ⦃ v => v.val = List.ofFn monbijouFriendlyPt ++ y_outer.val ⦄ := by
  unfold full_packet_point INNER_PKT_BITS
  step as ⟨cap, _⟩
  apply WP.spec_bind friendly_eq_coords_eq
  intro a ha
  step as ⟨s, hs⟩
  have hs_val : s.val = List.ofFn monbijouFriendlyPt := by
    rw [hs, Array.val_to_slice, ha]
  apply WP.spec_bind (extend_f128 _ s (by simp [alloc.vec.Vec.with_capacity, hs_val]; omega))
  intro out1 hout1
  apply WP.spec_mono (extend_f128 out1 y_outer (by rw [hout1]; simp [alloc.vec.Vec.with_capacity, hs_val]; exact fit))
  intro out2 hout2
  rw [hout2, hout1]
  simp [alloc.vec.Vec.with_capacity, hs_val]

theorem full_packet_initial (y_outer : Slice F128) (z : Fin 14 → F128)
    (hy : y_outer.val = List.ofFn z) :
    full_packet_point y_outer ⦃ v => v.val = List.ofFn (initialPoint (Entry.high z)) ⦄ := by
  have fit : 7 + y_outer.val.length ≤ Usize.max := by
    rw [hy, List.length_ofFn]; scalar_tac
  apply WP.spec_mono (full_packet_point_eq y_outer fit)
  intro v hv
  rw [hv, hy]
  apply List.ext_getElem
  · simp
  intro k hk1 hk2
  rw [List.length_ofFn] at hk2
  rw [List.getElem_ofFn]
  symm
  unfold initialPoint full gf128FriendlyPrefix
  dsimp only
  by_cases h7 : k < 7
  · rw [List.getElem_append_left (by simp [h7]), List.getElem_ofFn]
    have h17 : k < 7 + 10 := by omega
    have h1 : Fin.append (Fin.append monbijouFriendlyPt (Entry.high z).2) (Entry.high z).1 ⟨k, hk2⟩ =
        Fin.append monbijouFriendlyPt (Entry.high z).2 ⟨k, h17⟩ := by
      simpa using Fin.append_left (Fin.append monbijouFriendlyPt (Entry.high z).2) (Entry.high z).1 ⟨k, h17⟩
    rw [h1]
    simpa using Fin.append_left monbijouFriendlyPt (Entry.high z).2 ⟨k, h7⟩
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    by_cases h17 : k < 17
    · have h17' : k < 7 + 10 := h17
      have h1 : Fin.append (Fin.append monbijouFriendlyPt (Entry.high z).2) (Entry.high z).1 ⟨k, hk2⟩ =
          Fin.append monbijouFriendlyPt (Entry.high z).2 ⟨k, h17'⟩ := by
        simpa using Fin.append_left (Fin.append monbijouFriendlyPt (Entry.high z).2) (Entry.high z).1 ⟨k, h17'⟩
      rw [h1]
      have h2 : Fin.append monbijouFriendlyPt (Entry.high z).2 ⟨7 + (k - 7), by omega⟩ =
          (Entry.high z).2 ⟨k - 7, by omega⟩ :=
        Fin.append_right monbijouFriendlyPt (Entry.high z).2 ⟨k - 7, by omega⟩
      have hidx : (⟨k, h17'⟩ : Fin (7 + 10)) = ⟨7 + (k - 7), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, h2]
      rfl
    · have h1 : Fin.append (Fin.append monbijouFriendlyPt (Entry.high z).2) (Entry.high z).1
          ⟨(7 + 10) + (k - 17), by omega⟩ = (Entry.high z).1 ⟨k - 17, by omega⟩ :=
        Fin.append_right (Fin.append monbijouFriendlyPt (Entry.high z).2) (Entry.high z).1 ⟨k - 17, by omega⟩
      have hidx : (⟨k, hk2⟩ : Fin (7 + 10 + 4)) = ⟨(7 + 10) + (k - 17), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, h1]
      exact congrArg z (Fin.ext (by change 10 + (k - 17) = k - 7; omega))

end Ironwood.Verifier.Rust.Native
