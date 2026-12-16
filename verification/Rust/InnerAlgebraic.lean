import Rust.Accumulator
import Rust.InnerReplay

/-! Correspondence of extracted inner algebraic target replay (`coset63_weights_and_lanes`,
`sumcheck_suffix_weights`, `frob_inv_direct`, `frobenius_sq_weights`, `replay_frobenius_target`,
`replay_inner_algebraic`) and composition bridge expansion (`composition::bridge::expand`)
with `Ironwood.Inner.score`, `Opening.target`, and `Ironwood.Composition.Layout.padTerms`. -/
noncomputable section
namespace Ironwood.Verifier.Rust.InnerAlgebraic
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.field.gf8
open epoch_joinsplit.inner epoch_joinsplit.inner.skip epoch_joinsplit.inner.sumcheck_abc
open epoch_joinsplit.inner.replay epoch_joinsplit.frobenius.algebra
open epoch_joinsplit.composition.bridge
open Ironwood.Inner Ironwood.Composition Ironwood.Privacy
open Ironwood.Commitment Ironwood.Verifier.Arithmetic
open Ironwood.Boundary Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Verifier.Rust.Native Ironwood.Verifier.Rust.Driver
open DriftLab Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

/-! ### Basic field & vector primitives -/

theorem sq_eq (x : F128) :
    F128.sq x ⦃ y => y = x ^ 2 ⦄ := by
  unfold F128.sq
  apply WP.spec_mono (tower_mul x x)
  intro y hy
  rw [hy, sq]

theorem eq_bit_eq (x y : F128) :
    epoch_joinsplit.eq.eq_bit x y ⦃ z => z = Sumcheck.eqWeight x y ⦄ := by
  unfold epoch_joinsplit.eq.eq_bit
  simp only [F128.ONE, bind_ok, xor_eq, spec_ok]
  exact (SC.eq_bit x y).symm

theorem inv_or_zero_eq (x : F128) :
    inv_or_zero x ⦃ y => y = x⁻¹ ⦄ := by
  unfold inv_or_zero
  apply WP.spec_bind (inv_eq x)
  intro o ho
  by_cases hx : x = 0
  · subst hx
    simp [ho, F128.ZERO, spec_ok]
  · simp [ho, hx, spec_ok]

theorem subspace_u7_len_eq :
    SUBSPACE_U7_LEN ⦃ n => n = 128#usize ⦄ := by
  unfold SUBSPACE_U7_LEN
  apply WP.spec_bind skip_lanes_eq
  rintro _ rfl
  step as ⟨m, hm⟩
  exact UScalar.eq_of_val_eq (by scalar_tac)

theorem copy_f128_slice_eq (s : Slice F128) :
    copy_f128_slice s ⦃ v => v.val = s.val ⦄ := by
  unfold copy_f128_slice
  apply WP.spec_mono (extend_f128 _ s (by simp [alloc.vec.Vec.with_capacity]))
  intro v hv
  simpa [alloc.vec.Vec.with_capacity] using hv

theorem bit_target_eq (a b sum eq beta gamma : F128) :
    bit_target a b sum eq beta gamma ⦃ v =>
      v = a + beta * b + gamma * (sum + eq * (a * b)) ⦄ := by
  unfold bit_target
  apply WP.spec_bind (tower_mul beta b)
  intro f hf
  simp only [xor_eq, bind_ok]
  apply WP.spec_bind (tower_mul a b)
  intro f2 hf2
  apply WP.spec_bind (tower_mul eq f2)
  intro f3 hf3
  apply WP.spec_bind (tower_mul gamma (sum + f3))
  intro f5 hf5
  apply (WP.spec_ok _).mpr
  rw [hf, hf5, hf3, hf2]

/-! ### `coset63_weights_and_lanes`: concrete `U_7` points, barycentric lane weights, and `beta` -/

def gridEquiv : Fin 128 ≃ Grid.Index where
  toFun u := if h : u.val < 64 then .inl ⟨u.val, h⟩ else .inr ⟨u.val - 64, by omega⟩
  invFun
    | .inl k => ⟨k.val, by omega⟩
    | .inr k => ⟨64 + k.val, by omega⟩
  left_inv u := by
    by_cases h : u.val < 64
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  right_inv idx := by
    cases idx with
    | inl k => simp [k.isLt]
    | inr k =>
      have hnot : ¬(64 + k.val < 64) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

def gridPoint (u : Fin 128) : F128 := gf128Grid.points (gridEquiv u)

private def gridPointNat (j : ℕ) : F128 :=
  if h : j < 128 then gridPoint ⟨j, h⟩ else 0

private theorem gridPoint_inl (k : Fin 64) :
    gridPoint ⟨k.val, by omega⟩ = gf128Grid.lane k := by
  simp [gridPoint, gridEquiv, k.isLt, Grid.points]

private theorem gridPoint_inr (k : Fin 64) :
    gridPoint ⟨64 + k.val, by omega⟩ = gf128Grid.points (.inr k) := by
  have h : (⟨64 + k.val, by omega⟩ : Fin 128) = gridEquiv.symm (.inr k) := rfl
  rw [h, gridPoint, Equiv.apply_symm_apply]

private theorem testBit_add_64 (k : ℕ) (hk : k < 64) (i : Fin 8) :
    (64 + k).testBit i.val = (if i.val = 6 then true else k.testBit i.val) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only
  interval_cases iv <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;> omega

private theorem phi8_gridPoint (u : Fin 128) :
    algebraMap GF64 GF128 (phi8Aux u.val 8) = gridPoint u := by
  by_cases h : u.val < 64
  · have hpt : gridPoint u = LaneSkip.lane gf128Grid.nodes ⟨u.val, h⟩ := by
      simp [gridPoint, gridEquiv, h, Grid.points, Grid.nodes, LaneSkip.lane]
    rw [hpt, lane_eq]
  · let k : Fin 64 := ⟨u.val - 64, by omega⟩
    have hu : u.val = 64 + k.val := by dsimp [k]; omega
    have hpt : gridPoint u = gf128Grid.shift + LaneSkip.lane gf128Grid.nodes k := by
      simp [gridPoint, gridEquiv, h, Grid.points, Grid.nodes, LaneSkip.lane, k]
    have hshift : gf128Grid.shift = algebraMap GF64 GF128 (monbijouAlpha8 ^ 6) := by
      change gf8Hom (byteBasis 6) = gf64Hom (monbijouAlpha8 ^ 6)
      have hb : gf8ToGf64 (byteBasis 6) = monbijouAlpha8 ^ 6 := by
        rw [byteBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [show gf8PowerBasis.gen = monbijouX8 from AdjoinRoot.powerBasis_gen _,
          map_pow, gf8ToGf64_X8]
        rfl
      rw [← hb]
      rfl
    have hsum : phi8Aux (64 + k.val) 8 = monbijouAlpha8 ^ 6 + phi8Aux k.val 8 := by
      rw [phi8Aux_sum, phi8Aux_sum]
      have h6_zero : k.val.testBit 6 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt k.isLt]
        rfl
      calc
        (∑ i : Fin 8, if (64 + k.val).testBit i.val then monbijouAlpha8 ^ i.val else 0)
          = ∑ i : Fin 8, ((if i = 6 then monbijouAlpha8 ^ 6 else 0) +
              (if k.val.testBit i.val then monbijouAlpha8 ^ i.val else 0)) := by
            refine sum_congr rfl fun i _ => ?_
            rw [testBit_add_64 k.val k.isLt i]
            by_cases hi : i = 6
            · subst hi; simp [h6_zero]
            · have hval : i.val ≠ 6 := fun e => hi (Fin.ext e)
              simp [hi, hval]
        _ = monbijouAlpha8 ^ 6 + ∑ i : Fin 8, if k.val.testBit i.val then monbijouAlpha8 ^ i.val else 0 := by
            rw [sum_add_distrib, sum_ite_eq' univ (6 : Fin 8)]
            simp
    rw [hpt, hu, hsum, map_add, hshift, lane_eq]

private def prodRange (g : ℕ → F128) : ℕ → F128
  | 0 => 1
  | k + 1 => prodRange g k * g k

private theorem prodRange_eq_fin (g : ℕ → F128) :
    ∀ n : ℕ, prodRange g n = ∏ i : Fin n, g i.val
  | 0 => by simp [prodRange]
  | n + 1 => by
    rw [prodRange, prodRange_eq_fin g n, Fin.prod_univ_castSucc]
    rfl

private theorem prod_univ_erase_zero {m : ℕ} (g : Fin (m + 1) → F128) :
    (∏ x ∈ (univ : Finset (Fin (m + 1))).erase 0, g x) = ∏ j : Fin m, g j.succ := by
  have himg : (univ : Finset (Fin (m + 1))).erase 0 = Finset.image Fin.succ univ := by
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
    constructor
    · intro hne
      cases x using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j => exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact Fin.succ_ne_zero j
  rw [himg, prod_image fun a _ b _ h => Fin.succ_injective m h]

private theorem coset_loop0_eq (pts0 : Aeneas.Std.Array F128 128#usize) :
    coset63_weights_and_lanes_loop0 pts0 0#usize ⦃ pts =>
      pts.val = List.ofFn gridPoint ⦄ := by
  unfold coset63_weights_and_lanes_loop0
  apply loop.spec_decr_nat (fun p => 128 - p.2.val)
    (fun p => p.2.val ≤ 128 ∧
      ∀ j : Fin 128, j.val < p.2.val → p.1.val[j.val]? = some (gridPoint j))
  · rintro ⟨arr, u⟩ ⟨hle, hdone⟩
    dsimp only at hle hdone
    simp only [coset63_weights_and_lanes_loop0.body]
    apply WP.spec_bind subspace_u7_len_eq
    rintro _ rfl
    split
    · have hu : u.val < 128 := by scalar_tac
      step as ⟨ub, hub⟩
      have hub_val : ub.val = u.val := by
        rw [hub, UScalar.cast_val_eq]
        change u.val % 256 = u.val
        omega
      apply WP.spec_bind (phi8_eq ub)
      intro w hw
      have hnew : F128.new w 0#u64 = ok (gridPoint ⟨u.val, hu⟩) := by
        have hf : F128.new w 0#u64 = ok (embed w) := from_gf64 w
        rw [hf, embed, hw, hub_val]
        exact congrArg ok (phi8_gridPoint ⟨u.val, hu⟩)
      rw [hnew, bind_ok]
      step as ⟨a, ha⟩
      step as ⟨u1, hu1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [hu1] at hj
      rw [ha, Array.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [List.getElem?_set_ne (by omega)]
        exact hdone j hlt
      · have hj_eq : j = ⟨u.val, hu⟩ := Fin.ext heq
        subst hj_eq
        rw [List.getElem?_set_self (by scalar_tac)]
    · have hu : u.val = 128 := by scalar_tac
      apply (WP.spec_ok _).mpr
      apply List.ext_getElem
      · rw [arr.property, List.length_ofFn]; rfl
      · intro j hj1 hj2
        rw [List.length_ofFn] at hj2
        rw [List.getElem_ofFn]
        have h := hdone ⟨j, hj2⟩ (by omega)
        rw [List.getElem?_eq_getElem hj1] at h
        exact Option.some.inj h
  · dsimp only
    exact ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem get_gridPoint {pts : Aeneas.Std.Array F128 128#usize}
    (hpts : pts.val = List.ofFn gridPoint) {k : ℕ} (hk : k < 128) (hk' : k < pts.val.length) :
    pts.val[k]'hk' = gridPoint ⟨k, hk⟩ := by
  have h : (List.ofFn gridPoint)[k]? = some (pts.val[k]'hk') :=
    hpts ▸ List.getElem?_eq_getElem hk'
  rw [List.getElem?_ofFn, dite_eq_left hk] at h
  exact Option.some.inj h.symm

private theorem coset_loop1_eq (pts : Aeneas.Std.Array F128 128#usize)
    (hpts : pts.val = List.ofFn gridPoint) :
    coset63_weights_and_lanes_loop1 pts 1 1#usize ⦃ c =>
      c = Grid.denom gf128Grid.lane 0 ⦄ := by
  unfold coset63_weights_and_lanes_loop1
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ 64 ∧
      p.1 = prodRange (fun j => gridPointNat (j + 1)) (p.2.val - 1))
  · rintro ⟨acc, k⟩ ⟨hlo, hhi, hacc⟩
    dsimp only at hlo hhi hacc
    simp only [coset63_weights_and_lanes_loop1.body]
    apply WP.spec_bind skip_lanes_eq
    rintro _ rfl
    split
    · have hk : k.val < 64 := by scalar_tac
      step as ⟨f, hf⟩
      have hf_eq : f = gridPointNat k.val := by
        rw [hf, get_gridPoint hpts (by omega) (by scalar_tac), gridPointNat,
          dite_eq_left (by omega)]
      apply WP.spec_bind (tower_mul acc f)
      intro acc1 hacc1
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hsub : k1.val - 1 = (k.val - 1) + 1 := by omega
      have hidx : (k.val - 1) + 1 = k.val := by omega
      rw [hacc1, hacc, hf_eq, hsub, prodRange, hidx]
    · have hk : k.val = 64 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [hacc, hk, show 64 - 1 = 63 by rfl, prodRange_eq_fin, Grid.denom, prod_univ_erase_zero]
      refine prod_congr rfl fun j _ => ?_
      have hj128 : j.val + 1 < 128 := by omega
      rw [gridPointNat, dite_eq_left hj128]
      simpa [Fin.val_succ, add_comm] using gridPoint_inl j.succ
  · dsimp only
    exact ⟨by decide, by decide, rfl⟩

private theorem coset_loop2_eq (z : F128) (pts : Aeneas.Std.Array F128 128#usize)
    (hpts : pts.val = List.ofFn gridPoint) :
    coset63_weights_and_lanes_loop2 z pts 1 0#usize ⦃ zs =>
      zs = ∏ k : Fin 64, (z + gf128Grid.lane k) ⦄ := by
  unfold coset63_weights_and_lanes_loop2
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => p.2.val ≤ 64 ∧
      p.1 = prodRange (fun j => z + gridPointNat j) p.2.val)
  · rintro ⟨acc, k⟩ ⟨hhi, hacc⟩
    dsimp only at hhi hacc
    simp only [coset63_weights_and_lanes_loop2.body]
    apply WP.spec_bind skip_lanes_eq
    rintro _ rfl
    split
    · have hk : k.val < 64 := by scalar_tac
      step as ⟨f, hf⟩
      have hf_eq : f = gridPointNat k.val := by
        rw [hf, get_gridPoint hpts (by omega) (by scalar_tac), gridPointNat,
          dite_eq_left (by omega)]
      simp only [xor_eq, bind_ok]
      apply WP.spec_bind (tower_mul acc (z + f))
      intro acc1 hacc1
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hacc1, hacc, hf_eq, hk1, prodRange]
    · have hk : k.val = 64 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [hacc, hk, prodRange_eq_fin]
      refine prod_congr rfl fun j _ => ?_
      rw [gridPointNat, dite_eq_left (by omega : j.val < 128), gridPoint_inl]
  · dsimp only
    exact ⟨by decide, rfl⟩

private theorem coset_loop3_eq (z : F128) (hz : offGrid z)
    (pts : Aeneas.Std.Array F128 128#usize) (hpts : pts.val = List.ofFn gridPoint)
    (scale_s : F128) (hscale : scale_s = Grid.scale gf128Grid.lane 0 z)
    (lw0 : Aeneas.Std.Array F128 64#usize) :
    coset63_weights_and_lanes_loop3 z pts scale_s lw0 0#usize ⦃ lw =>
      lw.val = List.ofFn (fun k : Fin 64 => (Lagrange.basis univ gf128Grid.lane k).eval z) ⦄ := by
  unfold coset63_weights_and_lanes_loop3
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => p.2.val ≤ 64 ∧ ∀ j : Fin 64, j.val < p.2.val →
      p.1.val[j.val]? = some ((Lagrange.basis univ gf128Grid.lane j).eval z))
  · rintro ⟨arr, k⟩ ⟨hhi, hdone⟩
    dsimp only at hhi hdone
    simp only [coset63_weights_and_lanes_loop3.body]
    apply WP.spec_bind skip_lanes_eq
    rintro _ rfl
    split
    · have hk : k.val < 64 := by scalar_tac
      step as ⟨f, hf⟩
      have hf_eq : f = gf128Grid.lane ⟨k.val, hk⟩ :=
        (hf.trans (get_gridPoint hpts (by omega) (by scalar_tac))).trans (gridPoint_inl ⟨k.val, hk⟩)
      simp only [xor_eq, bind_ok]
      apply WP.spec_bind (inv_or_zero_eq (z + f))
      intro f2 hf2
      apply WP.spec_bind (tower_mul scale_s f2)
      intro f3 hf3
      step as ⟨a, ha⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [hk1] at hj
      rw [ha, Array.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [List.getElem?_set_ne (by omega)]
        exact hdone j hlt
      · have hj_eq : j = ⟨k.val, hk⟩ := Fin.ext heq
        subst hj_eq
        rw [List.getElem?_set_self (by scalar_tac), hf3, hf2, hscale, hf_eq]
        exact congrArg some
          (Grid.barycentric gf128Grid.lane 0 gf128Grid.zero gf128Grid.closed ⟨k.val, hk⟩ z (hz _)).symm
    · have hk : k.val = 64 := by scalar_tac
      apply (WP.spec_ok _).mpr
      apply List.ext_getElem
      · rw [arr.property, List.length_ofFn]; rfl
      · intro j hj1 hj2
        rw [List.length_ofFn] at hj2
        rw [List.getElem_ofFn]
        have h := hdone ⟨j, hj2⟩ (by omega)
        rw [List.getElem?_eq_getElem hj1] at h
        exact Option.some.inj h
  · dsimp only
    exact ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem coset_loop4_eq (z : F128) (pts : Aeneas.Std.Array F128 128#usize)
    (hpts : pts.val = List.ofFn gridPoint) :
    coset63_weights_and_lanes_loop4 z pts 0#usize ⦃ hit =>
      match hit with
      | some pt => ∃ hpt : pt.val < 64, z = gf128Grid.points (.inr ⟨pt.val, hpt⟩)
      | none => ∀ j : Fin 64, z ≠ gf128Grid.points (.inr j) ⦄ := by
  unfold coset63_weights_and_lanes_loop4
  apply loop.spec_decr_nat (fun pt => 64 - pt.val)
    (fun pt => pt.val ≤ 64 ∧ ∀ j : Fin 64, j.val < pt.val → z ≠ gf128Grid.points (.inr j))
  · intro pt ⟨hle, hmiss⟩
    simp only [coset63_weights_and_lanes_loop4.body]
    apply WP.spec_bind skip_lanes_eq
    rintro _ rfl
    split
    · have hpt : pt.val < 64 := by scalar_tac
      step as ⟨idx, hidx⟩
      step as ⟨f, hf⟩
      have hf_eq : f = gf128Grid.points (.inr ⟨pt.val, hpt⟩) := by
        have h1 : f = gridPoint ⟨64 + pt.val, by omega⟩ := by
          have hg := get_gridPoint hpts (k := idx.val) (by omega) (by scalar_tac)
          have hfin : (⟨idx.val, by omega⟩ : Fin 128) = ⟨64 + pt.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact hf.trans (hg.trans (congrArg gridPoint hfin))
        exact h1.trans (gridPoint_inr ⟨pt.val, hpt⟩)
      rw [compare_eq, bind_ok]
      split
      · rename_i heq
        apply (WP.spec_ok _).mpr
        exact ⟨hpt, (of_decide_eq_true heq).trans hf_eq⟩
      · rename_i hne
        step as ⟨pt1, hpt1⟩
        refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
        rw [hpt1] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hmiss j hlt
        · have hj_eq : j = ⟨pt.val, hpt⟩ := Fin.ext heq
          subst hj_eq
          intro hz
          exact hne (decide_eq_true (hz.trans hf_eq.symm))
    · have hpt : pt.val = 64 := by scalar_tac
      apply (WP.spec_ok _).mpr
      exact fun j => hmiss j (by omega)
  · exact ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem coset_loop5_eq (pts : Aeneas.Std.Array F128 128#usize)
    (hpts : pts.val = List.ofFn gridPoint) :
    coset63_weights_and_lanes_loop5 pts 1 1#usize ⦃ c =>
      c = Grid.denom gf128Grid.points (.inl 0) ⦄ := by
  unfold coset63_weights_and_lanes_loop5
  apply loop.spec_decr_nat (fun p => 128 - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ 128 ∧
      p.1 = prodRange (fun j => gridPointNat (j + 1)) (p.2.val - 1))
  · rintro ⟨acc, u⟩ ⟨hlo, hhi, hacc⟩
    dsimp only at hlo hhi hacc
    simp only [coset63_weights_and_lanes_loop5.body]
    apply WP.spec_bind subspace_u7_len_eq
    rintro _ rfl
    split
    · have hu : u.val < 128 := by scalar_tac
      step as ⟨f, hf⟩
      have hf_eq : f = gridPointNat u.val := by
        rw [hf, get_gridPoint hpts hu (by scalar_tac), gridPointNat, dite_eq_left hu]
      apply WP.spec_bind (tower_mul acc f)
      intro acc1 hacc1
      step as ⟨u1, hu1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hsub : u1.val - 1 = (u.val - 1) + 1 := by omega
      have hidx : (u.val - 1) + 1 = u.val := by omega
      rw [hacc1, hacc, hf_eq, hsub, prodRange, hidx]
    · have hu : u.val = 128 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [hacc, hu, show 128 - 1 = 127 by rfl, prodRange_eq_fin]
      have hnat : (∏ j : Fin 127, gridPointNat (j.val + 1)) = ∏ j : Fin 127, gridPoint j.succ := by
        refine prod_congr rfl fun j _ => ?_
        rw [gridPointNat, dite_eq_left (by omega : j.val + 1 < 128)]
        rfl
      rw [hnat, ← prod_univ_erase_zero gridPoint, Grid.denom]
      refine prod_bij (fun u _ => gridEquiv u) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_erase, mem_univ, and_true] at ha ⊢
        intro heq
        exact ha (gridEquiv.injective (heq.trans (show .inl 0 = gridEquiv 0 by rfl)))
      · intro a _ b _ h
        exact gridEquiv.injective h
      · intro idx hidx
        simp only [mem_erase, mem_univ, and_true] at hidx ⊢
        refine ⟨gridEquiv.symm idx, ?_, gridEquiv.apply_symm_apply idx⟩
        intro heq
        exact hidx ((gridEquiv.apply_symm_apply idx).symm.trans (congrArg gridEquiv heq))
      · intro a _
        rfl
  · dsimp only
    exact ⟨by decide, by decide, rfl⟩

private theorem coset_loop6_eq (z : F128) (pts : Aeneas.Std.Array F128 128#usize)
    (hpts : pts.val = List.ofFn gridPoint) :
    coset63_weights_and_lanes_loop6 z pts 1 0#usize ⦃ zu =>
      zu = ∏ idx : Grid.Index, (z + gf128Grid.points idx) ⦄ := by
  unfold coset63_weights_and_lanes_loop6
  apply loop.spec_decr_nat (fun p => 128 - p.2.val)
    (fun p => p.2.val ≤ 128 ∧
      p.1 = prodRange (fun j => z + gridPointNat j) p.2.val)
  · rintro ⟨acc, u⟩ ⟨hhi, hacc⟩
    dsimp only at hhi hacc
    simp only [coset63_weights_and_lanes_loop6.body]
    apply WP.spec_bind subspace_u7_len_eq
    rintro _ rfl
    split
    · have hu : u.val < 128 := by scalar_tac
      step as ⟨f, hf⟩
      have hf_eq : f = gridPointNat u.val := by
        rw [hf, get_gridPoint hpts hu (by scalar_tac), gridPointNat, dite_eq_left hu]
      simp only [xor_eq, bind_ok]
      apply WP.spec_bind (tower_mul acc (z + f))
      intro acc1 hacc1
      step as ⟨u1, hu1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hacc1, hacc, hf_eq, hu1, prodRange]
    · have hu : u.val = 128 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [hacc, hu, prodRange_eq_fin]
      have hnat : (∏ j : Fin 128, (z + gridPointNat j.val)) = ∏ j : Fin 128, (z + gridPoint j) := by
        refine prod_congr rfl fun j _ => ?_
        rw [gridPointNat, dite_eq_left j.isLt]
      rw [hnat]
      exact Equiv.prod_comp gridEquiv fun idx => z + gf128Grid.points idx
  · dsimp only
    exact ⟨by decide, rfl⟩

private theorem coset_loop7_eq (z : F128) (hall : ∀ idx : Grid.Index, z ≠ gf128Grid.points idx)
    (pts : Aeneas.Std.Array F128 128#usize) (hpts : pts.val = List.ofFn gridPoint)
    (beta0 : Aeneas.Std.Array F128 63#usize)
    (scale_u7 inv_first : F128)
    (hscale : scale_u7 = Grid.scale gf128Grid.points (.inl 0) z)
    (hfirst : inv_first = (z + gf128Grid.points (.inr 0))⁻¹) :
    coset63_weights_and_lanes_loop7 64#usize z pts beta0 scale_u7 inv_first 0#usize ⦃ b =>
      b.val = List.ofFn (gf128Grid.beta z) ⦄ := by
  unfold coset63_weights_and_lanes_loop7
  apply loop.spec_decr_nat (fun p => 63 - p.2.val)
    (fun p => p.2.val ≤ 63 ∧ ∀ j : Fin 63, j.val < p.2.val →
      p.1.val[j.val]? = some (gf128Grid.beta z j))
  · rintro ⟨arr, idx⟩ ⟨hhi, hdone⟩
    dsimp only at hhi hdone
    simp only [coset63_weights_and_lanes_loop7.body]
    step as ⟨lim, hlim⟩
    split
    · have hidx : idx.val < 63 := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨f, hf⟩
      have hf_eq : f = gf128Grid.points (.inr (⟨idx.val, hidx⟩ : Fin 63).succ) := by
        have h1 : f = gridPoint ⟨64 + (idx.val + 1), by omega⟩ := by
          have hg := get_gridPoint hpts (k := i3.val) (by omega) (by scalar_tac)
          have hfin : (⟨i3.val, by omega⟩ : Fin 128) = ⟨64 + (idx.val + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact hf.trans (hg.trans (congrArg gridPoint hfin))
        exact h1.trans (gridPoint_inr (⟨idx.val, hidx⟩ : Fin 63).succ)
      simp only [xor_eq, bind_ok]
      apply WP.spec_bind (inv_or_zero_eq (z + f))
      intro inv_pt hinv_pt
      apply WP.spec_bind (tower_mul scale_u7 (inv_pt + inv_first))
      intro f3 hf3
      step as ⟨a, ha⟩
      step as ⟨idx1, hidx1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [hidx1] at hj
      rw [ha, Array.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [List.getElem?_set_ne (by omega)]
        exact hdone j hlt
      · have hj_eq : j = ⟨idx.val, hidx⟩ := Fin.ext heq
        subst hj_eq
        rw [List.getElem?_set_self (by scalar_tac), hf3, hinv_pt, hfirst, hscale, hf_eq]
        exact congrArg some (gf128Grid.off_grid z hall ⟨idx.val, hidx⟩).symm
    · have hidx : idx.val = 63 := by scalar_tac
      apply (WP.spec_ok _).mpr
      apply List.ext_getElem
      · rw [arr.property, List.length_ofFn]; rfl
      · intro j hj1 hj2
        rw [List.length_ofFn] at hj2
        rw [List.getElem_ofFn]
        have h := hdone ⟨j, hj2⟩ (by omega)
        rw [List.getElem?_eq_getElem hj1] at h
        exact Option.some.inj h
  · dsimp only
    exact ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem coset_loop8_eq (pt : Usize) (hpt : pt.val < 64)
    (beta0 : Aeneas.Std.Array F128 63#usize) :
    coset63_weights_and_lanes_loop8 0 1 beta0 pt 0#usize ⦃ b =>
      b.val = List.ofFn (gf128Grid.beta (gf128Grid.points (.inr ⟨pt.val, hpt⟩))) ⦄ := by
  unfold coset63_weights_and_lanes_loop8
  apply loop.spec_decr_nat (fun p => 63 - p.2.val)
    (fun p => p.2.val ≤ 63 ∧ ∀ j : Fin 63, j.val < p.2.val →
      p.1.val[j.val]? = some (gf128Grid.beta (gf128Grid.points (.inr ⟨pt.val, hpt⟩)) j))
  · rintro ⟨arr, idx⟩ ⟨hhi, hdone⟩
    dsimp only at hhi hdone
    simp only [coset63_weights_and_lanes_loop8.body]
    apply WP.spec_bind skip_lanes_eq
    rintro _ rfl
    step as ⟨lim, hlim⟩
    split
    · have hidx : idx.val < 63 := by scalar_tac
      have hval : (if pt = 0#usize then ok (1 : F128) else do
          let i2 ← idx + 1#usize
          if pt = i2 then ok 1 else ok 0) ⦃ f1 =>
          f1 = gf128Grid.beta (gf128Grid.points (.inr ⟨pt.val, hpt⟩)) ⟨idx.val, hidx⟩ ⦄ := by
        rw [gf128Grid.on_coset]
        split
        · rename_i h0
          have hp0 : (⟨pt.val, hpt⟩ : Fin 64) = 0 := Fin.ext (by dsimp; scalar_tac)
          rw [ite_eq_left (Or.inl hp0)]
          exact (WP.spec_ok _).mpr rfl
        · rename_i hn0
          step as ⟨i2, hi2⟩
          have hp0 : (⟨pt.val, hpt⟩ : Fin 64) ≠ 0 := fun e =>
            hn0 (UScalar.eq_of_val_eq (congrArg (fun x : Fin 64 => x.val) e))
          split
          · rename_i heq
            have hps : (⟨pt.val, hpt⟩ : Fin 64) = (⟨idx.val, hidx⟩ : Fin 63).succ :=
              Fin.ext (by dsimp; scalar_tac)
            rw [ite_eq_left (Or.inr hps)]
            exact (WP.spec_ok _).mpr rfl
          · rename_i hne
            have hps : (⟨pt.val, hpt⟩ : Fin 64) ≠ (⟨idx.val, hidx⟩ : Fin 63).succ := fun e =>
              hne (UScalar.eq_of_val_eq (by
                have h := congrArg (fun x : Fin 64 => x.val) e
                dsimp at h
                omega))
            rw [ite_eq_right (not_or.mpr ⟨hp0, hps⟩)]
            exact (WP.spec_ok _).mpr rfl
      apply WP.spec_bind hval
      intro f1 hf1
      step as ⟨a, ha⟩
      step as ⟨idx1, hidx1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [hidx1] at hj
      rw [ha, Array.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [List.getElem?_set_ne (by omega)]
        exact hdone j hlt
      · have hj_eq : j = ⟨idx.val, hidx⟩ := Fin.ext heq
        subst hj_eq
        rw [List.getElem?_set_self (by scalar_tac), hf1]
    · have hidx : idx.val = 63 := by scalar_tac
      apply (WP.spec_ok _).mpr
      apply List.ext_getElem
      · rw [arr.property, List.length_ofFn]; rfl
      · intro j hj1 hj2
        rw [List.length_ofFn] at hj2
        rw [List.getElem_ofFn]
        have h := hdone ⟨j, hj2⟩ (by omega)
        rw [List.getElem?_eq_getElem hj1] at h
        exact Option.some.inj h
  · dsimp only
    exact ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem coset63_weights_and_lanes_eq (z : F128) (hz : offGrid z) :
    coset63_weights_and_lanes z ⦃ res =>
      res.1.val = List.ofFn (gf128Grid.beta z) ∧
      res.2.val = List.ofFn (fun k : Fin 64 => (Lagrange.basis univ gf128Grid.lane k).eval z) ⦄ := by
  unfold coset63_weights_and_lanes
  simp only [F128.ZERO, F128.ONE, bind_ok]
  apply WP.spec_bind (coset_loop0_eq _)
  intro pts hpts
  apply WP.spec_bind (coset_loop1_eq pts hpts)
  intro c_s hc_s
  apply WP.spec_bind (coset_loop2_eq z pts hpts)
  intro z_s hz_s
  apply WP.spec_bind (inv_or_zero_eq c_s)
  intro inv_cs hinv_cs
  apply WP.spec_bind (tower_mul z_s inv_cs)
  intro scale_s hscale_s
  have hscale_eq : scale_s = Grid.scale gf128Grid.lane 0 z := by
    rw [hscale_s, hz_s, hinv_cs, hc_s, Grid.scale]
  apply WP.spec_bind (coset_loop3_eq z hz pts hpts scale_s hscale_eq _)
  intro lw hlw
  apply WP.spec_bind (coset_loop4_eq z pts hpts)
  intro hit hhit
  cases hit with
  | none =>
    apply WP.spec_bind (coset_loop5_eq pts hpts)
    intro c_u7 hc_u7
    apply WP.spec_bind (coset_loop6_eq z pts hpts)
    intro z_u7 hz_u7
    apply WP.spec_bind (inv_or_zero_eq c_u7)
    intro inv_cu7 hinv_cu7
    apply WP.spec_bind (tower_mul z_u7 inv_cu7)
    intro scale_u7 hscale_u7
    apply WP.spec_bind skip_lanes_eq
    rintro _ rfl
    step as ⟨f3, hf3⟩
    have hf3_eq : f3 = gf128Grid.points (.inr 0) :=
      (hf3.trans (get_gridPoint hpts (by decide) (by scalar_tac))).trans (gridPoint_inr 0)
    simp only [xor_eq, bind_ok]
    apply WP.spec_bind (inv_or_zero_eq (z + f3))
    intro inv_first hinv_first
    have hall : ∀ idx : Grid.Index, z ≠ gf128Grid.points idx := by
      rintro (k | k)
      · exact hz k
      · exact hhit k
    have hsc_u7 : scale_u7 = Grid.scale gf128Grid.points (.inl 0) z := by
      rw [hscale_u7, hz_u7, hinv_cu7, hc_u7, Grid.scale]
    apply WP.spec_bind (coset_loop7_eq z hall pts hpts _ scale_u7 inv_first hsc_u7
      (hinv_first.trans (by rw [hf3_eq])))
    intro b hb
    exact (WP.spec_ok _).mpr ⟨hb, hlw⟩
  | some pt =>
    obtain ⟨hpt, hz_eq⟩ := hhit
    apply WP.spec_bind (coset_loop8_eq pt hpt _)
    intro b hb
    rw [← hz_eq] at hb
    exact (WP.spec_ok _).mpr ⟨hb, hlw⟩

/-! ### `sumcheck_suffix_weights` vs `SC.suffix` -/

private theorem flatten_length {A : Type} :
    ∀ (n : ℕ) (xs : Messages A n), (Driver.flatten n xs).length = n
  | 0, _ => rfl
  | n + 1, (_, xs) => congrArg Nat.succ (flatten_length n xs)

private def suffixList : List (F128 × F128) → F128 × List (F128 × F128)
  | [] => (1, [])
  | (yi, xi) :: rest =>
    let (u, ws) := suffixList rest
    let e := u * Sumcheck.eqWeight yi xi
    (e, (e * (yi + xi), e * (yi + xi ^ 2)) :: ws)

private theorem suffixList_flatten :
    ∀ (n : ℕ) (cs : SC.Coins F128 n),
      suffixList (Driver.flatten n cs) = ((SC.suffix n cs).1, Driver.flatten n (SC.suffix n cs).2)
  | 0, _ => rfl
  | n + 1, ((yi, xi), xs) => by
    dsimp only [Driver.flatten, suffixList, SC.suffix]
    rw [suffixList_flatten n xs]

theorem sumcheck_suffix_weights_eq {n : ℕ} (cs : SC.Coins F128 n)
    (y x : Slice F128)
    (hy : y.val = (Driver.flatten n cs).map Prod.fst)
    (hx : x.val = (Driver.flatten n cs).map Prod.snd) :
    sumcheck_suffix_weights y x ⦃ res =>
      res.1 = (SC.suffix n cs).1 ∧ res.2.val = Driver.flatten n (SC.suffix n cs).2 ⦄ := by
  have hflat_len : (Driver.flatten n cs).length = n := flatten_length n cs
  have hylen : y.val.length = n := by rw [hy, List.length_map, hflat_len]
  have hxlen : x.val.length = n := by rw [hx, List.length_map, hflat_len]
  have hzip : List.zip y.val x.val = Driver.flatten n cs := by
    rw [hy, hx]
    clear hy hx hylen hxlen hflat_len y x
    induction (Driver.flatten n cs) with
    | nil => rfl
    | cons p ps ih => cases p; simp [ih]
  unfold sumcheck_suffix_weights
  have hlen_eq : Slice.len y = Slice.len x := UScalar.eq_of_val_eq (hylen.trans hxlen.symm)
  rw [hlen_eq]
  simp only [massert, ↓reduceIte, bind_ok]
  have hloop0 : sumcheck_suffix_weights_loop0 (Slice.len x)
      (alloc.vec.Vec.with_capacity (F128 × F128) (Slice.len x)) 0#usize ⦃ w =>
      w.val.length = n ⦄ := by
    unfold sumcheck_suffix_weights_loop0
    apply loop.spec_decr_nat (fun p => n - p.2.val)
      (fun p => p.2.val ≤ n ∧ p.1.val.length = p.2.val)
    · rintro ⟨w, k⟩ ⟨hle, hlen⟩
      dsimp only at hle hlen
      simp only [sumcheck_suffix_weights_loop0.body, F128.ZERO, bind_ok]
      split
      · step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [weights1_post, List.length_append, List.length_singleton, hlen, k1_post]
      · have hk : k.val = n := by scalar_tac
        simp [spec_ok, hlen, hk]
    · dsimp only
      simp [alloc.vec.Vec.with_capacity]
  apply WP.spec_bind hloop0
  intro weights1 hw1_len
  simp only [F128.ONE, bind_ok]
  unfold sumcheck_suffix_weights_loop1
  apply loop.spec_decr_nat (fun p => p.2.2.val)
    (fun p => p.2.2.val ≤ n ∧ p.1.val.length = n ∧
      (p.2.1, p.1.val.drop p.2.2.val) = suffixList ((List.zip y.val x.val).drop p.2.2.val))
  · rintro ⟨w, suf, i⟩ ⟨hle, hwlen, hinv⟩
    dsimp only at hle hwlen hinv
    simp only [sumcheck_suffix_weights_loop1.body]
    split
    · have hi_pos : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have hi1_lt : i1.val < n := by omega
      step as ⟨yi, hyi⟩
      step as ⟨xi, hxi⟩
      apply WP.spec_bind (eq_bit_eq yi xi)
      intro eqw heqw
      apply WP.spec_bind (tower_mul suf eqw)
      intro suf1 hsuf1
      simp only [xor_eq, bind_ok]
      apply WP.spec_bind (tower_mul suf1 (yi + xi))
      intro f4 hf4
      apply WP.spec_bind (sq_eq xi)
      intro f5 hf5
      apply WP.spec_bind (tower_mul suf1 (yi + f5))
      intro f7 hf7
      step*
      refine ⟨by omega, ?_, ?_, by omega⟩
      · simp [index_mut_back_post, hwlen]
      · have hi_succ : i.val = i1.val + 1 := by omega
        have hdrop_zip : (List.zip y.val x.val).drop i1.val =
            (yi, xi) :: (List.zip y.val x.val).drop i.val := by
          have hzlen : i1.val < (List.zip y.val x.val).length := by simp [hylen, hxlen, hi1_lt]
          rw [List.drop_eq_getElem_cons hzlen, hi_succ, List.getElem_zip, hyi, hxi]
        have hdrop_set : (w.val.set i1.val (f4, f7)).drop i1.val =
            (f4, f7) :: w.val.drop i.val := by
          have hset_len : i1.val < (w.val.set i1.val (f4, f7)).length := by
            simp only [List.length_set, hwlen]; exact hi1_lt
          rw [List.drop_eq_getElem_cons hset_len, List.getElem_set_self (by omega),
            List.drop_set_of_lt (by omega), hi_succ]
        rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, hdrop_set, hdrop_zip, suffixList]
        have htail := hinv
        rcases hsf : suffixList ((List.zip y.val x.val).drop i.val) with ⟨u, ws⟩
        rw [hsf] at htail
        obtain ⟨rfl, hws⟩ := Prod.mk.inj htail
        rw [← hws, hf4, hf7, hf5, hsuf1, heqw]
    · have hi0 : i.val = 0 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [hi0, List.drop_zero, List.drop_zero, hzip, suffixList_flatten] at hinv
      exact ⟨congrArg Prod.fst hinv, congrArg Prod.snd hinv⟩
  · dsimp only
    have hnx : (Slice.len x).val = n := hxlen
    refine ⟨by omega, hw1_len, ?_⟩
    rw [hnx, List.drop_of_length_le (by rw [hw1_len]),
      List.drop_of_length_le (by simp [hylen, hxlen]), suffixList]

/-! ### `frob_inv_direct`, `frobenius_sq_weights`, and `replay_frobenius_target` -/

theorem frob_inv_direct_eq (v : F128) (k : Usize) :
    frob_inv_direct v k ⦃ w => w = (Frobenius.phi k.val).symm v ⦄ := by
  unfold frob_inv_direct
  step as ⟨i, hi⟩
  have hi_val : i.val = k.val % 128 := by
    rw [hi, UScalar.val_and]
    change k.val &&& (2 ^ 7 - 1) = k.val % 128
    exact Nat.and_two_pow_sub_one_eq_mod k.val 7
  step as ⟨i1, hi1⟩
  step as ⟨steps, hsteps⟩
  have hsteps_val : steps.val = (128 - k.val % 128) % 128 := by
    rw [hsteps, UScalar.val_and, hi1, hi_val]
    change (128 - k.val % 128) &&& (2 ^ 7 - 1) = (128 - k.val % 128) % 128
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  unfold frob_inv_direct_loop
  apply loop.spec_decr_nat (fun p => steps.val - p.2.val)
    (fun p => p.2.val ≤ steps.val ∧ p.1 = v ^ (2 ^ p.2.val))
  · rintro ⟨x, idx⟩ ⟨hle, hx⟩
    dsimp only at hle hx
    simp only [frob_inv_direct_loop.body]
    split
    · apply WP.spec_bind (sq_eq x)
      intro x1 hx1
      step as ⟨idx1, hidx1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hx1, hx, hidx1, ← pow_mul, ← pow_succ]
    · have hlast : idx.val = steps.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [hx, hlast, hsteps_val, ← Ironwood.Inner.inverse_frobenius]
  · dsimp only
    simp

private def sqWeightsList : (k : ℕ) → Messages F128 k → F128 × List F128
  | 0, _ => (1, [])
  | k + 1, (r, rs) =>
    let (b, bs) := sqWeightsList k rs
    (b * (Frobenius.phi (Frobenius.width k - 1)).symm r, b :: bs)

private theorem sqWeightsList_eq :
    ∀ (k : ℕ) (rs : Messages F128 k),
      sqWeightsList k rs = ((Switch.weights k rs).1, Driver.flatten k (Switch.weights k rs).2)
  | 0, _ => rfl
  | k + 1, (r, rs) => by
    dsimp only [sqWeightsList, Switch.weights, Driver.flatten]
    rw [sqWeightsList_eq k rs]

private def sqTailList : ℕ → List F128 → F128 × List F128
  | _, [] => (1, [])
  | m, r :: rs =>
    let (b, bs) := sqTailList (m - 1) rs
    (b * (Frobenius.phi (Frobenius.width m - 1)).symm r, b :: bs)

private theorem sqTailList_flatten :
    ∀ (k : ℕ) (rs : Messages F128 (k + 1)),
      sqTailList k (Driver.flatten (k + 1) rs) = sqWeightsList (k + 1) rs
  | 0, (r, ()) => rfl
  | k + 1, (r, (r', rs)) => by
    change (let (b, bs) := sqTailList k (Driver.flatten (k + 1) (r', rs))
      (b * (Frobenius.phi (Frobenius.width (k + 1) - 1)).symm r, b :: bs)) =
      sqWeightsList (k + 2) (r, (r', rs))
    rw [sqTailList_flatten k (r', rs)]
    rfl

theorem frobenius_sq_weights_eq (rs : Messages F128 7) (rho : Aeneas.Std.Array F128 7#usize)
    (hrho : rho.val = Driver.flatten 7 rs) :
    frobenius_sq_weights rho ⦃ b => b.val = Driver.flatten 7 (Switch.weights 7 rs).2 ⦄ := by
  unfold frobenius_sq_weights
  simp only [F128.ZERO, F128.ONE, bind_ok]
  step as ⟨a0, ha0⟩
  unfold frobenius_sq_weights_loop
  apply loop.spec_decr_nat (fun p => p.2.val)
    (fun p => p.2.val ≤ 6 ∧
      p.1.val.drop p.2.val = (sqTailList (6 - p.2.val) (rho.val.drop p.2.val)).2)
  · rintro ⟨b, i⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv
    simp only [frobenius_sq_weights_loop.body]
    split
    · have hi_pos : 0 < i.val := by scalar_tac
      have hi_sh : i.val < UScalarTy.Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> (change i.val < System.Platform.numBits; omega)
      step as ⟨s_i, hs_i⟩
      have hsi_width : s_i.val = Frobenius.width (6 - i.val) ∧ 1 ≤ s_i.val := by
        rw [hs_i]
        have iv_range : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
        rcases iv_range with h | h | h | h | h | h <;> rw [h] <;> decide
      step as ⟨bi, hbi⟩
      step as ⟨ri, hri⟩
      step as ⟨i1, hi1⟩
      apply WP.spec_bind (frob_inv_direct_eq ri i1)
      intro finv hfinv
      apply WP.spec_bind (tower_mul bi finv)
      intro f3 hf3
      step as ⟨i2, hi2⟩
      step as ⟨a, ha⟩
      refine ⟨by omega, ?_, by omega⟩
      have hi_succ : i.val = i2.val + 1 := by omega
      have hrho_len : rho.val.length = 7 := rho.property
      have hb_len : b.val.length = 7 := b.property
      have hdrop_rho : rho.val.drop i.val = ri :: rho.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), hri]
      have hdrop_b : b.val.drop i.val = bi :: b.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), hbi]
      have hsub : 6 - i2.val - 1 = 6 - i.val := by omega
      have hdrop_rho2 : rho.val.drop i2.val = rho.val[i2.val]'(by omega) :: rho.val.drop i.val := by
        rw [List.drop_eq_getElem_cons (by omega), hi_succ]
      have hdrop_set : (b.val.set i2.val f3).drop i2.val = f3 :: b.val.drop i.val := by
        have hslen : i2.val < (b.val.set i2.val f3).length := by
          simp only [List.length_set, hb_len]; omega
        rw [List.drop_eq_getElem_cons hslen, List.getElem_set_self (by omega),
          List.drop_set_of_lt (by omega), hi_succ]
      rw [ha, Array.set_val_eq, hdrop_set, hdrop_rho2, sqTailList, hsub]
      rw [hdrop_rho, sqTailList] at hinv ⊢
      rcases hsq : sqTailList (6 - i.val - 1) (rho.val.drop (i.val + 1)) with ⟨prev, prevs⟩
      rw [hsq] at hinv
      dsimp only at hinv ⊢
      have hbi_eq : bi = prev := (List.cons.inj (hdrop_b.symm.trans hinv)).1
      rw [hinv, hf3, hbi_eq, hfinv, hi1, hsi_width.1]
    · have hi0 : i.val = 0 := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [hi0, List.drop_zero, List.drop_zero, show 6 - 0 = 6 by rfl, hrho,
        sqTailList_flatten 6 rs, sqWeightsList_eq] at hinv
      exact hinv
  · dsimp only
    refine ⟨by decide, ?_⟩
    have hdrop_a0 : a0.val.drop 6 = [1] := by
      rw [ha0, Array.set_val_eq]
      rfl
    have hrho_len : rho.val.length = 7 := rho.property
    have hdrop_rho6 : rho.val.drop 6 = [rho.val[6]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
    rw [show (6#usize).val = 6 by rfl, hdrop_a0, hdrop_rho6]
    rfl

private def termsList : List F128 → List F128 → List F128 → F128
  | r :: rs, b :: bs, m :: ms => r * m + b * m ^ 2 + termsList rs bs ms
  | _, _, _ => 0

private theorem termsList_flatten :
    ∀ (k : ℕ) (rs bs ms : Messages F128 k),
      termsList (Driver.flatten k rs) (Driver.flatten k bs) (Driver.flatten k ms) = Switch.terms k rs bs ms
  | 0, _, _, _ => rfl
  | k + 1, (r, rs), (b, bs), (m, ms) => by
    dsimp only [Driver.flatten, termsList, Switch.terms]
    rw [termsList_flatten k rs bs ms]

theorem replay_frobenius_target_eq (v_bit : F128) (rs ms : Messages F128 7)
    (rho t_msgs : Aeneas.Std.Array F128 7#usize)
    (hrho : rho.val = Driver.flatten 7 rs) (hmsgs : t_msgs.val = Driver.flatten 7 ms) :
    replay_frobenius_target v_bit rho t_msgs ⦃ res =>
      res.1 = Switch.target 7 rs ms v_bit ∧
      res.2.val = Driver.flatten 7 (Switch.weights 7 rs).2 ⦄ := by
  unfold replay_frobenius_target
  apply WP.spec_bind (frobenius_sq_weights_eq rs rho hrho)
  intro b hb
  have hrho_len : rho.val.length = 7 := rho.property
  have hb_len : b.val.length = 7 := b.property
  have hmsgs_len : t_msgs.val.length = 7 := t_msgs.property
  have hloop : replay_frobenius_target_loop rho t_msgs b v_bit 0#usize ⦃ out =>
      out = v_bit + termsList rho.val b.val t_msgs.val ⦄ := by
    unfold replay_frobenius_target_loop
    apply loop.spec_decr_nat (fun p => 7 - p.2.val)
      (fun p => p.2.val ≤ 7 ∧
        p.1 + termsList (rho.val.drop p.2.val) (b.val.drop p.2.val) (t_msgs.val.drop p.2.val) =
          v_bit + termsList rho.val b.val t_msgs.val)
    · rintro ⟨out, i⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv
      simp only [replay_frobenius_target_loop.body]
      split
      · have hi : i.val < 7 := by scalar_tac
        step as ⟨ri, hri⟩
        step as ⟨mi, hmi⟩
        apply WP.spec_bind (tower_mul ri mi)
        intro f2 hf2
        simp only [xor_eq, bind_ok]
        step as ⟨bi, hbi⟩
        apply WP.spec_bind (sq_eq mi)
        intro f5 hf5
        apply WP.spec_bind (tower_mul bi f5)
        intro f6 hf6
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hdr : rho.val.drop i.val = ri :: rho.val.drop i1.val := by
          rw [List.drop_eq_getElem_cons (by omega), hri, hi1]
        have hdb : b.val.drop i.val = bi :: b.val.drop i1.val := by
          rw [List.drop_eq_getElem_cons (by omega), hbi, hi1]
        have hdm : t_msgs.val.drop i.val = mi :: t_msgs.val.drop i1.val := by
          rw [List.drop_eq_getElem_cons (by omega), hmi, hi1]
        rw [hdr, hdb, hdm, termsList] at hinv
        rw [hf2, hf6, hf5, ← hinv]
        ring
      · have hi7 : i.val = 7 := by scalar_tac
        apply (WP.spec_ok _).mpr
        rw [hi7, List.drop_of_length_le (by omega), List.drop_of_length_le (by omega),
          List.drop_of_length_le (by omega)] at hinv
        have hnil : termsList [] [] [] = 0 := rfl
        rw [hnil, add_zero] at hinv
        exact hinv
    · dsimp only
      exact ⟨by decide, rfl⟩
  apply WP.spec_bind hloop
  intro out hout
  apply (WP.spec_ok _).mpr
  refine ⟨?_, hb⟩
  rw [hout, hrho, hb, hmsgs, termsList_flatten, Switch.target]

/-! ### `replay_inner_algebraic` and `composition::bridge::expand` -/

structure MatchesCts (c : Composition.Pads) (cts : InnerCts) : Prop where
  skip : cts.skip.val = List.ofFn c.skip
  rounds : cts.sumcheck.val.map pairOf = Driver.flatten 21 c.rounds
  a : cts.m_a = c.a
  b : cts.m_b = c.b
  frob : cts.frob.val = Driver.flatten 7 c.frob

theorem matches_cts_of_frame {f : Verifier.Recovery.Frame} {a : InnerProof} {v : Responses}
    (h : EntryCodec.Matches f a v) : MatchesCts (Tagged.pads f) a.cts := by
  refine ⟨h.skip, ?_, h.left, h.right, ?_⟩
  · rw [h.rounds, List.map_ofFn]
    exact (flatten_messages 21 _).symm
  · rw [h.frobenius]
    exact (flatten_messages 7 _).symm

private theorem flatten_sc_coins (t : InnerTape) :
    ∀ (n : ℕ) (x : InnerTape.State n) (m : SC.Coins F128 n),
      Driver.flatten n (t.sc n x m) =
        List.ofFn fun i : Fin n => (x.y i, (t.step (n - 1 - i.val) (x.y i)).val)
  | 0, _, _ => rfl
  | n + 1, x, (u, ms) => by
    have hstep : t.sc (n + 1) x (u, ms) =
        ((x.y 0, (t.step n (x.y 0)).val),
          t.sc n (Sumcheck.advance (x, u) (t.step n (x.y 0))) ms) := rfl
    rw [hstep]
    dsimp only [Driver.flatten]
    rw [flatten_sc_coins t n _ ms, List.ofFn_succ]
    apply congrArg ((x.y 0, (t.step n (x.y 0)).val) :: ·)
    apply congrArg List.ofFn
    funext j
    have hy : (Sumcheck.advance (x, u) (t.step n (x.y 0))).y j = x.y j.succ := rfl
    rw [hy]
    have hsub : n - 1 - j.val = n - (j.val + 1) := by omega
    dsimp only [Fin.val_succ]
    rw [Nat.add_sub_cancel, hsub]

private def dotList : List (F128 × F128) → List (F128 × F128) → F128
  | (a, b) :: ws, (u, v) :: ms => a * u + b * v + dotList ws ms
  | _, _ => 0

private theorem dotList_flatten :
    ∀ (n : ℕ) (ws ms : SC.Coins F128 n),
      dotList (Driver.flatten n ws) (Driver.flatten n ms) = SC.dot n ws ms
  | 0, _, _ => rfl
  | n + 1, ((a, b), ws), ((u, v), ms) => by
    dsimp only [Driver.flatten, dotList, SC.dot]
    rw [dotList_flatten n ws ms]

structure AlgebraicMatches (port_log : Usize) (t : InnerTape) (z : Composition.Plan)
    (ir : epoch_joinsplit.inner.replay.InnerReplay) : Prop where
  lane_weights : ir.func.lane_weights.val =
    List.ofFn (fun k : Fin 64 => (Lagrange.basis univ gf128Grid.lane k).eval z.coins.z)
  pkt_point : ir.func.pkt_point.val =
    List.ofFn fun i : Fin 21 => (t.step (20 - i.val) (initialPoint t.high i)).val
  port_point : ir.func.port_point.val = (List.ofFn (initialPoint t.high)).take port_log.val
  beta : ir.func.beta = z.coins.mix 0
  gamma : ir.func.gamma = Inner.lambda z.coins
  delta : ir.func.delta = z.coins.mix 2
  target : ir.target = Opening.target z
  skip_weights : ir.skip_weights.val = List.ofFn (gf128Grid.beta z.coins.z)
  round_weights : ir.round_weights.val = Driver.flatten 21 (SC.suffix 21 z.coins.sc).2
  square_weights : ir.square_weights.val = Driver.flatten 7 (Switch.weights 7 z.coins.rho).2

theorem replay_inner_algebraic_eq (I : Composition.Circuit)
    (port_log : Usize) (hport : port_log.val ≤ 21)
    {chals : InnerChals} {t : InnerTape} {out : Security.Digest}
    (hrep : InnerReplay.Represents chals t out)
    {c : Composition.Pads} {msgs : InnerCts} (hcts : MatchesCts c msgs) :
    replay_inner_algebraic port_log chals msgs ⦃ ir =>
      AlgebraicMatches port_log t (t.plan I c) ir ⦄ := by
  let z := t.plan I c
  have hz_skip : chals.z_skip = z.coins.z := hrep.skip
  have hoff : offGrid chals.z_skip := hz_skip ▸ t.skip.property
  have hmix0 : chals.beta = z.coins.mix 0 := by
    have := congrArg (fun l => l[0]?) hrep.mix; simpa [z, InnerTape.plan] using this.symm
  have hmix1 : chals.gamma = z.coins.mix 1 := by
    have := congrArg (fun l => l[1]?) hrep.mix; simpa [z, InnerTape.plan] using this.symm
  have hmix2 : chals.delta = z.coins.mix 2 := by
    have := congrArg (fun l => l[2]?) hrep.mix; simpa [z, InnerTape.plan] using this.symm
  have hrho : chals.rho.val = Driver.flatten 7 z.coins.rho := by
    rw [hrep.frob]
    rfl
  have hflat_sc : Driver.flatten 21 z.coins.sc =
      List.ofFn fun i : Fin 21 => (initialPoint t.high i, (t.step (20 - i.val) (initialPoint t.high i)).val) :=
    flatten_sc_coins t 21 (t.start c) c.rounds
  unfold replay_inner_algebraic
  apply WP.spec_bind (coset63_weights_and_lanes_eq chals.z_skip hoff)
  rintro ⟨skip_w, lane_w⟩ ⟨hskip_w, hlane_w⟩
  dsimp only at hskip_w hlane_w ⊢
  rw [hz_skip] at hskip_w hlane_w
  have hy_init := full_packet_initial (alloc.vec.Vec.deref chals.y_outer)
    (Entry.high.symm t.high) (by simpa [alloc.vec.Vec.deref] using hrep.outer)
  rw [Equiv.apply_symm_apply] at hy_init
  apply WP.spec_bind hy_init
  intro y_pkt hy_pkt
  have hy_fst : (alloc.vec.Vec.deref y_pkt).val = (Driver.flatten 21 z.coins.sc).map Prod.fst := by
    simp [alloc.vec.Vec.deref, hy_pkt, hflat_sc]
  have hx_snd : (alloc.vec.Vec.deref chals.x_sum).val = (Driver.flatten 21 z.coins.sc).map Prod.snd := by
    simp [alloc.vec.Vec.deref, hrep.rounds, hflat_sc]
  have hsc_w := sumcheck_suffix_weights_eq z.coins.sc _ _ hy_fst hx_snd
  step with hsc_w as ⟨e_m, round_w, hem, hround_w⟩
  clear hsc_w
  have hrw_len : round_w.val.length = 21 := by rw [hround_w, flatten_length]
  have hsc_len : msgs.sumcheck.val.length = 21 := by
    have := congrArg List.length hcts.rounds
    simpa [flatten_length] using this
  have hlen_eq : alloc.vec.Vec.len round_w = alloc.vec.Vec.len msgs.sumcheck :=
    UScalar.eq_of_val_eq (hrw_len.trans hsc_len.symm)
  rw [hlen_eq]
  simp only [massert, ↓reduceIte, bind_ok]
  apply WP.spec_bind Native.empty
  intro sum0 hsum0
  apply WP.spec_bind (Native.skip_claim gf128Grid z.coins c.skip skip_w msgs.skip hskip_w hcts.skip)
  intro fskip hfskip
  apply WP.spec_bind (Native.mac hsum0 e_m fskip)
  intro sum1 hsum1
  rw [zero_add] at hsum1
  have hdot_loop : replay_inner_algebraic_loop msgs.sumcheck round_w sum1 0#usize ⦃ sum2 =>
      Native.Represents sum2 (e_m * fskip + SC.dot 21 (SC.suffix 21 z.coins.sc).2 c.rounds) ⦄ := by
    unfold replay_inner_algebraic_loop
    apply loop.spec_decr_nat (fun p => 21 - p.2.val)
      (fun p => p.2.val ≤ 21 ∧ ∃ accVal, Native.Represents p.1 accVal ∧
        accVal + dotList (round_w.val.drop p.2.val) ((msgs.sumcheck.val.map pairOf).drop p.2.val) =
          e_m * fskip + dotList round_w.val (msgs.sumcheck.val.map pairOf))
    · rintro ⟨acc, i⟩ ⟨hle, accVal, hacc, hinv⟩
      dsimp only at hle hacc hinv
      simp only [replay_inner_algebraic_loop.body]
      split
      · have hi : i.val < 21 := by scalar_tac
        step as ⟨w1, w2, hwp⟩
        step as ⟨rp, hrp⟩
        apply WP.spec_bind (Native.mac hacc w1 rp.g1)
        intro acc1 hacc1
        apply WP.spec_bind (Native.mac hacc1 w2 rp.g2)
        intro acc2 hacc2
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ⟨accVal + w1 * rp.g1 + w2 * rp.g2, hacc2, ?_⟩, by scalar_tac⟩
        have hdw : round_w.val.drop i.val = (w1, w2) :: round_w.val.drop i2.val := by
          rw [List.drop_eq_getElem_cons (by omega), hwp, hi2]
        have hdm : (msgs.sumcheck.val.map pairOf).drop i.val =
            (rp.g1, rp.g2) :: (msgs.sumcheck.val.map pairOf).drop i2.val := by
          rw [List.drop_eq_getElem_cons (by simp [hsc_len, hi]), List.getElem_map, hrp, pairOf, hi2]
        rw [hdw, hdm, dotList] at hinv
        rw [← hinv]
        ring
      · have hi21 : i.val = 21 := by scalar_tac
        apply (WP.spec_ok _).mpr
        rw [hi21, List.drop_of_length_le (by omega),
          List.drop_of_length_le (by simp [hsc_len])] at hinv
        have hnil : dotList [] [] = 0 := rfl
        rw [hnil, add_zero, hround_w, hcts.rounds, dotList_flatten] at hinv
        rwa [hinv] at hacc
    · dsimp only
      exact ⟨by decide, e_m * fskip, hsum1, rfl⟩
  apply WP.spec_bind hdot_loop
  intro sum2 hsum2
  apply WP.spec_bind (Native.finish hsum2)
  intro f1 hf1
  apply WP.spec_bind (bit_target_eq msgs.m_a msgs.m_b f1 e_m chals.beta chals.gamma)
  intro v_bit hv_bit
  apply WP.spec_bind (copy_f128_slice_eq (alloc.vec.Vec.deref chals.x_sum))
  intro v_pkt hv_pkt
  have hypkt_len : port_log.val ≤ y_pkt.length := by
    change port_log.val ≤ y_pkt.val.length
    rw [hy_pkt, List.length_ofFn]
    exact hport
  apply WP.spec_bind (alloc.vec.Vec.index_RangeTo_spec y_pkt { «end» := port_log } hypkt_len)
  rintro s4 ⟨hs4_val, _⟩
  apply WP.spec_bind (copy_f128_slice_eq s4)
  intro v_port hv_port
  apply WP.spec_bind (tower_mul chals.gamma e_m)
  intro f2 hf2
  apply WP.spec_bind (replay_frobenius_target_eq v_bit z.coins.rho c.frob chals.rho msgs.frob
    hrho hcts.frob)
  rintro ⟨target, sq_w⟩ ⟨htarget, hsq_w⟩
  dsimp only at htarget hsq_w ⊢
  apply (WP.spec_ok _).mpr
  refine ⟨hlane_w, ?_, ?_, hmix0, ?_, hmix2, ?_, hskip_w, hround_w, hsq_w⟩
  · simpa [alloc.vec.Vec.deref, hrep.rounds] using hv_pkt
  · rw [hv_port, hs4_val, hy_pkt]
    simp [List.slice]
  · rw [hf2, hmix1, hem, Inner.lambda]
  · rw [htarget, hv_bit, hcts.a, hcts.b, hmix0, hmix1, hf1, hem, hfskip,
      Opening.target, Inner.score, SC.replay]
    rfl

structure ExpansionMatches (port_log : Usize) (t : InnerTape) (z : Composition.Plan)
    (exp : Expansion) : Prop where
  lane_weights : exp.func.lane_weights.val =
    List.ofFn (fun k : Fin 64 => (Lagrange.basis univ gf128Grid.lane k).eval z.coins.z)
  pkt_point : exp.func.pkt_point.val =
    List.ofFn fun i : Fin 21 => (t.step (20 - i.val) (initialPoint t.high i)).val
  port_point : exp.func.port_point.val = (List.ofFn (initialPoint t.high)).take port_log.val
  beta : exp.func.beta = z.coins.mix 0
  gamma : exp.func.gamma = Inner.lambda z.coins
  delta : exp.func.delta = z.coins.mix 2
  rho : exp.rho.val = Driver.flatten 7 z.coins.rho
  lambda : exp.lambda = Inner.lambda z.coins
  roots : exp.roots.val =
    (Driver.flatten 7 (Switch.weights 7 z.coins.rho).2).map (fun b => (Frobenius.phi 1).symm b)
  target : exp.target = Opening.target z
  l_skip : exp.l_skip.val =
    List.ofFn (fun i : Fin 63 => Inner.lambda z.coins * gf128Grid.beta z.coins.z i)
  l_sumcheck : exp.l_sumcheck.val =
    (Driver.flatten 21 (SC.suffix 21 z.coins.sc).2).map (fun p => (z.coins.mix 1 * p.1, z.coins.mix 1 * p.2))
  l_a : exp.l_a = 1 + Inner.lambda z.coins * z.cipher.b
  l_b : exp.l_b = z.coins.mix 0 + Inner.lambda z.coins * z.cipher.a

theorem bridge_expand_eq (I : Composition.Circuit)
    (port_log : Usize) (hport : port_log.val ≤ 21)
    {chals : InnerChals} {t : InnerTape} {out : Security.Digest}
    (hrep : InnerReplay.Represents chals t out)
    {c : Composition.Pads} {cts : InnerCts} (hcts : MatchesCts c cts) :
    composition.bridge.expand port_log chals cts ⦃ exp =>
      ExpansionMatches port_log t (t.plan I c) exp ⦄ := by
  let z := t.plan I c
  have hmix0 : chals.beta = z.coins.mix 0 := by
    have := congrArg (fun l => l[0]?) hrep.mix; simpa [z, InnerTape.plan] using this.symm
  have hmix1 : chals.gamma = z.coins.mix 1 := by
    have := congrArg (fun l => l[1]?) hrep.mix; simpa [z, InnerTape.plan] using this.symm
  unfold composition.bridge.expand
  apply WP.spec_bind (replay_inner_algebraic_eq I port_log hport hrep hcts)
  intro ir hir
  simp only [F128.ZERO, bind_ok]
  have hloop0 : expand_loop0 ir.skip_weights ir.func.gamma (Array.repeat 63#usize 0) 0#usize ⦃ ls =>
      ls.val = List.ofFn (fun i : Fin 63 => Inner.lambda z.coins * gf128Grid.beta z.coins.z i) ⦄ := by
    unfold expand_loop0
    apply loop.spec_decr_nat (fun p => 63 - p.2.val)
      (fun p => p.2.val ≤ 63 ∧ ∀ j : Fin 63, j.val < p.2.val →
        p.1.val[j.val]? = some (Inner.lambda z.coins * gf128Grid.beta z.coins.z j))
    · rintro ⟨arr, i⟩ ⟨hle, hdone⟩
      dsimp only at hle hdone
      simp only [expand_loop0.body]
      apply WP.spec_bind skip_lanes_eq
      rintro _ rfl
      step as ⟨lim, hlim⟩
      split
      · have hi : i.val < 63 := by scalar_tac
        step as ⟨f, hf⟩
        have hf_eq : f = gf128Grid.beta z.coins.z ⟨i.val, hi⟩ := by
          have h1 : (List.ofFn (gf128Grid.beta z.coins.z))[i.val]? = some f := by
            rw [← hir.skip_weights, List.getElem?_eq_getElem (by scalar_tac), hf]
          rw [List.getElem?_ofFn, dite_eq_left hi] at h1
          exact Option.some.inj h1.symm
        apply WP.spec_bind (tower_mul ir.func.gamma f)
        intro f1 hf1
        step as ⟨a, ha⟩
        step as ⟨i3, hi3⟩
        refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
        rw [hi3] at hj
        rw [ha, Array.set_val_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [List.getElem?_set_ne (by omega)]
          exact hdone j hlt
        · have hj_eq : j = ⟨i.val, hi⟩ := Fin.ext heq
          subst hj_eq
          rw [List.getElem?_set_self (by scalar_tac), hf1, hir.gamma, hf_eq]
      · have hi63 : i.val = 63 := by scalar_tac
        apply (WP.spec_ok _).mpr
        apply List.ext_getElem
        · rw [arr.property, List.length_ofFn]; rfl
        · intro j hj1 hj2
          rw [List.length_ofFn] at hj2
          rw [List.getElem_ofFn]
          have h := hdone ⟨j, hj2⟩ (by omega)
          rw [List.getElem?_eq_getElem hj1] at h
          exact Option.some.inj h
    · dsimp only
      exact ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  apply WP.spec_bind hloop0
  intro l_skip1 hl_skip1
  have hrw_len : ir.round_weights.val.length = 21 := by
    rw [hir.round_weights, flatten_length]
  have hloop1 : expand_loop1 chals ir.round_weights
      (alloc.vec.Vec.with_capacity (F128 × F128) (alloc.vec.Vec.len ir.round_weights)) 0#usize ⦃ res =>
      res.1 = chals ∧ res.2.val =
        ir.round_weights.val.map (fun p => (z.coins.mix 1 * p.1, z.coins.mix 1 * p.2)) ⦄ := by
    unfold expand_loop1
    apply loop.spec_decr_nat (fun p => 21 - p.2.val)
      (fun p => p.2.val ≤ 21 ∧ p.1.val =
        (ir.round_weights.val.take p.2.val).map (fun q => (z.coins.mix 1 * q.1, z.coins.mix 1 * q.2)))
    · rintro ⟨vec, i⟩ ⟨hle, hvec⟩
      dsimp only at hle hvec
      simp only [expand_loop1.body]
      split
      · have hi : i.val < 21 := by scalar_tac
        step as ⟨w1, w2, hwp⟩
        apply WP.spec_bind (tower_mul chals.gamma w1)
        intro f hf
        apply WP.spec_bind (tower_mul chals.gamma w2)
        intro f1 hf1
        have hlen_vec : vec.val.length = i.val := by
          rw [hvec, List.length_map, List.length_take, hrw_len, min_eq_left hle]
        step as ⟨l_sumcheck1, hl_sumcheck1⟩
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hl_sumcheck1, hvec, hi2,
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
          ← hwp, hf, hf1, hmix1]
      · have hi21 : i.val = 21 := by scalar_tac
        apply (WP.spec_ok _).mpr
        rw [hi21, List.take_of_length_le (by omega)] at hvec
        exact ⟨rfl, hvec⟩
    · dsimp only
      simp [alloc.vec.Vec.with_capacity]
  apply WP.spec_bind hloop1
  rintro ⟨chals1, l_sc1⟩ ⟨rfl, hl_sc1⟩
  dsimp only at hl_sc1 ⊢
  apply WP.spec_bind (tower_mul ir.func.gamma cts.m_b)
  intro f1 hf1
  simp only [F128.ONE, xor_eq, bind_ok]
  apply WP.spec_bind (tower_mul ir.func.gamma cts.m_a)
  intro f3 hf3
  have hsq_len : ir.square_weights.val.length = 7 := ir.square_weights.property
  have hloop2 : expand_loop2 ir.square_weights (Array.repeat 7#usize 0) 0#usize ⦃ rts =>
      rts.val = ir.square_weights.val.map (fun b => (Frobenius.phi 1).symm b) ⦄ := by
    unfold expand_loop2
    apply loop.spec_decr_nat (fun p => 7 - p.2.val)
      (fun p => p.2.val ≤ 7 ∧ ∀ j : Fin 7, j.val < p.2.val →
        p.1.val[j.val]? = (ir.square_weights.val[j.val]?).map (fun b => (Frobenius.phi 1).symm b))
    · rintro ⟨arr, i⟩ ⟨hle, hdone⟩
      dsimp only at hle hdone
      simp only [expand_loop2.body, FROB_ROUNDS]
      split
      · have hi : i.val < 7 := by scalar_tac
        step as ⟨f, hf⟩
        apply WP.spec_bind (frob_inv_direct_eq f 1#usize)
        intro f1' hf1'
        step as ⟨a, ha⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
        rw [hi1] at hj
        rw [ha, Array.set_val_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [List.getElem?_set_ne (by omega)]
          exact hdone j hlt
        · have hj_eq : j = ⟨i.val, hi⟩ := Fin.ext heq
          subst hj_eq
          dsimp only
          rw [List.getElem?_set_self (by scalar_tac),
            List.getElem?_eq_getElem (by omega), ← hf, Option.map_some, hf1']
          rfl
      · have hi7 : i.val = 7 := by scalar_tac
        apply (WP.spec_ok _).mpr
        apply List.ext_getElem
        · simp [arr.property, hsq_len]
        · intro j hj1 hj2
          have hj7 : j < 7 := by simpa [arr.property] using hj1
          have h := hdone ⟨j, hj7⟩ (by omega)
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem (by omega), Option.map_some] at h
          simpa using Option.some.inj h
    · dsimp only
      exact ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  apply WP.spec_bind hloop2
  intro roots1 hroots1
  apply (WP.spec_ok _).mpr
  refine ⟨hir.lane_weights, hir.pkt_point, hir.port_point, hir.beta, hir.gamma, hir.delta,
    ?_, hir.gamma, ?_, hir.target, hl_skip1, ?_, ?_, ?_⟩
  · rw [hrep.frob]; rfl
  · rw [hroots1, hir.square_weights]
  · rw [hl_sc1, hir.round_weights]
  · rw [hf1, hir.gamma, hcts.b]; rfl
  · rw [hmix0, hf3, hir.gamma, hcts.a]; rfl

end Ironwood.Verifier.Rust.InnerAlgebraic
