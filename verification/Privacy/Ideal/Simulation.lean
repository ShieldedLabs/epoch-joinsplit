import Privacy.Ideal.Sampling

namespace IdealLeaf
open Drift.Probability Drift.Data Finset
open scoped BigOperators Classical

namespace SimAlgo

variable {O : Oracles}

theorem ofPAlgo_bind {α β : Type} (p : PAlgo O α) (f : α → PAlgo O β) :
    ofPAlgo (p >>= f) = (ofPAlgo p >>= fun a => ofPAlgo (f a)) := by
  induction p with
  | pure _ => rfl
  | query i x _ ih => exact congrArg (SimAlgo.query i x) (funext ih)
  | sample d _ ih => exact congrArg (SimAlgo.sample d) (funext ih)

end SimAlgo

namespace Log

variable {O : Oracles}
/-- Logs `ℓ₁` and `ℓ₂` agree on every oracle key outside `B`. -/
def AgreeOutside (B : Finset (Oracles.Key O)) (ℓ₁ ℓ₂ : Log O) : Prop :=
  ∀ (i : O.Idx) (x : O.In i), (⟨i, x⟩ : Oracles.Key O) ∉ B →
    lookup ℓ₁ i x = lookup ℓ₂ i x

theorem keysOf_snoc (ℓ : Log O) (i : O.Idx) (x : O.In i) (y : O.Out i) :
    keysOf (snoc ℓ i x y) = insert ⟨i, x⟩ (keysOf ℓ) := by
  ext k
  simp [keysOf, snoc, entryKey]

theorem agreeOutside_snoc {B : Finset (Oracles.Key O)} {ℓ₁ ℓ₂ : Log O}
    (hagree : AgreeOutside B ℓ₁ ℓ₂)
    {i : O.Idx} {x : O.In i} (hx : (⟨i, x⟩ : Oracles.Key O) ∉ B)
    (hfresh₂ : lookup ℓ₂ i x = none) (y : O.Out i) :
    AgreeOutside B (snoc ℓ₁ i x y) (snoc ℓ₂ i x y) := by
  intro j k hjk
  by_cases heq : (⟨i, x⟩ : Oracles.Key O) = ⟨j, k⟩
  · cases heq
    have hfresh₁ : lookup ℓ₁ i x = none := (hagree i x hx).trans hfresh₂
    rw [lookup_snoc_of_none y hfresh₁, lookup_snoc_of_none y hfresh₂]
  · rw [lookup_snoc_ne heq, lookup_snoc_ne heq]
    exact hagree j k hjk
end Log

noncomputable section

namespace evalSimMean

variable {O : Oracles} {α β : Type}
theorem const (s : SimAlgo O α) (ℓ : Log O) (c : ℝ) :
    evalSimMean s ℓ (fun _ _ => c) = c := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalSimMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_const]
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_const]
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem mono (s : SimAlgo O α) (ℓ : Log O) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, f ℓ' a ≤ g ℓ' a) :
    evalSimMean s ℓ f ≤ evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure a => exact h ℓ a
  | sample d _ ih => exact d.mean_mono fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_mono fun y _ => ih y _
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem bind_eq (s : SimAlgo O α) (q : α → SimAlgo O β) (ℓ : Log O)
    (f : Log O → β → ℝ) :
    evalSimMean (s >>= q) ℓ f = evalSimMean s ℓ (fun ℓ' a => evalSimMean (q a) ℓ' f) := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [Bind.bind, SimAlgo.bind, evalSimMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [Bind.bind, SimAlgo.bind, evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_congr fun y _ => ih y _
  | program i x y _ ih =>
      simp only [Bind.bind, SimAlgo.bind, evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem ofPAlgo_eq (p : PAlgo O α) (ℓ : Log O) (f : Log O → α → ℝ) :
    evalSimMean (SimAlgo.ofPAlgo p) ℓ f = evalMean p ℓ f := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [SimAlgo.ofPAlgo, evalSimMean, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [SimAlgo.ofPAlgo, evalSimMean, evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_congr fun y _ => ih y _

theorem mono_suffix (s : SimAlgo O α) (ℓ : Log O)
    {f g : Log O → α → ℝ} (h : ∀ suf a, f (ℓ ++ suf) a ≤ g (ℓ ++ suf) a) :
    evalSimMean s ℓ f ≤ evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure a => simpa [evalSimMean] using h [] a
  | sample d _ ih =>
      simp only [evalSimMean]
      exact d.mean_mono fun b _ => ih b ℓ h
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ h
      | none =>
          exact (O.dist i x).mean_mono fun y _ => ih y (Log.snoc ℓ i x y) fun suf a => by
            simpa [Log.snoc, List.append_assoc] using h ([Entry.mk i x y] ++ suf) a
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ h
      | none =>
          exact ih (Log.snoc ℓ i x y) fun suf a => by
            simpa [Log.snoc, List.append_assoc] using h ([Entry.mk i x y] ++ suf) a

end evalSimMean

theorem evalSimProb_bind {O : Oracles} {α β : Type} (s : SimAlgo O α) (q : α → SimAlgo O β)
    (ℓ : Log O) (P : Log O → β → Prop) :
    evalSimProb (s >>= q) ℓ P = evalSimMean s ℓ (fun ℓ' a => evalSimProb (q a) ℓ' P) :=
  evalSimMean.bind_eq s q ℓ _

theorem evalSimProb_ofPAlgo {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) :
    evalSimProb (SimAlgo.ofPAlgo p) ℓ P = evalProb p ℓ P :=
  evalSimMean.ofPAlgo_eq p ℓ _

theorem evalSimProb_nonneg {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : 0 ≤ evalSimProb s ℓ P := by
  calc
    (0 : ℝ) = evalSimMean s ℓ (fun _ _ => 0) := (evalSimMean.const s ℓ 0).symm
    _ ≤ _ := evalSimMean.mono s ℓ fun _ _ => by split_ifs <;> norm_num

theorem evalSimProb_le_one {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : evalSimProb s ℓ P ≤ 1 := by
  calc
    evalSimProb s ℓ P ≤ evalSimMean s ℓ (fun _ _ => 1) :=
        evalSimMean.mono s ℓ fun _ _ => by split_ifs <;> norm_num
    _ = 1 := evalSimMean.const s ℓ 1

theorem abs_evalSimProb_sub_le_one {O : Oracles} {α β : Type}
    (s₁ : SimAlgo O α) (s₂ : SimAlgo O β) (ℓ₁ ℓ₂ : Log O)
    (P₁ : Log O → α → Prop) (P₂ : Log O → β → Prop) :
    |evalSimProb s₁ ℓ₁ P₁ - evalSimProb s₂ ℓ₂ P₂| ≤ 1 := by
  have h10 := evalSimProb_nonneg s₁ ℓ₁ P₁
  have h11 := evalSimProb_le_one s₁ ℓ₁ P₁
  have h20 := evalSimProb_nonneg s₂ ℓ₂ P₂
  have h21 := evalSimProb_le_one s₂ ℓ₂ P₂
  rw [abs_le]; constructor <;> linarith

/-- Fubini between a `Draw` and a `SimAlgo` expectation. -/
theorem draw_mean_evalSimMean_comm {O : Oracles} {Ω α : Type}
    (d : Draw Ω) (s : SimAlgo O α) (ℓ : Log O) (f : Ω → Log O → α → ℝ) :
    d.mean (fun u => evalSimMean s ℓ (f u)) =
      evalSimMean s ℓ (fun ℓ' a => d.mean (fun u => f u ℓ' a)) := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d' _ ih =>
      simp only [evalSimMean]
      rw [Draw.mean_comm]
      exact d'.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          rw [Draw.mean_comm]
          exact (O.dist i x).mean_congr fun y _ => ih y _
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih _

theorem totalWork_sub_append {O : Oracles} (work : O.Idx → ℝ) (ℓ₁ suf : Log O) :
    totalWork work (ℓ₁ ++ suf) - totalWork work ℓ₁ = totalWork work suf := by
  rw [totalWork_append]; ring

def hitCount {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O) : ℝ :=
  (ℓ.map (fun e => if Log.entryKey e ∈ B then (1 : ℝ) else 0)).sum

theorem hitCount_append {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ₁ ℓ₂ : Log O) :
    hitCount B (ℓ₁ ++ ℓ₂) = hitCount B ℓ₁ + hitCount B ℓ₂ := by
  simp [hitCount]

theorem hitCount_snoc {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O)
    (i : O.Idx) (x : O.In i) (y : O.Out i) :
    hitCount B (Log.snoc ℓ i x y) =
      hitCount B ℓ + if (⟨i, x⟩ : Oracles.Key O) ∈ B then 1 else 0 := by
  simp only [hitCount, Log.snoc, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, Log.entryKey]
  congr 1

theorem hitCount_nonneg {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O) :
    0 ≤ hitCount B ℓ := by
  induction ℓ with
  | nil => simp [hitCount]
  | cons _ _ ih =>
      simp only [hitCount, List.map_cons, List.sum_cons] at ih ⊢
      split_ifs <;> linarith

theorem not_disjoint_le_hitCount {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O) :
    (if ¬ Disjoint B (Log.keysOf ℓ) then (1 : ℝ) else 0) ≤ hitCount B ℓ := by
  by_cases h : Disjoint B (Log.keysOf ℓ)
  · simp only [h, not_true_eq_false, ↓reduceIte]; exact hitCount_nonneg B ℓ
  · simp only [h, not_false_eq_true, ↓reduceIte]
    rw [Finset.not_disjoint_iff] at h
    rcases h with ⟨k, hkB, hkℓ⟩
    simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hkℓ
    rcases hkℓ with ⟨e₀, he₀, rfl⟩
    induction ℓ with
    | nil => cases he₀
    | cons e rest ih =>
        have hcons : hitCount B (e :: rest) =
            (if Log.entryKey e ∈ B then (1 : ℝ) else 0) + hitCount B rest := by
          simp [hitCount]
        rw [hcons]
        rcases List.mem_cons.mp he₀ with rfl | hrest
        · simp only [hkB, ↓reduceIte]; linarith [hitCount_nonneg B rest]
        · have := ih hrest
          split_ifs <;> linarith

private theorem abs_sub_le_one_of_unit {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |a - b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

private theorem evalSimMean_unit_bounds {O : Oracles} {α : Type}
    (s : SimAlgo O α) (ℓ : Log O) {g : Log O → α → ℝ}
    (hg0 : ∀ ℓ' a, 0 ≤ g ℓ' a) (hg1 : ∀ ℓ' a, g ℓ' a ≤ 1) :
    0 ≤ evalSimMean s ℓ g ∧ evalSimMean s ℓ g ≤ 1 :=
  ⟨(evalSimMean.const s ℓ 0).symm.trans_le (evalSimMean.mono s ℓ fun _ _ => hg0 _ _),
   (evalSimMean.mono s ℓ fun _ _ => hg1 _ _).trans (evalSimMean.const s ℓ 1).le⟩

private theorem one_le_evalSimMean_hitCount_snoc {O : Oracles} {α : Type}
    (k : SimAlgo O α) (B : Finset (Oracles.Key O)) (ℓ : Log O)
    {i : O.Idx} {x : O.In i} (hmem : (⟨i, x⟩ : Oracles.Key O) ∈ B) (y : O.Out i) :
    (1 : ℝ) ≤ evalSimMean k (Log.snoc ℓ i x y) (fun ℓ' _ => hitCount B ℓ' - hitCount B ℓ) :=
  (evalSimMean.const k _ 1).symm.trans_le <|
    evalSimMean.mono_suffix k (Log.snoc ℓ i x y) fun suf _ => by
      rw [hitCount_append, hitCount_snoc]
      simp only [hmem, ↓reduceIte]
      linarith [hitCount_nonneg B suf]

/-- **Master Identical-Until-Bad Coupling Theorem (`SimAlgo`).** -/
private theorem evalSimMean_identical_until_bad {O : Oracles} {α : Type}
    (q : SimAlgo O α) (B : Finset (Oracles.Key O))
    (g : α → ℝ) (hg₁0 : ∀ a, 0 ≤ g a) (hg₁1 : ∀ a, g a ≤ 1)
    {ℓ₁ ℓ₂ : Log O} (hagree : Log.AgreeOutside B ℓ₁ ℓ₂)
    (hdisj : Disjoint B (Log.keysOf ℓ₂)) :
    |evalSimMean q ℓ₁ (fun _ => g) - evalSimMean q ℓ₂ (fun _ => g)| ≤
      evalSimMean q ℓ₂ (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) := by
  induction q generalizing ℓ₁ ℓ₂ with
  | pure a =>
      simp only [evalSimMean, sub_self, abs_zero, le_rfl]
  | sample d _ ih =>
      simp only [evalSimMean]
      rw [← d.mean_sub]
      exact (d.abs_mean_le _).trans (d.mean_mono fun b _ => ih b hagree hdisj)
  | query i x k ih =>
      by_cases hmem : (⟨i, x⟩ : Oracles.Key O) ∈ B
      · have hfresh₂ : Log.lookup ℓ₂ i x = none :=
          (Log.lookup_eq_none_iff_not_mem_keys ℓ₂ i x).mpr (Finset.disjoint_left.mp hdisj hmem)
        have ⟨h1, h2⟩ := evalSimMean_unit_bounds (.query i x k) ℓ₁ (g := fun _ => g) (fun _ => hg₁0) (fun _ => hg₁1)
        have ⟨h3, h4⟩ := evalSimMean_unit_bounds (.query i x k) ℓ₂ (g := fun _ => g) (fun _ => hg₁0) (fun _ => hg₁1)
        have hbound := abs_sub_le_one_of_unit h1 h2 h3 h4
        have hrhs : (1 : ℝ) ≤ evalSimMean (.query i x k) ℓ₂
            (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) := by
          simp only [evalSimMean, hfresh₂]
          exact ((O.dist i x).mean_const 1).symm.trans_le
            ((O.dist i x).mean_mono fun y _ => one_le_evalSimMean_hitCount_snoc (k y) B ℓ₂ hmem y)
        linarith
      · have hlook_eq := hagree i x hmem
        cases hlook₂ : Log.lookup ℓ₂ i x with
        | some y =>
            have hlook₁ : Log.lookup ℓ₁ i x = some y := hlook_eq.trans hlook₂
            simp only [evalSimMean, hlook₁, hlook₂]
            exact ih y hagree hdisj
        | none =>
            have hlook₁ : Log.lookup ℓ₁ i x = none := hlook_eq.trans hlook₂
            have hhit_eq : ∀ y, hitCount B (Log.snoc ℓ₂ i x y) = hitCount B ℓ₂ := fun y => by
              rw [hitCount_snoc]; simp [hmem]
            simp only [evalSimMean, hlook₁, hlook₂]
            rw [← (O.dist i x).mean_sub]
            refine ((O.dist i x).abs_mean_le _).trans ((O.dist i x).mean_mono fun y _ => ?_)
            have hdisj' : Disjoint B (Log.keysOf (Log.snoc ℓ₂ i x y)) := by
              rw [Log.keysOf_snoc]; exact Finset.disjoint_insert_right.mpr ⟨hmem, hdisj⟩
            simpa only [hhit_eq y] using
              ih y (Log.agreeOutside_snoc hagree hmem hlook₂ y) hdisj'
  | program i x y k ih =>
      by_cases hmem : (⟨i, x⟩ : Oracles.Key O) ∈ B
      · have hfresh₂ : Log.lookup ℓ₂ i x = none :=
          (Log.lookup_eq_none_iff_not_mem_keys ℓ₂ i x).mpr (Finset.disjoint_left.mp hdisj hmem)
        have ⟨h1, h2⟩ := evalSimMean_unit_bounds (.program i x y k) ℓ₁ (g := fun _ => g) (fun _ => hg₁0) (fun _ => hg₁1)
        have ⟨h3, h4⟩ := evalSimMean_unit_bounds (.program i x y k) ℓ₂ (g := fun _ => g) (fun _ => hg₁0) (fun _ => hg₁1)
        have hbound := abs_sub_le_one_of_unit h1 h2 h3 h4
        have hrhs : (1 : ℝ) ≤ evalSimMean (.program i x y k) ℓ₂
            (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) := by
          simp only [evalSimMean, hfresh₂]
          exact one_le_evalSimMean_hitCount_snoc k B ℓ₂ hmem y
        linarith
      · have hlook_eq := hagree i x hmem
        cases hlook₂ : Log.lookup ℓ₂ i x with
        | some _ =>
            simp only [evalSimMean, hlook_eq, hlook₂]
            exact ih hagree hdisj
        | none =>
            have hlook₁ : Log.lookup ℓ₁ i x = none := hlook_eq.trans hlook₂
            have hhit_eq : hitCount B (Log.snoc ℓ₂ i x y) = hitCount B ℓ₂ := by
              rw [hitCount_snoc]; simp [hmem]
            simp only [evalSimMean, hlook₁, hlook₂]
            have hdisj' : Disjoint B (Log.keysOf (Log.snoc ℓ₂ i x y)) := by
              rw [Log.keysOf_snoc]; exact Finset.disjoint_insert_right.mpr ⟨hmem, hdisj⟩
            simpa only [hhit_eq] using
              ih (Log.agreeOutside_snoc hagree hmem hlook₂ y) hdisj'

/-- **Identical-Until-Bad Hidden-Log Bound (`SimAlgo`):** -/
theorem evalSimProb_sub_le_hitCount {O : Oracles} {α : Type}
    (D : SimAlgo O α) (B : Finset (Oracles.Key O)) {ℓ₁ ℓ₂ : Log O}
    (hagree : Log.AgreeOutside B ℓ₁ ℓ₂) (hdisj : Disjoint B (Log.keysOf ℓ₂))
    (P : α → Prop) :
    |evalSimProb D ℓ₁ (fun _ a => P a) - evalSimProb D ℓ₂ (fun _ a => P a)| ≤
      evalSimMean D ℓ₂ (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) :=
  evalSimMean_identical_until_bad D B
    (fun a => if P a then 1 else 0)
    (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num)
    hagree hdisj

theorem draw_mean_hitCount_le {O : Oracles} {Ω : Type*}
    (d : Draw Ω) (B : Ω → Finset (Oracles.Key O)) (ε : O.Idx → ℝ)
    (hguess : ∀ (i : O.Idx) (x : O.In i), d.prob (fun u => (⟨i, x⟩ : Oracles.Key O) ∈ B u) ≤ ε i)
    (suf : Log O) :
    d.mean (fun u => hitCount (B u) suf) ≤ totalWork ε suf := by
  induction suf with
  | nil => simp [hitCount, totalWork]
  | cons e _ ih =>
      simp only [hitCount, totalWork, List.map_cons, List.sum_cons] at ih ⊢
      rw [d.mean_add]
      have hhead : d.mean (fun u => if Log.entryKey e ∈ B u then (1 : ℝ) else 0) ≤ ε e.idx :=
        (d.mean_congr fun u _ => by
          by_cases h : (⟨e.idx, e.input⟩ : Oracles.Key O) ∈ B u <;>
            simp [Log.entryKey, h]).trans_le (hguess e.idx e.input)
      linarith

end
end IdealLeaf
