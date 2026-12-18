import Security.Verifier
import Boundary.Compression.Oracle
import Drift.Oracle.Proofs.Table
import Ironwood.Verifier.Query

/-! Partition raw compression inputs by squeeze block. Nothing identifies a
protocol role here. Even a speculative call to counter eight fixes that
coordinate if the block is later used by the verifier. -/
noncomputable section
namespace Ironwood.Boundary.Counters
open Drift Ironwood.Security Ironwood.Verifier.Query
open scoped BigOperators Classical

abbrev Block := Digest × (Digest × Digest)
abbrev Slot := Block × Fin 9

def key (s : Slot) : Key := (s.1.1,s.1.2,BitVec.ofNat 64 s.2.val,64,24)

private theorem injective : Function.Injective key := by
  rintro ⟨⟨u,b⟩,i⟩ ⟨⟨v,c⟩,j⟩ h
  simp only [key,Prod.mk.injEq,and_true] at h
  obtain ⟨rfl,rfl,eq⟩ := h
  have n := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show j.val < 2^64 by omega)] at n
  rw [Fin.ext n]

abbrev Other := {k : Key // k ∉ Set.range key}
abbrev Streams := Block → Replies
abbrev Rest := Other → Answer

def group : (Key → Answer) ≃ Streams × Rest :=
  let split := (Equiv.sumCongr (Equiv.ofInjective key injective) (Equiv.refl Other)).trans
    (Equiv.sumCompl (· ∈ Set.range key))
  (Equiv.arrowCongr split.symm (Equiv.refl Answer)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)

theorem read (s : Streams) (r : Rest) (b : Block) (i : Fin 9) :
    group.symm (s,r) (key (b,i)) = s b i := by
  exact congrArg (fun z : Streams × Rest => z.1 b i) (group.apply_symm_apply (s,r))

theorem other (s : Streams) (r : Rest) (k : Other) :
    group.symm (s,r) k = r k := by
  exact congrArg (fun z : Streams × Rest => z.2 k) (group.apply_symm_apply (s,r))

private theorem split {Q X B C : Type} [DecidableEq Q] [Fintype Q]
    {O : Q → Type} [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] [Fintype B] [Fintype C]
    (e : (∀ i, O i) ≃ B × C) (p : Algo O X) (pay : Log O → X → ℝ) :
    p.expect [] pay =
      𝔼 b, 𝔼 c, Function.uncurry pay (Drift.Table.play (e.symm (b,c)) p []) := by
  rw [Drift.Table.law]
  let f := fun t => Function.uncurry pay (Drift.Table.play t p [])
  refine (Fintype.expect_equiv e f (fun x => f (e.symm x)) (by simp)).trans ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]

/-- Equality of the full view, including the first-query order. Neither the
adversary nor the extractor receives the unqueried coordinates. -/
theorem law {X : Type} (g : Algo Raw.O X) (pay : Log Raw.O → X → ℝ) :
    g.expect [] pay =
      𝔼 s : Streams, 𝔼 r : Rest,
        Function.uncurry pay (Drift.Table.play (group.symm (s,r)) g []) :=
  split group g pay

-- Charge every block, including unrelated flags or counters. This avoids
-- making the first access depend on a later interpretation of the block.
def blockOf (k : Key) : Block := (k.1,k.2.1)
def touched (l : Log Raw.O) := (l.map fun e => blockOf e.input).toFinset

private theorem agree (s : Streams) (r : Rest) (b : Block) (a : Replies)
    (k : Key) (diff : blockOf k ≠ b) :
    group.symm (Function.update s b a,r) k = group.symm (s,r) k := by
  by_cases mem : k ∈ Set.range key
  · obtain ⟨⟨c,i⟩,rfl⟩ := mem
    rw [read,read,Function.update_of_ne (show c ≠ b from diff)]
  · exact (other _ _ ⟨k,mem⟩).trans (other _ _ ⟨k,mem⟩).symm

variable {X : Type}

private theorem retain (t : ∀ i, Raw.O i) (g : Algo Raw.O X)
    (l : Log Raw.O) (b : Block) (seen : b ∈ touched l) :
    b ∈ touched (Drift.Table.play t g l).1 := by
  induction g generalizing l with
  | done => exact seen
  | query k f ih =>
    rw [Drift.Table.play]
    split
    · exact ih _ _ seen
    · apply ih
      simp [touched] at seen ⊢
      exact Or.inr seen

theorem stable (g : Algo Raw.O X) (l : Log Raw.O) (s : Streams) (r : Rest)
    (b : Block) (a : Replies) :
    b ∈ touched (Drift.Table.play (group.symm (Function.update s b a,r)) g l).1 ↔
    b ∈ touched (Drift.Table.play (group.symm (s,r)) g l).1 := by
  induction g generalizing l with
  | done => rfl
  | query k f ih =>
    rw [Drift.Table.play,Drift.Table.play]
    cases e : l.lookup k with
    | some v => exact ih v l
    | none =>
      by_cases h : blockOf k = b
      · apply iff_of_true <;> apply retain <;> simp [touched,h]
      · simp only [agree s r b a k h]
        apply ih

open Finset
open Ironwood.Verifier.Positions

def visits (g : Algo Raw.O X) (r : Rest) (s : Streams) :=
  touched (Drift.Table.play (group.symm (s,r)) g []).1

def risk (g : Algo Raw.O X) (bad : Replies → Prop) : ℝ :=
  𝔼 r : Rest, 𝔼 s : Streams, if ∃ b ∈ visits g r s, bad (s b) then 1 else 0

theorem adaptive {v : Verify} {u : Setup} (limits : VerifierLimits v u)
    {a : Game (Public × Proof)} {q : ℕ} (cap : a.within q) (bad : Replies → Prop) :
    risk (Raw.run v u a) bad ≤
      ((q + verifierCalls : ℕ) : ℝ) * (𝔼 z : Replies, if bad z then (1:ℝ) else 0) := by
  let g := Raw.run v u a
  have cost : (𝔼 r, 𝔼 s, ((visits g r s).card : ℝ)) ≤ ((q + verifierCalls : ℕ) : ℝ) := by
    rw [expect_comm]
    refine le_trans (le_of_eq (law g (fun l _ => ((touched l).card : ℝ))).symm) ?_
    apply Raw.cost limits cap
    intro l bound
    have le : (touched l).card ≤ l.length := by
      simpa only [List.length_map,touched] using List.toFinset_card_le (l.map fun e => blockOf e.input)
    exact_mod_cast le.trans bound
  apply le_trans _ (mul_le_mul_of_nonneg_right cost (expect_nonneg fun _ _ => by split <;> simp))
  rw [expect_mul]
  apply expect_le_expect
  intro r _
  exact Drift.Table.search (visits g r) (fun s b z => stable g [] s r b z) bad

private theorem third {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty B] [Nonempty C] {f : A → B} {g : A → C} {t : A → D}
    (uni : Uniform (fun x => (f x,g x,t x))) : Uniform t :=
  Uniform.snd.comp (Uniform.snd.comp uni)

/-- Counts even a nonce abandoned before its tag is checked. No freshness
hypothesis on the winning nonce or on the adversary's chosen statement. -/
theorem exhaustion_bound {v : Verify} {u : Setup} (limits : VerifierLimits v u)
    {a : Game (Public × Proof)} {q : ℕ} (cap : a.within q)
    {bits : ℕ} (h : bits ≤ 64) (k : ℕ) :
    risk (Raw.run v u a) (fun z => (select k (tape h z)).card < k) ≤
      ((q + verifierCalls : ℕ) : ℝ) * exhaustion (Fin (2^bits)) k 64 := by
  refine (adaptive limits cap _).trans (le_of_eq (congrArg (_ * ·) ?_))
  have same : Uniform (tape h) := third (uniform h)
  unfold exhaustion
  refine Eq.trans ?_ (same
    (fun t => if (select k t).card < k then 1 else 0))
  apply expect_congr rfl
  intro t _
  split_ifs <;> rfl

open Ironwood.Outer

def runsOut (stage : Schedule) (fits : stage.logN ≤ 64) (z : Replies) :=
  (select stage.queries (tape fits z)).card < stage.queries

end Ironwood.Boundary.Counters
