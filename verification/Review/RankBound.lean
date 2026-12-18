import Review.SampleRank
import Review.PositionCode

/-! Select one square minor by taking the free lanes in each degree,
starting at the new query count. This choice is independent of all
positions. The new positions may be fixed arbitrarily. -/
noncomputable section
namespace Review.Fields.Tests
open Ironwood Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete
open Query.Fold Polynomial Ironwood.Coding
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 350000
open scoped BigOperators
open Finset Query Outer Matrix
attribute [local irreducible] Finset.expect
namespace Columns

variable {i : Fin 13} {s : Schedule} (c : Sites (Fold.stage i)) (order : Ordered c.code)
  (code : Outer.RS.Code s F) (xs : Sample s)

/-- The maximal minor condition with the old schedule left abstract. -/
def Rank : Prop :=
  ∃ cols : Fin s.queries → Pivot i,
    ((Matrix.of fun q a => Sender.suffix i code xs (column c order a) q).submatrix id cols).det ≠ 0

private theorem rank_of_spans (cols : Fin s.queries → Pivot i)
    (ok : Sampling.Spans (encode c order cols code) xs) : Rank c order code xs := by
  refine ⟨cols,?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨v,hit⟩ := ok y
  refine ⟨v,?_⟩
  funext j
  rw [← hit j]
  simp only [mulVec,dotProduct,submatrix_apply,Matrix.of_apply,id_eq,
    encode,Sender.suffix,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    mix_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

variable {n : ℕ} (width : (recovery i).lanes ≤ (recovery i).width)
  (room : n ≤ spare i * (recovery i).lanes)

def select (j : Fin n) : Pivot i :=
  let t := finProdFinEquiv.symm (Fin.castLE room j)
  (⟨Fin.castLE width t.2,t.2.isLt⟩,t.1)

def indexAt (i : Fin 13) (k : ℕ) :=
  let r := recovery i
  r.width * (Fold.stage i).queries + k + (r.width - r.lanes) * (k / r.lanes)

private theorem position (j : Fin n) :
    (peak (select width room j)).val = indexAt i j.val := by
  let r := recovery i
  change j.val % r.lanes + r.width * ((Fold.stage i).queries + j.val / r.lanes) =
    r.width * (Fold.stage i).queries + j.val + (r.width - r.lanes) * (j.val / r.lanes)
  have eq : r.width = r.lanes + (r.width - r.lanes) := (Nat.add_sub_of_le width).symm
  rw [Nat.mul_add,show r.width * (j.val / r.lanes) =
    r.lanes * (j.val / r.lanes) + (r.width - r.lanes) * (j.val / r.lanes) by
      rw [← Nat.add_mul,← eq]]
  have := Nat.mod_add_div j.val r.lanes
  omega

private theorem increasing : StrictMono fun j => (peak (select width room j)).val := by
  intro a b lt
  simp only [position,indexAt]
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left lt _)
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right lt.le))

def cost (i : Fin 13) (n : ℕ) := ∑ j ∈ range n, 2 * indexAt i j

theorem bound [Nonempty s.Position] [Nonempty (Sample s)] (ord : Ordered code)
    (fit : 2 * (recovery i).prefixSize ≤ 2^s.shape.m)
    (width : (recovery i).lanes ≤ (recovery i).width)
    (room : s.queries ≤ spare i * (recovery i).lanes) :
    (𝔼 t, miss (Rank c order code t)) ≤ (cost i s.queries : ℝ) / s.positions := by
  let cols := select width room
  have h := Sampling.bound (encode c order cols code) (fun k => 2 * indexAt i k)
    (fun k lt v nz small => by
      have g := Columns.roots c order cols (increasing width room) code fit ord ⟨k,lt⟩ v nz small
      simpa only [cols,position] using g)
  rw [show Fintype.card s.Position = s.positions from Fintype.card_fin _] at h
  refine le_trans ?_ h
  apply expect_le_expect
  intro t _
  by_cases ok : Sampling.Spans (encode c order cols code) t
  · simp [miss,ok,rank_of_spans c order code t cols ok]
  simp [miss,ok]; split <;> simp

private def total (i : Fin 13) : ℕ → ℕ
  | 0 => 0
  | k+1 => total i k + 2 * indexAt i k

private theorem cost_eq (i : Fin 13) (n : ℕ) : cost i n = total i n := by
  induction n with
  | zero => simp [cost,total]
  | succ n ih => rw [cost,sum_range_succ,total,← ih,cost]

local instance {s : Schedule} : Nonempty s.Position := ⟨⟨0,pow_pos (by decide) _⟩⟩

theorem first (ys : Sample S₂) :
    (𝔼 xs : Sample S₁, miss (Rank (i := 4) ⟨(profile 4).val,ys⟩ (profile 4).property
      Outer.RS.primary xs)) ≤ 38844 / 2^20 := by
  have h := bound (i := 4) ⟨(profile 4).val,ys⟩ (profile 4).property Outer.RS.primary
    (additive_ordered _ _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  conv_rhs at h => rw [cost_eq,show total 4 S₁.queries = 38844 by decide +kernel,
      show S₁.positions = 2^20 from rfl,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  exact h

theorem second (zs : Sample S₃) :
    (𝔼 ys : Sample S₂, miss (Rank (i := 8) ⟨(profile 8).val,zs⟩ (profile 8).property
      Outer.RS.secondary ys)) ≤ 15004 / 2^18 := by
  have h := bound (i := 8) ⟨(profile 8).val,zs⟩ (profile 8).property Outer.RS.secondary
    (additive_ordered _ _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  conv_rhs at h => rw [cost_eq,show total 8 S₂.queries = 15004 by decide +kernel,
      show S₂.positions = 2^18 from rfl,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  exact h

end Columns
end Review.Fields.Tests
