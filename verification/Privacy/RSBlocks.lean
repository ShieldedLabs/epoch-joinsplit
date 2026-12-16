import Privacy.RS

/-! A certificate for the reduced matrices of the ordinary RS sender.
Number blocks in reverse. Zero fixes the terminal column, 1..5 lift
the last stage, 6..9 the middle, 10..13 the first. -/
noncomputable section
namespace Ironwood.Privacy.RS
open Drift.Core Ironwood.Inner Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096

variable {Y : Type} [AddCommGroup Y] [Module F Y]

namespace Stage
variable {d b : ℕ} {view : Word →ₗ[F] Y} (t : Stage view d b)

/-- When the fresh lane moves, at most one scalar per hidden position
can cancel that motion against the solution already constructed. -/
theorem avoid (small : d < 128) (x v : Word) (moves : t.Moves v) :
    ∃ a : F, t.Moves (x + a • v) := by
  have one (i : BitPath d) : ∃ bad : F, ∀ a : F, a ≠ bad → ¬t.opened i →
      ∃ j, t.encode (x + a • v) i j ≠ 0 := by
    by_cases hi : t.opened i
    · exact ⟨0,fun _ _ h => (h hi).elim⟩
    obtain ⟨j,nz⟩ := moves i hi
    refine ⟨-t.encode x i j / t.encode v i j,fun a ha _ => ⟨j,fun h => ha ?_⟩⟩
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    exact (eq_div_iff nz).mpr (eq_neg_of_add_eq_zero_left (by rw [add_comm,h]))
  choose bad good using one
  have miss : ¬ Function.Surjective bad := by
    intro full
    have le := Fintype.card_le_of_surjective bad full
    rw [BitPath.card,card_gf128] at le
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) small).not_ge le
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨a,ha⟩ := miss
  exact ⟨a,fun i => good i a (ha i).symm⟩

theorem keep {x y : Word} (moves : t.Moves x) (zero : t.encode y = 0) :
    t.Moves (x + y) := by
  unfold Moves
  rw [map_add,zero,add_zero]
  exact moves

end Stage

/-- Coordinate count after replacing the transmitted equations by their
independent degrees of freedom. The 32 omitted terminal values are
recovered, and the announcement is fixed by the public claim. -/
abbrev Coordinates := Fin 2247 → F

abbrev Block := Fin 14
abbrev Vec (n : ℕ) := Fin n → F

/-- The precise split of incoming equations depends on sibling pairs.
The terminal block is included so the induction has no external base case. -/
structure Blocks (p : Tape Y) where
  view : Word →ₗ[F] Coordinates
  direct : Block → ℕ
  side : Block → ℕ
  chart : Coordinates ≃ₗ[F] ((i : Block) → Vec (direct i) × Vec (side i))

namespace Blocks
variable {p : Tape Y} (c : Blocks p)
def read := c.chart.toLinearMap.comp (c.view.comp p.scatter)

def Fixed (p : Tape Y) (i : ℕ) (r : Masks) :=
  (5 < i → p.last.encode (p.scatter r) = 0) ∧
  (9 < i → p.middle.encode (p.scatter r) = 0) ∧
  (13 < i → p.first.encode (p.scatter r) = 0)

def Free (i : Block) (r : Masks) :=
  Fixed p i.val r ∧ ∀ j : Block, j < i → c.read r j = 0

def Shift (p : Tape Y) (i : ℕ) (r : Masks) :=
  (i = 5 → p.last.Moves (p.scatter r)) ∧
  (i = 9 → p.middle.Moves (p.scatter r)) ∧
  (i = 13 → p.first.Moves (p.scatter r))

/-- Direct openings have been normalized to [I | H]. P and Q are the
two parts of the auxiliary matrix. The last scalar selects the reserved
slope polynomial at an entry block, and is ignored elsewhere. -/
structure Reduced (i : Block) where
  cols : ℕ
  H : (Vec cols × F) →ₗ[F] Vec (c.direct i)
  P : Vec (c.direct i) →ₗ[F] Vec (c.side i)
  Q : (Vec cols × F) →ₗ[F] Vec (c.side i)
  lift : Vec (c.direct i) → (Vec cols × F) → Masks
  free : ∀ a b, c.Free i (lift a b)
  equations : ∀ a b, c.read (lift a b) i = (a + H b, P a + Q b)
  reserve : ∀ u, Shift p i.val (lift (-H (u,1)) (u,1))
  rank : Function.Surjective (fun u : Vec cols => Q (u,0) - P (H (u,0)))

/-- A full residual matrix solves every side target even after fixing
the reserved slope. No further rank hypothesis is needed for hiding. -/
theorem solve {i : Block} (b : c.Reduced i)
    (x : Vec (c.direct i)) (y : Vec (c.side i)) (z : F) :
    ∃ u, c.read (b.lift (x - b.H (u,z)) (u,z)) i = (x,y) := by
  obtain ⟨u,h⟩ := b.rank (y - b.P x - (b.Q (0,z) - b.P (b.H (0,z))))
  dsimp only at h
  refine ⟨u,?_⟩
  rw [b.equations,sub_add_cancel,map_sub,sub_add_eq_add_sub,add_sub_assoc]
  have eq : (u,z) = (u,(0:F)) + (0,z) := by simp
  rw [eq,map_add,map_add,map_add,add_sub_add_comm,h,sub_add_cancel,add_sub_cancel]

def Moved (p : Tape Y) (i : ℕ) (r : Masks) :=
  (5 < i → p.last.Moves (p.scatter r)) ∧
  (9 < i → p.middle.Moves (p.scatter r)) ∧
  (13 < i → p.first.Moves (p.scatter r))

theorem extend {i : Block} {r v : Masks} (prev : Moved p i.val r)
    (fv : Fixed p i.val v) (hv : Shift p i.val v) :
    ∃ a : F, Moved p (i.val + 1) (r + a • v) := by
  have old (a : F) : Moved p i.val (r + a • v) := by
    rw [Moved,map_add,map_smul]
    exact ⟨fun h => p.last.keep (prev.1 h) (by rw [map_smul,fv.1 h,smul_zero]),
      fun h => p.middle.keep (prev.2.1 h) (by rw [map_smul,fv.2.1 h,smul_zero]),
      fun h => p.first.keep (prev.2.2 h) (by rw [map_smul,fv.2.2 h,smul_zero])⟩
  by_cases a : i.val = 5
  · obtain ⟨k,h⟩ := p.last.avoid (by decide) (p.scatter r) _ (hv.1 a)
    exact ⟨k,fun _ => by rw [map_add,map_smul]; exact h,fun h => by omega,fun h => by omega⟩
  by_cases b : i.val = 9
  · obtain ⟨k,h⟩ := p.middle.avoid (by decide) (p.scatter r) _ (hv.2.1 b)
    exact ⟨k,fun _ => (old k).1 (by omega),fun _ => by rw [map_add,map_smul]; exact h,
      fun h => by omega⟩
  by_cases d : i.val = 13
  · obtain ⟨k,h⟩ := p.first.avoid (by decide) (p.scatter r) _ (hv.2.2 d)
    exact ⟨k,fun _ => (old k).1 (by omega),fun _ => (old k).2.1 (by omega),
      fun _ => by rw [map_add,map_smul]; exact h⟩
  exact ⟨0,fun _ => (old 0).1 (by omega),fun _ => (old 0).2.1 (by omega),
    fun _ => (old 0).2.2 (by omega)⟩

/-- Solve all blocks while keeping every unopened leaf in motion.
At each block use the same solve twice, first for the target and then
for a zero correction with the reserved lane turned on. -/
theorem fill (b : ∀ i, c.Reduced i) (target : Coordinates) :
    ∃ r, c.view (p.scatter r) = target ∧ Moved p 14 r := by
  have lift (n : ℕ) (hn : n ≤ 14) : ∃ r, Moved p n r ∧
      ∀ j : Block, j.val < n → c.read r j = c.chart target j := by
    induction n with
    | zero => exact ⟨0,⟨by omega,by omega,by omega⟩,fun j h => by omega⟩
    | succ n ih =>
      let i : Block := ⟨n,hn⟩
      obtain ⟨r,moved,prev⟩ := ih (by omega)
      have keep (x v : Masks) (m : Moved p n x) (f : c.Free i v) : Moved p n (x+v) := by
        rw [Moved,map_add]
        exact ⟨fun h => p.last.keep (m.1 h) (f.1.1 h),
          fun h => p.middle.keep (m.2.1 h) (f.1.2.1 h),
          fun h => p.first.keep (m.2.2 h) (f.1.2.2 h)⟩
      let z := c.chart target i - c.read r i
      obtain ⟨u,hu⟩ := c.solve (b i) z.1 z.2 0
      obtain ⟨v,hv⟩ := c.solve (b i) 0 0 1
      rw [zero_sub] at hv
      have fu := (b i).free (z.1 - (b i).H (u,0)) (u,0)
      have fv := (b i).free (-(b i).H (v,1)) (v,1)
      obtain ⟨a,ha⟩ := extend (i := i) (keep _ _ moved fu) fv.1 ((b i).reserve v)
      refine ⟨_,ha,fun j hj => ?_⟩
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply]
      by_cases h : j = i
      · subst j
        rw [hu,hv,show (0,0) = (0 : Vec (c.direct i) × Vec (c.side i)) from rfl,
          smul_zero,add_zero]
        exact add_sub_cancel _ _
      · have lt : j < i := lt_of_le_of_ne (show j.val ≤ n by omega) h
        rw [fu.2 j lt,fv.2 j lt,smul_zero,add_zero,add_zero]
        exact prev j lt
  obtain ⟨r,m,eq⟩ := lift 14 le_rfl
  exact ⟨r,c.chart.injective (funext fun j => eq j j.isLt),m⟩

end Blocks
end Ironwood.Privacy.RS
