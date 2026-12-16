import Privacy.RS

/-! A certificate for the reduced matrices of the ordinary RS sender.
Number blocks in reverse. Zero fixes the terminal column, 1..5 lift
the last stage, 6..9 the middle, 10..13 the first. -/
noncomputable section
namespace Ironwood.Privacy.RS
open Drift.Core Ironwood.Inner Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096

namespace Stage
variable {d b : ℕ} {view : Word →ₗ[F] Coordinates} (t : Stage view d b)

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

abbrev Block := Fin 14
abbrev Vec (n : ℕ) := Fin n → F

/-- The precise split of incoming equations depends on sibling pairs.
The terminal block is included so the induction has no external base case. -/
structure Blocks (p : Tape Coordinates) where
  direct : Block → ℕ
  side : Block → ℕ
  chart : Coordinates ≃ₗ[F] ((i : Block) → Vec (direct i) × Vec (side i))

namespace Blocks
variable {p : Tape Coordinates} (c : Blocks p)
def read := c.chart.toLinearMap.comp (p.view.comp p.scatter)

def Fixed (p : Tape Coordinates) (i : ℕ) (r : Masks) :=
  (5 < i → p.last.encode (p.scatter r) = 0) ∧
  (9 < i → p.middle.encode (p.scatter r) = 0) ∧
  (13 < i → p.first.encode (p.scatter r) = 0)

def Free (i : Block) (r : Masks) :=
  Fixed p i.val r ∧ ∀ j : Block, j < i → c.read r j = 0

def Shift (p : Tape Coordinates) (i : ℕ) (r : Masks) :=
  (i = 5 → p.last.Moves (p.scatter r)) ∧
  (i = 9 → p.middle.Moves (p.scatter r)) ∧
  (i = 13 → p.first.Moves (p.scatter r))

/-- Three local tests. Direct pivots, side pivots after eliminating direct
coordinates, and the reserved polynomial at each stage entry. -/
structure Checked : Prop where
  direct : ∀ i, ∀ x : Vec (c.direct i), ∃ r, c.Free i r ∧ (c.read r i).1 = x
  residual : ∀ i, ∀ y : Vec (c.side i), ∃ r, c.Free i r ∧ c.read r i = (0,y)
  hidden : ∀ i : Block, ∃ r, c.Free i r ∧ c.read r i = 0 ∧ Shift p i.val r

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
theorem solve {i : Block} (b : c.Reduced i) (y : Vec (c.side i)) (z : F) :
    ∃ u, c.read (b.lift (-b.H (u,z)) (u,z)) i = (0,y) := by
  obtain ⟨u,h⟩ := b.rank (y - (b.Q (0,z) - b.P (b.H (0,z))))
  dsimp only at h
  refine ⟨u,?_⟩
  rw [b.equations,neg_add_cancel,map_neg,neg_add_eq_sub]
  have eq : (u,z) = (u,(0:F)) + (0,z) := by simp
  refine Prod.ext rfl ?_
  change b.Q (u,z) - b.P (b.H (u,z)) = y
  rw [eq,map_add,map_add,map_add,add_sub_add_comm,h,sub_add_cancel]

theorem checked (b : ∀ i, c.Reduced i) : c.Checked where
  direct i x := ⟨(b i).lift x 0,(b i).free x 0,by rw [(b i).equations,map_zero,add_zero]⟩
  residual i y := by
    obtain ⟨u,h⟩ := c.solve (b i) y 0
    exact ⟨_,(b i).free _ _,h⟩
  hidden i := by
    obtain ⟨u,h⟩ := c.solve (b i) 0 1
    exact ⟨_,(b i).free _ _,h,(b i).reserve u⟩

def Moved (p : Tape Coordinates) (i : ℕ) (r : Masks) :=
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

theorem pass (ok : c.Checked) : p.Pass := by
  have solve (target : Coordinates) : ∃ r, p.view (p.scatter r) = target ∧ Moved p 14 r := by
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
        obtain ⟨u,hu,hu'⟩ := ok.direct i z.1
        obtain ⟨w,hw,hw'⟩ := ok.residual i (z.2 - (c.read u i).2)
        obtain ⟨v,hv,hv',move⟩ := ok.hidden i
        obtain ⟨a,ha⟩ := extend (i := i) (keep _ _ (keep _ _ moved hu) hw) hv.1 move
        refine ⟨r+u+w+a • v,ha,fun j hj => ?_⟩
        simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply]
        by_cases h : j = i
        · subst j
          rw [hv',smul_zero,add_zero,hw',add_assoc]
          have sum : c.read u i + (0,z.2 - (c.read u i).2) = z := by
            ext <;> simp [hu']
          rw [sum]
          exact add_sub_cancel _ _
        · have lt : j < i := lt_of_le_of_ne (show j.val ≤ n by omega) h
          rw [hu.2 j lt,hw.2 j lt,hv.2 j lt,smul_zero,add_zero,add_zero,add_zero]
          exact prev j lt
    obtain ⟨r,m,eq⟩ := lift 14 le_rfl
    exact ⟨r,c.chart.injective (funext fun j => eq j j.isLt),m⟩
  constructor
  · intro y
    obtain ⟨r,h,_⟩ := solve y
    exact ⟨r,h⟩
  · obtain ⟨r,h,a,b,d⟩ := solve 0
    exact ⟨r,h,d (by decide),b (by decide),a (by decide)⟩

end Blocks
end Ironwood.Privacy.RS
