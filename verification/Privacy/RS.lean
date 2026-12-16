import Privacy.Price
import Mathlib.Tactic.Abel
import Ironwood.Privacy.Simulation.Inner

/-! Privacy at a public challenge tape. The observer gets every independent
field coordinate, three commitments and all requested authentication paths.
A failed public check aborts both experiments before releasing a proof. -/
noncomputable section
namespace Ironwood.Privacy.RS
open Drift.Core Drift.Core.Merkle DriftLab.Binary Trees Ironwood.Inner Ironwood.Composition
open scoped Classical Bridge
set_option synthInstance.maxSize 4096

abbrev F := GF128
abbrev Masks := Fin 3597 → F

variable {Y : Type} [AddCommGroup Y] [Module F Y]

structure Stage (view : Word →ₗ[F] Y) (d b : ℕ) where
  opened : BitPath d → Prop
  encode : Word →ₗ[F] (BitPath d → Cube b F)
  read : Y → BitPath d → Cube b F
  agrees : ∀ x i, opened i → encode x i = read (view x) i

namespace Stage
variable {view : Word →ₗ[F] Y} {d b : ℕ} (s : Stage view d b)

def Moves (v : Word) := ∀ i, ¬s.opened i → ∃ j, s.encode v i j ≠ 0

def key (tag : ℕ) (i : BitPath d) (w : Cube b F) : Leaf F := (tag,⟨d,i⟩,⟨b,w⟩)

theorem inj {tag : ℕ} {i k : BitPath d} {x y : Cube b F}
    (h : key tag i x = key tag k y) : i = k ∧ x = y := by simpa [key] using h

variable (tag : ℕ) (x v : Word) (hv : view v = 0)

def tree (hv : view v = 0) : Tree F F tag d where
  opened := s.opened
  real a i := key tag i (s.encode (x + a • v) i)
  publicLeaf i := key tag i (s.read (view x) i)
  stage _ _ := rfl
  distinct _ _ _ h := (inj h).1
  agrees a i hi := by rw [s.agrees _ i hi,map_add,map_smul,hv,smul_zero,add_zero]

attribute [-instance] Drift.Core.Merkle.instDecidableEqBinaryIdx in
set_option maxRecDepth 4096 in
theorem rare (move : s.Moves v) : (s.tree tag x v hv).Rare (Draw.uniform F) := by
  intro k
  let t := s.tree tag x v hv
  by_cases hit : ∃ a, k ∈ t.secret a
  · obtain ⟨a,ha⟩ := hit
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj⟩ := move i (Finset.mem_filter.mp hi).2
    refine le_trans (Draw.prob_mono _ (Q := fun c => c = a) ?_) (by rw [Draw.prob_uniform_eq,one_div])
    intro c _ hc
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hc
    have e : t.real c u = t.real a i := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
    obtain ⟨rfl,same⟩ := inj e
    have coord : s.encode (x + c • v) u j = s.encode (x + a • v) u j := congrFun same j
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at coord
    exact mul_right_cancel₀ hj (add_left_cancel coord)
  · push Not at hit
    change (Draw.uniform F).prob (fun a => k ∈ t.secret a) ≤ _
    simp [Draw.prob,hit,Draw.mean_const]

end Stage

structure Tape (Y : Type) [AddCommGroup Y] [Module F Y] where
  scatter : Masks →ₗ[F] Word
  view : Word →ₗ[F] Y
  first : Stage view 20 4
  middle : Stage view 18 4
  last : Stage view 17 5

namespace Tape
variable (p : Tape Y)

/-- One extra direction suffices on the entire forest. -/
def Pass := Function.Surjective (p.view.comp p.scatter) ∧
    ∃ r, let v := p.scatter r
         p.view v = 0 ∧ p.first.Moves v ∧ p.middle.Moves v ∧ p.last.Moves v

def forest (x v : Word) (hv : p.view v = 0) : Forest F F :=
  ⟨p.first.tree 0 x v hv,p.middle.tree 1 x v hv,p.last.tree 2 x v hv⟩

variable (l : Log (Oracle F)) (D : Y → Observer F)

def realAt (x : Word) :=
  evalSimProb (((p.forest x 0 (map_zero _)).chain 0).toReal () >>= fun out =>
    SimAlgo.ofPAlgo (D (p.view x) out)) l (fun _ b => b = true)

def idealAt (x : Word) :=
  evalSimProb ((p.forest x 0 (map_zero _)).simulate >>= fun out =>
    SimAlgo.ofPAlgo (D (p.view x) out)) l (fun _ b => b = true)

theorem same (x z : Word) (e : p.view x = p.view z) :
    p.idealAt l D x = p.idealAt l D z := by
  unfold idealAt Forest.simulate forest Stage.tree
  simp only [e]

theorem line (x v : Word) (hv : p.view v = 0)
    (h₁ : p.first.Moves v) (h₂ : p.middle.Moves v) (h₃ : p.last.Moves v)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Limited b (D y)) :
    |(Draw.uniform F).mean (fun c => p.realAt l D (x + c • v)) - p.idealAt l D x| ≤
      (1 + a + b) / (2:ℝ)^128 := by
  let t := p.forest x v hv
  have safe : t.Safe (Draw.uniform F) :=
    ⟨p.first.rare _ x v hv h₁,p.middle.rare _ x v hv h₂,p.last.rare _ x v hv h₃⟩
  have bound := (t.hide safe l (D (p.view x))).trans (t.price _ _ prior (cap _))
  have step (c : F) : p.realAt l D (x + c • v) =
      evalSimProb ((t.chain c).toReal () >>= fun out =>
        SimAlgo.ofPAlgo (D (p.view x) out)) l (fun _ b => b = true) := by
    unfold realAt
    rw [map_add,map_smul,hv,smul_zero,add_zero]
    simp only [t,forest,Forest.chain,Stage.tree,zero_smul,add_zero]
    rfl
  simp_rw [step]
  exact bound

def real (x : Word) :=
    (Draw.uniform Masks).mean (fun r => p.realAt l D (x + p.scatter r))

theorem average {A : Type} (d : Draw A) (f g : A → ℝ) {cost : ℝ}
    (le : ∀ i, |f i - g i| ≤ cost) : |d.mean f - d.mean g| ≤ cost := by
  rw [← Draw.mean_sub]
  exact (d.abs_mean_le _).trans ((d.mean_mono fun i _ => le i).trans_eq (d.mean_const _))

theorem permutation {A : Type} [Fintype A] [Nonempty A] (e : A ≃ A) (f : A → ℝ) :
    (Draw.uniform A).mean f = (Draw.uniform A).mean (fun i => f (e i)) := by
  rw [Draw.mean_uniform,Draw.mean_uniform]
  exact congrArg (· / (Fintype.card A:ℝ))
    (Fintype.sum_equiv e (fun i => f (e i)) f fun _ => rfl).symm

/-- For a redundant transcript only the difference of the two offsets
has to lie in the image. The word z may be any public solution. -/
def simulateFrom (z : Word) :=
  (Draw.uniform Masks).mean (fun r => p.idealAt l D (z + p.scatter r))

def Protected := ∃ r, let v := p.scatter r
                      p.view v = 0 ∧ p.first.Moves v ∧ p.middle.Moves v ∧ p.last.Moves v

theorem between (x z : Word) (move : p.Protected)
    (cover : ∃ w, p.view (p.scatter w) = p.view x - p.view z)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Limited b (D y)) :
    |p.real l D x - p.simulateFrom l D z| ≤ (1 + a + b) / (2:ℝ)^128 := by
  unfold real simulateFrom
  obtain ⟨u,hv,h₁,h₂,h₃⟩ := move
  obtain ⟨w,hw⟩ := cover
  let f := fun r => p.realAt l D (x + p.scatter r)
  have shift (c : F) : (Draw.uniform Masks).mean f = (Draw.uniform Masks).mean
      (fun r => p.realAt l D (x + p.scatter r + c • p.scatter u)) := by
    simpa only [f,Equiv.coe_addRight,map_add,map_smul,add_assoc] using
      permutation (Equiv.addRight (c • u)) f
  have extra : (Draw.uniform Masks).mean f = (Draw.uniform Masks).mean (fun r =>
      (Draw.uniform F).mean (fun c => p.realAt l D (x + p.scatter r + c • p.scatter u))) := by
    rw [Draw.mean_comm]
    simp_rw [← shift,Draw.mean_const]
  change |(Draw.uniform Masks).mean f - _| ≤ _
  rw [extra,permutation (Equiv.addRight w) (fun r => p.idealAt l D (z + p.scatter r))]
  apply average
  intro r
  have eq := p.same l D (x + p.scatter r) (z + p.scatter (r+w)) (by
    rw [map_add,map_add,map_add,map_add,hw]
    abel)
  rw [Equiv.coe_addRight,← eq]
  exact p.line l D _ _ hv h₁ h₂ h₃ prior cap

end Tape

/-- Coordinate count after replacing the transmitted equations by their
independent degrees of freedom. The 32 omitted terminal values are
recovered, and the announcement is fixed by the public claim. -/
abbrev Coordinates := Fin 2247 → F

end Ironwood.Privacy.RS
