import Privacy.Price
import Mathlib.Tactic.Abel
import Ironwood.Privacy.Simulation.Inner

/-! Privacy at a public challenge tape. The observer gets every independent
field coordinate, three commitments and all requested authentication paths.
A failed public check aborts both experiments before releasing a proof. -/
noncomputable section
namespace Ironwood.Privacy.RS
open Drift.Probability Drift.Data IdealLeaf IdealLeaf.Merkle Drift.Binary Trees Ironwood.Inner Ironwood.Composition
open scoped Classical Bridge
set_option synthInstance.maxSize 4096

abbrev F := GF128
abbrev Secret := Fin 3 → F
abbrev Masks := Fin 2696 → F

variable {Y : Type} [AddCommGroup Y] [Module F Y]

structure Stage (view : Word →ₗ[F] Y) (d b : ℕ) where
  opened : BitPath d → Prop
  encode : Word →ₗ[F] (BitPath d → Cube b F)
  disclosed : ∀ v, view v = 0 → ∀ i, opened i → encode v i = 0

namespace Stage
variable {view : Word →ₗ[F] Y} {d b : ℕ} (s : Stage view d b)

/-- Every unopened leaf distinguishes all triples of hidden scalars. -/
def Moves (v : Secret → Word) := ∀ i, ¬s.opened i → Function.Injective (fun a => s.encode (v a) i)

def visible (x : Word) (i : BitPath d) := if s.opened i then s.encode x i else 0

theorem visible_eq {x z : Word} (eq : view x = view z) : s.visible x = s.visible z := by
  funext i
  unfold visible
  split
  · rename_i hi
    have zero := s.disclosed (x-z) (by rw [map_sub,eq,sub_self]) i hi
    simpa [sub_eq_zero] using zero
  · rfl

def key (tag : ℕ) (i : BitPath d) (w : Cube b F) : Leaf F := (tag,⟨d,i⟩,⟨b,w⟩)

theorem inj {tag : ℕ} {i k : BitPath d} {x y : Cube b F}
    (h : key tag i x = key tag k y) : i = k ∧ x = y := by simpa [key] using h

variable (tag : ℕ) (x : Word) (v : Secret → Word) (hv : ∀ a, view (v a) = 0)

def tree (hv : ∀ a, view (v a) = 0) : Tree F Secret tag d where
  opened := s.opened
  real a i := key tag i (s.encode (x + v a) i)
  publicLeaf i := key tag i (s.visible x i)
  stage _ _ := rfl
  distinct _ _ _ h := (inj h).1
  agrees a i hi := by
    rw [visible,ite_eq_left hi,map_add,Pi.add_apply,s.disclosed (v a) (hv a) i hi,add_zero]

set_option maxRecDepth 4096 in
theorem rare (move : s.Moves v) : (s.tree tag x v hv).Rare (Draw.uniform Secret) := by
  intro k
  let t := s.tree tag x v hv
  by_cases hit : ∃ a, k ∈ t.secret a
  · obtain ⟨a,ha⟩ := hit
    obtain ⟨i,hi,ea⟩ := t.member ha
    refine le_trans (Draw.prob_mono _ (Q := fun c => c = a) ?_) (by
      rw [Draw.prob_uniform_eq,one_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow])
    intro c _ hc
    obtain ⟨u,_,hu⟩ := t.member hc
    have e : t.real c u = t.real a i := hu.trans ea.symm
    obtain ⟨rfl,same⟩ := inj e
    apply move u hi
    change s.encode (x + v c) u = s.encode (x + v a) u at same
    simpa only [map_add,Pi.add_apply,add_right_inj] using same
  · push Not at hit
    change (Draw.uniform Secret).prob (fun a => k ∈ t.secret a) ≤ _
    simp [Draw.prob,hit,Draw.mean_const]

end Stage

structure Tape (Y : Type) [AddCommGroup Y] [Module F Y] where
  parent : Parent
  scatter : Masks →ₗ[F] Word
  view : Word →ₗ[F] Y
  first : Stage view 20 4
  middle : Stage view 18 4
  last : Stage view 17 5

namespace Tape
variable (p : Tape Y)

def forest (x : Word) (v : Secret → Word) (hv : ∀ a, p.view (v a) = 0) : Forest F Secret :=
  ⟨p.parent,p.first.tree 0 x v hv,p.middle.tree 1 x v hv,p.last.tree 2 x v hv⟩

variable (l : Log (Oracle F)) (D : Y → Observer F)

def realAt (x : Word) :=
  evalProb ((p.forest x 0 (fun _ => map_zero _)).commit 0 >>= D (p.view x)) l (fun _ b => b = true)

def idealAt (x : Word) :=
  evalProb ((p.forest x 0 (fun _ => map_zero _)).simulate >>= D (p.view x)) l (fun _ b => b = true)

theorem same (x z : Word) (e : p.view x = p.view z) :
    p.idealAt l D x = p.idealAt l D z := by
  simp only [idealAt,Forest.simulate,Tree.simulate,forest,Stage.tree,
    p.first.visible_eq e,p.middle.visible_eq e,p.last.visible_eq e,e]
  rfl

theorem line (x : Word) (v : Secret → Word) (hv : ∀ a, p.view (v a) = 0)
    (h₁ : p.first.Moves v) (h₂ : p.middle.Moves v) (h₃ : p.last.Moves v)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Limited b (D y)) :
    |(Draw.uniform Secret).mean (fun c => p.realAt l D (x + v c)) - p.idealAt l D x| ≤
      ((a:ℝ) + b) / (2:ℝ)^384 := by
  let t := p.forest x v hv
  have safe : t.Safe (Draw.uniform Secret) :=
    ⟨p.first.rare _ x v hv h₁,p.middle.rare _ x v hv h₂,p.last.rare _ x v hv h₃⟩
  have bound := (t.hide safe l (D (p.view x))).trans (t.price _ _ prior (cap _))
  have step (c : Secret) : p.realAt l D (x + v c) =
      evalProb (t.commit c >>= D (p.view x)) l (fun _ b => b = true) := by
    unfold realAt
    rw [map_add,hv,add_zero]
    simp only [t,forest,Forest.commit,Tree.commit,Stage.tree,Pi.zero_apply,add_zero]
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

def Protected := ∃ r : Secret → Masks, let v := p.scatter ∘ r
                      (∀ a, p.view (v a) = 0) ∧ p.first.Moves v ∧ p.middle.Moves v ∧ p.last.Moves v

/-- Translate the mask and add three fresh coordinates within each
fiber of the field view. This step is independent of the hash model. -/
theorem translate (x z : Word) (move : p.Protected)
    (cover : ∃ w, p.view (p.scatter w) = p.view x - p.view z)
    (actual ideal : Word → ℝ) {ε : ℝ}
    (line : ∀ a b v, p.view a = p.view b → (∀ c, p.view (v c) = 0) →
      p.first.Moves v → p.middle.Moves v → p.last.Moves v →
      |(Draw.uniform Secret).mean (fun c => actual (a + v c)) - ideal b| ≤ ε) :
    |(Draw.uniform Masks).mean (fun r => actual (x + p.scatter r)) -
     (Draw.uniform Masks).mean (fun r => ideal (z + p.scatter r))| ≤ ε := by
  obtain ⟨u,hv,h₁,h₂,h₃⟩ := move
  obtain ⟨w,hw⟩ := cover
  let f := fun r => actual (x + p.scatter r)
  have shift (c : Secret) : (Draw.uniform Masks).mean f = (Draw.uniform Masks).mean
      (fun r => actual (x + p.scatter r + p.scatter (u c))) := by
    simpa only [f,Equiv.coe_addRight,map_add,add_assoc] using
      permutation (Equiv.addRight (u c)) f
  have extra : (Draw.uniform Masks).mean f = (Draw.uniform Masks).mean (fun r =>
      (Draw.uniform Secret).mean (fun c => actual (x + p.scatter r + p.scatter (u c)))) := by
    rw [Draw.mean_comm]
    simp_rw [← shift,Draw.mean_const]
  change |(Draw.uniform Masks).mean f - _| ≤ _
  rw [extra,permutation (Equiv.addRight w) (fun r => ideal (z + p.scatter r))]
  apply average
  intro r
  rw [Equiv.coe_addRight]
  refine line _ _ (p.scatter ∘ u) ?_ hv h₁ h₂ h₃
  rw [map_add,map_add,map_add,map_add,hw]
  abel

theorem between (x z : Word) (move : p.Protected)
    (cover : ∃ w, p.view (p.scatter w) = p.view x - p.view z)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Limited b (D y)) :
    |p.real l D x - p.simulateFrom l D z| ≤ ((a:ℝ) + b) / (2:ℝ)^384 := by
  refine p.translate x z move cover (p.realAt l D) (p.idealAt l D) ?_
  intro a b v eq hv h₁ h₂ h₃
  rw [← p.same l D a b eq]
  exact p.line l D a v hv h₁ h₂ h₃ prior cap

end Tape

end Ironwood.Privacy.RS
