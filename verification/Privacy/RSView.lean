import Privacy.RS
import Ironwood.Outer.Profile
import Ironwood.Privacy.Algebra.Order

/-! RSM2 in the ideal challenge experiment. Use every opened symbol and
the whole terminal table, even though the wire can reconstruct some.
Round indices count the number of folds left *after* that round. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core DriftLab Binary Folding Ironwood.Inner Ironwood.Composition
open Ironwood.Outer (Equation Link)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Scalar := Word →ₗ[F] F

def scatter : Masks →ₗ[F] Word :=
  Mask.scatter.comp (LinearMap.pi fun i : Mask.Addresses 16 4 13 =>
    LinearMap.proj (Mask.Weights.slot i))

abbrev Layer (m n : ℕ) := Word →ₗ[F] Table F m n

/-- We quantify over every public coefficient vector at each fold.
This includes the initial batching and all subsequent OOD/link mixes.
The coefficients can depend on the public inner ciphertext. -/
structure Coins (s : Outer.Schedule) where
  sample : Fin s.queries ↪ s.Position
  anchors : Fin s.shape.anchors → Point F s.shape.m s.shape.depth
  r : Fin s.shape.depth → F
  fresh : ∀ i : Fin s.shape.depth, Points F s.shape i.val
  coeff : ∀ i : Fin s.shape.depth, Table F s.shape.m (i.val + 1)

variable {m n b : ℕ} {s : Outer.Schedule}

def reduce (r : Fin b → F) (n : ℕ) :
    (k : ℕ) → n+k ≤ b → Layer m (n+k) → Layer m n
  | 0,_,t => t
  | k+1,h,t => reduce r n k (by omega) (Mask.folded (r ⟨n+k,h⟩) t)

def atDepth (t : Layer m b) (r : Fin b → F) (n : ℕ) (h : n ≤ b) : Layer m n :=
  reduce r n (b-n) (by omega) (by rw [Nat.add_sub_of_le h]; exact t)

def select (u : Bool) (t : Layer m (n+1)) : Layer m n :=
  LinearMap.pi fun i => (LinearMap.proj (Fin.cons u i)).comp t

def evaluate (p : Point F m n) (t : Layer m n) : Scalar :=
  (Equation.dot (weight p)).comp t

def suffixPoint (p : Point F m b) (h : n ≤ b) : Point F m n :=
  (fun i => p.1 ⟨b-n+i.val,by omega⟩,p.2)

abbrev Step (s : Outer.Schedule) (i : Fin s.shape.depth) :=
  (F × F) × (Fin s.shape.anchors → F) × Reply F s.shape i.val

def observe (c : Coins s) (i : Fin s.shape.depth)
    (t : Layer s.shape.m (i.val+1)) : Word →ₗ[F] Step s i :=
  let l := select false t
  let h := select true t
  let q := c.coeff i
  let g₀ := (Equation.dot (side false q)).comp l
  let g₂ := (Equation.dot (side true q - side false q)).comp (h-l)
  let slopes := LinearMap.pi fun j =>
    evaluate (suffixPoint (c.anchors j) i.isLt.le) (h-l)
  let pairs := LinearMap.pi fun j =>
    (evaluate (c.fresh i j) l).prod (evaluate (c.fresh i j) h)
  (g₀.prod g₂).prod (slopes.prod pairs)

abbrev Leaf (s : Outer.Schedule) := Cube s.shape.depth F
abbrev Disclosure (s : Outer.Schedule) :=
  (Fin s.queries → Leaf s) × (Fin s.shape.anchors → F) ×
    ((i : Fin s.shape.depth) → Step s i)

def addr (d : ℕ) : BitPath d ≃ Fin (2^d) where
  toFun i := ⟨i.toNat,i.toNat_lt⟩
  invFun j := BitPath.ofNat d j.val
  left_inv := BitPath.ofNat_toNat
  right_inv j := Fin.ext (BitPath.toNat_ofNat d j.val j.isLt)

abbrev Input (s : Outer.Schedule) := Layer s.shape.m s.shape.depth

def leaves (code : Outer.RS.Code s F) (t : Input s) :
    Word →ₗ[F] (BitPath s.logN → Leaf s) :=
  LinearMap.pi fun p => LinearMap.pi fun j =>
    (LinearMap.proj (addr s.logN p)).comp
      (code.encode.comp ((LinearMap.proj j).comp t))

def disclose (c : Coins s) (code : Outer.RS.Code s F) (t : Input s) :
    Word →ₗ[F] Disclosure s :=
  let openings := LinearMap.pi fun j =>
    (LinearMap.proj ((addr s.logN).symm (c.sample j))).comp (leaves code t)
  let anchors := LinearMap.pi fun j => evaluate (c.anchors j) t
  let steps := LinearMap.pi fun i : Fin s.shape.depth =>
    observe c i (atDepth t c.r (i.val+1) i.isLt)
  openings.prod (anchors.prod steps)

abbrev S₁ := Outer.RS.initial
abbrev S₂ := Outer.RS.middle
abbrev S₃ := Outer.Third.schedule

structure Plan where
  weights : Masks
  first : Coins S₁
  second : Coins S₂
  third : Coins S₃

abbrev View := F × Disclosure S₁ × Disclosure S₂ × Disclosure S₃ × Table F 7 0
namespace Plan
variable (p : Plan)

def start : Input S₁ := LinearMap.id
def middle : Input S₂ :=
  (Outer.Link.splitColumn F 4 12).toLinearMap.comp (reduce p.first.r 0 4 le_rfl start)
def last : Input S₃ :=
  (Outer.Link.splitColumn F 5 7).toLinearMap.comp (reduce p.second.r 0 4 le_rfl p.middle)
def terminal : Layer 7 0 := reduce p.third.r 0 5 le_rfl p.last

def view : Word →ₗ[F] View :=
  (Equation.dot (scatter p.weights)).prod
    ((disclose p.first Outer.RS.primary start).prod
    ((disclose p.second Outer.RS.secondary p.middle).prod
    ((disclose p.third Outer.RS.exitCode p.last).prod p.terminal)))

/-- Reuse the exact coordinates of the RS code and the opening order.
An unopened position has no public value. -/
def tree (c : Coins s) (code : Outer.RS.Code s F) (t : Input s)
    (project : View → Disclosure s)
    (reads : ∀ w, (project (p.view w)).1 = (disclose c code t w).1) :
    Stage p.view s.logN s.shape.depth where
  opened i := ∃ j, (addr s.logN).symm (c.sample j) = i
  encode := leaves code t
  read y i := if h : ∃ j, (addr s.logN).symm (c.sample j) = i then
    (project y).1 h.choose else 0
  agrees w i hi := by
    rw [dite_eq_left hi,reads]
    exact congrArg (leaves code t w) hi.choose_spec.symm

def tape : Tape View where
  scatter := scatter
  view := p.view
  first := p.tree p.first Outer.RS.primary start (fun v => v.2.1) (fun _ => rfl)
  middle := p.tree p.second Outer.RS.secondary p.middle (fun v => v.2.2.1) (fun _ => rfl)
  last := p.tree p.third Outer.RS.exitCode p.last (fun v => v.2.2.2.1) (fun _ => rfl)

end Plan

/-- The public bridge specifies a single affine equation. -/
structure Claim where
  form : Scalar
  target : F

namespace Claim
variable (c : Claim)

/-- Solve one public equation. If its coefficients vanish, the only
satisfiable target is zero. No witness or mask is an input. -/
def dummy : Word :=
  if h : ∃ j : Bits 4 × Bits 16, c.form (Outer.Equation.basisVector j.1 j.2) ≠ 0 then
    let e : Word := Outer.Equation.basisVector h.choose.1 h.choose.2
    (c.target / c.form e) • e
  else 0

theorem solves (x : Word) (hx : c.form x = c.target) : c.form c.dummy = c.target := by
  unfold dummy
  split
  · rename_i h
    exact (map_smul _ _ _).trans (div_mul_cancel₀ _ h.choose_spec)
  · rename_i h
    push Not at h
    have decomp : x = ∑ i : Bits 4, ∑ j : Bits 16,
        x i j • (Outer.Equation.basisVector i j : Word) := by
      funext i j
      simp [Finset.sum_apply,Outer.Equation.basisVector,ite_and]
    rw [map_zero,← hx]
    conv_rhs => rw [decomp]
    simp only [map_sum,map_smul,show ∀ i j, c.form (Outer.Equation.basisVector i j) = 0
      from fun i j => h (i,j),smul_zero,Finset.sum_const_zero]

end Claim

namespace Plan
variable (p : Plan) (c : Claim)

/-- Compare the image of all input displacements that preserve the claim
with the mask image. This is a rank comparison on concrete linear maps.
It includes redundant coordinates, so no full-output-rank premise occurs. -/
def covered : Prop :=
  LinearMap.range (p.view.comp (LinearMap.ker c.form).subtype) ≤
    LinearMap.range (p.view.comp scatter)

def pass : Prop := p.covered c ∧ p.tape.Protected

variable (l : Log (Trees.Oracle F)) (D : View → Trees.Observer F) (abort : ℝ)

def real (x : Word) := if p.pass c then p.tape.real l D x else abort
def sim := if p.pass c then p.tape.simulateFrom l D c.dummy else abort

theorem privacy (x : Word) (hx : c.form x = c.target)
    {a b : ℕ} (prior : l.length ≤ a) (cap : ∀ y, Trees.Limited b (D y)) :
    |p.real c l D abort x - p.sim c l D abort| ≤ (1 + a + b) / (2:ℝ)^128 := by
  unfold real sim
  split
  · rename_i h
    apply p.tape.between l D x c.dummy h.2 _ prior cap
    have same : x - c.dummy ∈ LinearMap.ker c.form := by
      rw [LinearMap.mem_ker,map_sub,hx,c.solves x hx,sub_self]
    have mem : p.view x - p.view c.dummy ∈
        LinearMap.range (p.view.comp (LinearMap.ker c.form).subtype) :=
      ⟨⟨_,same⟩,map_sub p.view x c.dummy⟩
    exact h.1 mem
  · rw [sub_self,abs_zero]
    positivity

end Plan
end Ironwood.Privacy.RS.Concrete
