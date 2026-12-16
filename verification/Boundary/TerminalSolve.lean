import Boundary.Projection

/-! Literal linear-system interface for the last column. The solver sees
only the linear map on the missing coordinates and the residual vector. -/
noncomputable section
namespace Ironwood.Boundary.Inventory.Square
open DriftLab Folding Binary Ironwood.Inner Ironwood.Outer Terminal
open Simulator.Flow.Project
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500

abbrev Eqn := Fin 27 ⊕ Fin 5
abbrev Equations := Eqn → Evaluation GF128 7 0

theorem dimensions : Fintype.card Eqn = 32 := by simp [Eqn]

def solve (A : Head GF128 →ₗ[GF128] (Eqn → GF128)) (b : Eqn → GF128) :=
  if h : ∃! u, A u = b then some h.choose else none

private def embed : Head GF128 →ₗ[GF128] Column GF128 where
  toFun u := Terminal.join u 0
  map_add' u v := by
    funext j i
    simp only [Terminal.join,Pi.add_apply]
    generalize Ironwood.Coding.index 7 i = k
    induction k using Fin.addCases (m := 32) (n := 96) <;> simp [Fin.appendEquiv]
  map_smul' r u := by
    funext j i
    simp only [Terminal.join,Pi.smul_apply,RingHom.id_apply]
    generalize Ironwood.Coding.index 7 i = k
    induction k using Fin.addCases (m := 32) (n := 96) <;> simp [Fin.appendEquiv]

def matrix (e : Equations) := LinearMap.pi fun i =>
  (Equation.dot (weight (e i).point)).comp embed

def rhs (e : Equations) (v : Tail GF128) (i : Eqn) :=
  (e i).value - eval (e i).point (Terminal.join 0 v)

variable (p : Problem)

def equations (h : p.count = 5) : Equations :=
  let recent : Σ k, Fin k → Evaluation GF128 7 0 := p.last.recent
  Sum.elim p.last.anchors (fun i => recent.2 (Fin.cast h.symm i))

theorem system (h : p.count = 5) (u : Head GF128) :
    matrix (equations p h) u = rhs (equations p h) p.tail ↔
      p.solution (Terminal.join u p.tail) := by
  have sep : Terminal.join u p.tail = Terminal.join u 0 + Terminal.join 0 p.tail := by
    funext j i
    simp only [Terminal.join,Pi.add_apply]
    generalize Ironwood.Coding.index 7 i = k
    induction k using Fin.addCases (m := 32) (n := 96) <;> simp [Fin.appendEquiv]
  have all : matrix (equations p h) u = rhs (equations p h) p.tail ↔
      ∀ i, (equations p h i).holds (Terminal.join u p.tail) := by
    rw [funext_iff,sep]
    apply forall_congr'
    intro i
    rw [rhs,eq_sub_iff_add_eq]
    exact (congrArg (· = (equations p h i).value)
      (map_add (Equation.dot (weight (equations p h i).point))
        (Terminal.join u 0) (Terminal.join 0 p.tail))).symm.to_iff
  rw [all]
  constructor
  · intro ok
    refine ⟨congrArg Prod.snd (split_join _ _),fun i => ok (.inl i),fun i => ?_⟩
    have found := ok (.inr (Fin.cast h i))
    exact found
  · rintro ⟨_,a,b⟩
    exact Sum.rec a fun i => b (Fin.cast h.symm i)

def request : Option Online.Exits × ℕ :=
  if h : p.count = 5 then
    let e := equations p h
    ((solve (matrix e) (rhs e p.tail)).map (fun u => p.exit (Terminal.join u p.tail)),1)
  else (none,0)

theorem cost : (request p).2 ≤ 1 ∧ ((request p).1 ≠ none → (request p).2 = 1) := by
  unfold request
  split <;> simp

theorem correct {z : Online.Exits} (ok : p.correct z) : request p = (some z,1) := by
  obtain ⟨h,exit,unique⟩ := ok
  have tail : (Terminal.split z.column).2 = p.tail := ((unique _).mpr rfl).1
  have found : Terminal.join (Terminal.split z.column).1 p.tail = z.column := by
    rw [← tail,join_split]
  have sol : ∃! u, matrix (equations p h) u = rhs (equations p h) p.tail := by
    refine ⟨(Terminal.split z.column).1, (system p h _).mpr ((unique _).mpr found),?_⟩
    intro u hit
    have eq := (unique _).mp ((system p h u).mp hit)
    rw [← eq,split_join]
  rw [request,dite_eq_left h]
  dsimp only
  rw [solve,dite_eq_left sol,Option.map_some,
    (unique _).mp ((system p h _).mp sol.choose_spec.1),exit]

end Ironwood.Boundary.Inventory.Square
