import Boundary.Compression.PositionLocal
import Ironwood.Outer.Link

/-! Use exactly the auxiliary limbs in the ideal reservation and the
residual answers of the nine actual keys. A raw acceptance implies the
ideal tag and exact image set. Exhaustion rejects without resampling. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 6000

namespace Simulator
open FieldStream Speculation

def fromUniform {h : Online.Log} {c : Codec} (q : Request) (ne : q.1 ≠ .raw)
    (fresh : h.lookup q = none) {n : ℕ} {A R : Type} [Fintype A] [Nonempty A]
    (b : Block) (e : Batch n ≃ A × R) (limit : n < 2^64) (locality : Local e)
    {f : Online.Oracle q → A} (draw : Uniform f) : Offer h c where
  query := q
  structured := ne
  fresh := fresh
  update y := install e c b (f y)
  law pay := by
    simp only [installed e locality]
    have same := draw (fun y => 𝔼 t : Tape, pay (applyTable c (inject e b y t)))
    have eq := exchange e b limit (fun t => pay (applyTable c t))
    refine Eq.trans ?_ (same.trans ?_)
    · apply Finset.expect_congr (by ext; simp)
      intro y _
      apply Finset.expect_congr (by ext; simp)
      intro t _
      rfl
    refine Eq.trans ?_ (eq.trans ?_)
    · apply Finset.expect_congr (by ext; simp)
      intro y _
      apply Finset.expect_congr (by ext; simp)
      intro t _
      rfl
    apply Finset.expect_congr (by ext; simp)
    intro t _
    rfl

end Simulator

namespace PositionSwap
open Ironwood.Verifier.Query Ironwood.Verifier.Positions Simulator Outer.Link

private theorem independent {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {f : Y → Z} (law : Uniform f) :
    Uniform (fun a : X × Y => (a.1,f a.2)) := by
  intro pay
  rw [← Finset.univ_product_univ,Finset.expect_product,← Finset.univ_product_univ,
    Finset.expect_product]
  exact Finset.expect_congr rfl fun x _ => law (fun y => pay (x,y))

variable {b k : ℕ} (hb : b ≤ 64)

def candidates (t : Outer.Link.Tape) : Fin 64 → Candidate b := fun i => (mask hb (t i)).1

theorem candidates_uniform : Uniform (candidates hb) := by
  let e := (Equiv.arrowCongr (Equiv.refl (Fin 64)) (mask hb)).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Candidate b) (fun _ => Fin (2^(64-b))))
  intro pay
  exact (Uniform.equiv e (fun x => pay x.1)).trans (Uniform.fst pay)

variable [Nonempty (Fin k ↪ Candidate b)]

def sample (z : Reservation (Candidate b) k) : Values b :=
  (z.1,(swap (z.2.1,candidates hb z.2.2)).2)

theorem sample_uniform : Uniform (sample (k := k) hb) := by
  have tapeLaw := independent (X := Fin k ↪ Candidate b) (candidates_uniform hb)
  have full := independent (X := Tag) ((uniform (m := 64) (k := k)).comp tapeLaw)
  intro pay
  exact full pay

def issue {h : Online.Log} {c : Simulator.Codec} (q : Request) (ne : q.1 ≠ .raw)
    (fresh : h.lookup q = none) (block : FieldStream.Block)
    (e : Online.Oracle q ≃ Reservation (Candidate b) k) : Offer h c :=
  fromUniform q ne fresh block (split hb) (by decide) (local_split hb)
    ((sample_uniform hb).comp (Uniform.equiv e))

theorem read {c : Simulator.Codec} {block : FieldStream.Block} (clear : Clear c block 8)
    (z : Reservation (Candidate b) k) (t : Speculation.Tape) :
    let r := FieldStream.stream (applyTable (install (split hb) c block (sample hb z)) t) block 8
    let x := candidates hb z.2.2
    (r 0).1 = (t (FieldStream.key block 0)).1 ∧
    (split hb r).2 = (split hb (FieldStream.stream t block 8)).2 ∧
    tag r = z.1 ∧
    consumed k ∅ (List.ofFn (tape hb r)) = consumed k ∅ (List.ofFn x) ∧
    draw hb k r = (if (select k x).card = k then Verifier.Query.ideal k (r 0).1 (reveal z) else none) := by
  intro r x
  have out := reveals (split hb) (local_split hb) (by decide) clear (sample hb z) t
  have work : tag r = z.1 := congrArg (fun u => u.1.1) out
  have eq : tape hb r = (swap (z.2.1,x)).2 := congrArg (fun u => u.1.2) out
  obtain ⟨sel,duration,_⟩ := coupling z.2.1 x
  refine ⟨congrArg (fun u => u.2.1) out,congrArg (fun u => u.2) out,work,by rw [eq,duration],?_⟩
  rw [Verifier.Query.draw,work,eq,sel,Verifier.Query.ideal,reveal]
  split_ifs <;> rfl

end PositionSwap
end Ironwood.Boundary
