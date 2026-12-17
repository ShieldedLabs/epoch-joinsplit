import Review.Proof.Tree
import Review.Proof.Division
import Ironwood.Outer.ReedSolomon

noncomputable section
namespace Review.Solver
open Ironwood Ironwood.Coding.Decode Polynomial Finset DriftLab.Binary
open scoped Classical
variable {U : Type} {l : U → Commitment.History} {g : Bank U}
set_option maxHeartbeats 600000

private theorem quotient {r : U → Change F} {d : ℕ}
    (small : Small d (fun x => (r x).mat)) (short : Short (fun x => (r x).weights) 0)
    (c : Cost l g (fun x => output (r x)) 0) :
    Cost l g (fun x => (r x).read) (14*(d+1)^2+d+2) ∧ Fits d (fun x => (r x).read) := by
  have ha := fit fun x => (small x).1
  have hb := fit fun x => (small x).2.1
  have hc := fit fun x => (small x).2.2.1
  have hd := fit fun x => (small x).2.2.2
  have first := Cost.divide ha hb c.fst.fst.fst c.fst.fst.snd
  have second := Cost.divide hc hd c.fst.snd.fst c.fst.snd.snd
  have test := c.snd.fst.le c.snd.snd (fun x => by
    have h : (r x).weights.1 + (r x).weights.2 + 0 < 2^32 := short x
    dsimp only [output]
    omega)
  constructor
  · have left := fun x => (natDegree_le_natDegree
      (degree_div_le (r x).mat.a (r x).mat.b)).trans (ha x)
    have right := fun x => (natDegree_le_natDegree
      (degree_div_le (r x).mat.c (r x).mat.d)).trans (hc x)
    exact (test.choosePoly first second left right).pad (by dsimp only; omega)
  · intro x
    dsimp only
    unfold Change.read
    split
    · exact (natDegree_le_natDegree (degree_div_le ..)).trans (ha x)
    · exact (natDegree_le_natDegree (degree_div_le ..)).trans (hc x)

def columnPrice (n k : ℕ) := price n + (14*(n+1)^2 + n + 2) + 2*(n+1) + k + k*k

theorem read {s : Outer.Schedule} (c : Outer.RS.Code s F)
    (keep : U → Finset s.Position) (y : U → s.Position → F)
    (bound : 2^s.shape.m + s.positions < 2^32)
    (ck : ∀ i, Cost l g (fun x => i ∈ keep x) 0)
    (cy : ∀ i, Cost l g (fun x => y x i) 0) :
    Cost l g (fun x => c.read (keep x) (y x)) (columnPrice s.positions (2^s.shape.m)) := by
  let k := 2^s.shape.m
  let t := Tree.plan c.points
  let a : U → Mat := fun _ => .unit
  let w : U → Weights := fun _ => (0,k-1)
  let r := fun x => t.solve (keep x) (y x) (a x) (w x)
  have ha : Small s.positions a := by
    intro x
    simp [a,Ironwood.Coding.Decode.Matrix.Bounded,Ironwood.Coding.Decode.Matrix.unit,
      Ironwood.Coding.Decode.Matrix.Fits]
  have hw : Short w s.positions := fun _ => by
    change 0+(2^s.shape.m-1)+s.positions < 2^32
    exact lt_of_le_of_lt (by rw [zero_add]; exact Nat.add_le_add_right (Nat.sub_le _ _) _) bound
  have run : Cost l g (fun x => output (r x)) (price s.positions) := by
    unfold r t
    erw [Tree.plan_interval (n := s.logN) c.points]
    exact solve c.points keep y 0 s.logN _ ha hw (.fixed (box .unit)) (.fixed (0,k-1)) ck cy
  have limit (x : U) : (keep x).card ≤ s.positions :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have valid (x : U) : (r x).Valid (w x) (keep x).card := by
    simpa only [univ_inter] using ((Tree.valid c.points).2 (keep x) (y x) (a x) (w x)).1
  have small : Small s.positions (fun x => (r x).mat) := by
    intro x
    obtain ⟨a',b',c',d'⟩ := (valid x).size
    exact ⟨a'.mono (limit x),b'.mono (limit x),c'.mono (limit x),d'.mono (limit x)⟩
  have short : Short (fun x => (r x).weights) 0 := by
    intro x
    change (r x).weights.1 + (r x).weights.2 + 0 < 2^32
    have h := (valid x).cost
    have b := hw x
    have := limit x
    omega
  have card : Fintype.card (Bits s.shape.m) = k := by simp [Bits,k]
  unfold columnPrice
  rw [add_assoc (price _),add_assoc (price _),add_assoc (price _)]
  refine run.use ?_
  intro g' _ saved
  obtain ⟨div,deg⟩ := quotient small short saved
  have result := Cost.coords c.basis.symm.toLinearMap div deg
  rw [card] at result
  refine result.rewrite ?_
  intro x
  simp only [Outer.RS.Code.read,column,prepare,one_mul]
  rfl
end Review.Solver
