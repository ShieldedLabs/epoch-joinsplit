import Boundary.OuterWindow

/-! Opening lengths without sorting. At each height two children of a
live parent are either both live, or one is a transmitted sibling.
A prefix already seen at this height need never be counted again. -/
namespace Ironwood.Boundary.Simulator.Flow.Parents
open Verifier.Frontier (shape siblingCount)
open Finset

def up (s : Finset ℕ) := s.image (· / 2)

private theorem layer (xs : List ℕ) (sorted : xs.Pairwise (· < ·)) :
    (shape xs).1.Pairwise (· < ·) ∧
    (shape xs).1.toFinset = up xs.toFinset ∧
    (shape xs).2 + xs.length = 2*(shape xs).1.length := by
  cases xs with
  | nil => simp [shape,up]
  | cons i xs =>
    obtain ⟨left,order⟩ := List.pairwise_cons.mp sorted
    rw [shape.eq_def]
    by_cases pair : i % 2 = 0 ∧ xs.head? = some (i+1)
    · obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp pair.2
      obtain ⟨below,tail⟩ := List.pairwise_cons.mp order
      obtain ⟨ok,parents,count⟩ := layer ys tail
      simp only [pair,and_self,ite_true,List.tail_cons,List.pairwise_cons,List.toFinset_cons,
        List.length_cons]
      refine ⟨⟨?_,ok⟩,?_,by omega⟩
      · intro j hj
        rw [← List.mem_toFinset,parents] at hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        have := below k (List.mem_toFinset.mp hk)
        omega
      · rw [parents]
        simp [up,show (i+1)/2 = i/2 by omega]
    · obtain ⟨ok,parents,count⟩ := layer xs order
      simp only [ite_eq_right pair,List.pairwise_cons,List.toFinset_cons,List.length_cons]
      refine ⟨⟨?_,ok⟩,?_,by omega⟩
      · intro j hj
        rw [← List.mem_toFinset,parents] at hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        have hk := List.mem_toFinset.mp hk
        have := left k hk
        cases xs with
        | nil => contradiction
        | cons a ys =>
          have := left a List.mem_cons_self
          have lb : a ≤ k := by
            rcases List.mem_cons.mp hk with rfl|mem
            · exact le_rfl
            · exact (List.pairwise_cons.mp order).1 k mem |>.le
          simp only [List.head?_cons,Option.some.injEq] at pair
          omega
      · rw [parents]
        simp [up]
termination_by xs.length
decreasing_by all_goals subst_vars; simp

/-- The live parents at every height, plus the remaining top nodes. -/
def weight : ℕ → Finset ℕ → ℕ
  | 0, s => s.card
  | h+1, s => (up s).card + weight h (up s)

theorem total (h : ℕ) (xs : List ℕ) (sorted : xs.Pairwise (· < ·)) :
    siblingCount h xs + xs.length = weight h xs.toFinset := by
  induction h generalizing xs with
  | zero =>
    rw [siblingCount,weight,zero_add,List.toFinset_card_of_nodup sorted.nodup]
  | succ h ih =>
    obtain ⟨ok,parents,count⟩ := layer xs sorted
    rw [siblingCount,weight,← parents,List.toFinset_card_of_nodup ok.nodup,← ih _ ok]
    omega

theorem positions {s : Outer.Schedule} (p : Finset s.Position) (size : p.card = s.queries) :
    Opening.siblings (p.orderEmbOfFin size).toEmbedding + s.queries =
      weight s.logN (p.image Fin.val) := by
  have order : ((p.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.sortedLT_iff_pairwise.mp p.sortedLT_sort
  have eq : (List.finRange s.queries).map (fun i => (p.orderEmbOfFin size i).val) =
      (p.sort (· ≤ ·)).map Fin.val := by
    rw [← Finset.listMap_orderEmbOfFin_finRange p size,List.map_map]
    rfl
  unfold Opening.siblings
  change siblingCount s.logN ((List.finRange s.queries).map
    (fun i => (p.orderEmbOfFin size i).val)) + _ = _
  rw [eq]
  have set : ((p.sort (· ≤ ·)).map Fin.val).toFinset = p.image Fin.val := by
    ext j
    simp
  simpa only [List.length_map,Finset.length_sort,size,set]
    using total s.logN _ order

/-- Stop at the first ancestor marked by a previous draw. -/
def fresh : ℕ → ℕ → Finset ℕ → ℕ
  | 0, i, s => if i ∈ s then 0 else 1
  | h+1, i, s => if i/2 ∈ up s then 0 else 1 + fresh h (i/2) (up s)

theorem insert_weight (h i : ℕ) (s : Finset ℕ) :
    weight h (insert i s) = weight h s + fresh h i s := by
  induction h generalizing i s with
  | zero =>
    rw [weight,weight,fresh]
    split
    · rename_i seen
      rw [insert_eq_of_mem seen,Nat.add_zero]
    · exact card_insert_of_notMem (by assumption)
  | succ h ih =>
    have up_insert : up (insert i s) = insert (i/2) (up s) := image_insert _ _ _
    rw [weight,weight,fresh,up_insert]
    split
    · rename_i seen
      rw [insert_eq_of_mem seen,Nat.add_zero]
    · rename_i new
      rw [card_insert_of_notMem new,ih]
      omega

theorem empty (h : ℕ) : weight h ∅ = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [weight,up,image_empty,card_empty,ih,add_zero]

open Verifier

/-- Charge only a newly selected leaf. Its already marked ancestors
remain marked, even when two leaves share most of the same path. -/
def scan {b : ℕ} (k : ℕ) (seen : Finset (Fin (2^b))) : List (Fin (2^b)) → ℕ
  | [] => 0
  | i::xs =>
    if seen.card < k then
      if i ∈ seen then scan k seen xs
      else fresh b i.val (seen.image Fin.val) + scan k (insert i seen) xs
    else 0

theorem scan_eq {b : ℕ} (k : ℕ) (seen : Finset (Fin (2^b))) (xs : List (Fin (2^b))) :
    weight b (seen.image Fin.val) + scan k seen xs =
      weight b ((Verifier.Positions.collect k seen xs).image Fin.val) := by
  induction xs generalizing seen with
  | nil => simp [scan,Verifier.Positions.collect]
  | cons i xs ih =>
    rw [scan,Verifier.Positions.collect]
    by_cases more : seen.card < k
    · rw [ite_eq_left more,ite_eq_left more]
      split
      · rename_i found
        rw [insert_eq_of_mem found,ih]
      · rw [← ih,Finset.image_insert,insert_weight,add_assoc]
    · rw [ite_eq_right more,ite_eq_right more,Nat.add_zero]

theorem draw {s : Outer.Schedule} {width : s.logN ≤ 64} {r : Query.Replies}
    {d : Security.Digest} {p : Finset s.Position}
    (h : Query.draw width s.queries r = some (d,p)) (size : p.card = s.queries) :
    d = (r 0).1 ∧
    scan s.queries ∅ (List.ofFn (Query.tape width r)) =
      Opening.siblings (p.orderEmbOfFin size).toEmbedding + s.queries := by
  rw [positions]
  unfold Query.draw Verifier.Positions.outcome at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
  refine ⟨rfl,?_⟩
  have eq := scan_eq s.queries ∅ (List.ofFn (Query.tape width r))
  simp only [Finset.image_empty,empty,zero_add] at eq
  exact eq

end Ironwood.Boundary.Simulator.Flow.Parents
