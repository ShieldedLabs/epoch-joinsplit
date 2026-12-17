import Boundary.Compression.OuterStage
import Boundary.Compression.OuterQuery
import Ironwood.Verifier.Leaf
import Ironwood.Verifier.Frontier

/-! A position set fixes the sibling count, independently of the leaf
values and digests. A short window still exposes its complete siblings
to the frontier. The byte cursor advances only on successful validation. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security Binary Ironwood.Inner
open Verifier.Frontier (shape siblingCount)
open scoped Classical
set_option maxHeartbeats 720000
set_option maxRecDepth 5500

namespace WireIn

def window (w : WireIn) (n : ℕ) : List Digest :=
  List.ofFn fun j : Fin (min n ((w.bytes.size-w.offset)/32)) =>
    (Verifier.Recovery.fieldAt w.bytes (w.offset+32*j.val) (by omega),
     Verifier.Recovery.fieldAt w.bytes (w.offset+32*j.val+16) (by omega))

def advance (w : WireIn) (ss : List Digest) : WireIn :=
  ⟨w.bytes,w.offset+32*ss.length⟩

theorem fits (w : WireIn) (n : ℕ) (valid : w.offset ≤ w.bytes.size) :
    (w.advance (w.window n)).offset ≤ w.bytes.size := by
  simp only [advance,window,List.length_ofFn]
  omega

end WireIn

namespace Opening

theorem shape_le (xs : List ℕ) :
    (shape xs).1.length ≤ xs.length ∧ (shape xs).2 ≤ xs.length := by
  cases xs with
  | nil => simp [shape]
  | cons i xs =>
    have ih := shape_le xs
    have tail := shape_le xs.tail
    rw [List.length_tail] at tail
    rw [shape.eq_def]
    by_cases hp : i % 2 = 0 ∧ xs.head? = some (i+1)
    · simp only [hp,and_self,ite_true,List.length_cons]
      omega
    · simp only [hp,ite_false,List.length_cons]
      omega
termination_by xs.length
decreasing_by all_goals simp

theorem sibling_limit (h : ℕ) (xs : List ℕ) :
    siblingCount h xs ≤ h*xs.length := by
  induction h generalizing xs with
  | zero => simp [siblingCount]
  | succ h ih =>
    rw [siblingCount,Nat.succ_mul,Nat.add_comm (h*xs.length)]
    exact Nat.add_le_add (shape_le xs).2 ((ih _).trans (Nat.mul_le_mul_left _ (shape_le xs).1))

variable {s : Outer.Schedule}

def siblings (pos : Fin s.queries ↪ s.Position) :=
  siblingCount s.logN ((List.finRange s.queries).map fun i => (pos i).val)

theorem short (pos : Fin s.queries ↪ s.Position) : siblings pos ≤ s.logN*s.queries := by
  unfold siblings
  exact (sibling_limit _ _).trans (by simp)

def stride (s : Outer.Schedule) := 2^s.shape.depth-1

abbrev Fronts (s : Outer.Schedule) := Fin (s.queries * stride s) → GF128

def lanes (fronts : Fronts s) (j : Fin s.queries) : List GF128 :=
  List.ofFn fun i : Fin (stride s) => fronts (finProdFinEquiv (j,i))

def sent (fronts : Fronts s) (j : Fin s.queries) :=
  Verifier.Leaf.decode s.shape.depth (lanes fronts j)

theorem restore (fronts : Fronts s) (j : Fin s.queries) (path : Binary.Path GF128 s.shape.depth 0)
    (y : GF128) (fits : 2^s.shape.depth ≤ 32) :
    Verifier.Leaf.check (Verifier.Leaf.draws path) y (lanes fronts j) =
      if Commitment.Projection.coefficient path = 0 then none else some
        (Verifier.Leaf.lanes (Commitment.Projection.restore path y (sent fronts j))) := by
  apply Verifier.Leaf.check_eq _ _ _ _ fits
  simp only [lanes,List.length_ofFn,stride]
  have := Nat.two_pow_pos s.shape.depth
  omega

def digestFields (d : Digest) : List GF128 :=
  [Verifier.Recovery.value d.1,Verifier.Recovery.value d.2]

theorem digest_bytes (ss : List Digest) :
    Entry.fields (ss.flatMap digestFields) = ss.flatMap Entry.rootBytes := by
  induction ss with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons,digestFields,← ih]
    simp [Entry.fields,Verifier.Recovery.value,Entry.rootBytes,List.append_assoc]

theorem digest_count (ss : List Digest) :
    (ss.flatMap digestFields).length = 2*ss.length := by
  induction ss with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp [digestFields]; omega

abbrev count (s : Outer.Schedule) (n : ℕ) := s.queries + s.queries*stride s + 2*n

def bundle (y : Fin s.queries → GF128) (f : Fronts s) (ss : List Digest) :
    Fin (count s ss.length) → GF128 :=
  Fin.append (Fin.append y f) (fun i => (ss.flatMap digestFields).get (i.cast (digest_count ss).symm))

theorem bundle_bytes (y : Fin s.queries → GF128) (f : Fronts s) (ss : List Digest) :
    Entry.fields (List.ofFn (bundle y f ss)) =
      Entry.fields (List.ofFn y) ++ Entry.fields (List.ofFn f) ++ ss.flatMap Entry.rootBytes := by
  have last : List.ofFn (fun i : Fin (2*ss.length) =>
      (ss.flatMap digestFields).get (i.cast (digest_count ss).symm)) = ss.flatMap digestFields := by
    rw [List.ofFn_congr (digest_count ss).symm]
    exact List.ofFn_get _
  rw [bundle,List.ofFn_fin_append,List.ofFn_fin_append,last,← digest_bytes]
  simp only [Entry.fields,List.flatMap_append]

def first (n : ℕ) (u : Fin (count s n) → GF128) (i : Fin s.queries) :=
  u (Fin.castAdd (2*n) (Fin.castAdd (s.queries*stride s) i))

theorem first_eq (y : Fin s.queries → GF128) (f : Fronts s) (ss : List Digest) :
    first ss.length (bundle y f ss) = y := by
  funext i
  simp only [first,bundle,Fin.append_left]

end Opening
end Ironwood.Boundary.Simulator.Flow
