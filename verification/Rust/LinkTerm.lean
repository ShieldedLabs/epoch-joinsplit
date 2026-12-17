import Rust.FoldedSum
import Rust.Schedule

/-! Read the two suffixes in a retained link. The split skips the
weights already used for probes. The depth skips challenges drawn
before this link entered the running claim. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Inner Ironwood.Verifier.Arithmetic DriftLab.Binary
set_option maxHeartbeats 1200000

def lookup (xs : List F128) (i : ℕ) := xs[i]?.getD 0

def linkTerm (n : ℕ) (rs : List F128) (a : Cube 7 F128) (l : Link) :=
  let r (i : Fin n) := lookup (rs.drop l.depth.val) i.val
  let x (pos : Usize) (j : ℕ) := algebraMap GF64 GF128 (Subspace.value j (evalWord pos.val))
  (List.zipWith (fun pos w => w * foldedValue (x pos) r a)
    l.positions.val (l.weights.val.drop l.split.val)).sum

variable {n : ℕ} {s : Outer.Schedule} {rs : List F128} {l : Link}

theorem linkTerm_eq (a : Cube 7 F128) (small : s.logN < 32)
    (r : Fin n → F128) (folds : rs.drop l.depth.val = List.ofFn r)
    (p : Fin s.queries → s.Position)
    (order : l.positions.val = List.ofFn fun j => Positions.index small (p j))
    (w : Fin s.queries → F128)
    (draw : l.weights.val.drop l.split.val = List.ofFn w) :
    linkTerm n rs a l = ∑ i, w i * foldedValue (atPosition (p i)) r a := by
  unfold linkTerm
  have get : (fun i : Fin n => lookup (rs.drop l.depth.val) i.val) = r := by
    funext i; simp [lookup,folds]
  rw [get,order,draw,← List.sum_ofFn]
  dsimp only
  congr 1
  apply List.ext_getElem
  · simp
  intro k hk hg
  rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn,List.getElem_ofFn]
  rfl

def StoredLink (s : Outer.Schedule) (n : ℕ) (rs : List F128) (l : Link) :=
  l.depth.val + n = rs.length ∧
  ∃ (p : Fin s.queries → s.Position) (small : s.logN < 32) (w : Fin s.queries → F128),
    l.positions.val = List.ofFn (fun j => Positions.index small (p j)) ∧
    l.weights.val.drop l.split.val = List.ofFn w

theorem StoredLink.value {code : outer.encoder.Encoder}
    (table : Table s.shape.m s.logN code.domain) (fits : s.shape.m ≤ s.logN)
    (dim : s.shape.m = n+7) (pos : 0 < s.queries)
    (v : Slice F128) (a : Cube 7 F128) (data : v.val = List.ofFn (a ∘ (Coding.index 7).symm))
    (folds : Slice F128) (h : StoredLink s n folds.val l) :
    l.value code v folds ⦃ z => z = linkTerm n folds.val a l ⦄ := by
  obtain ⟨depth,p,small,w,order,draw⟩ := h
  let r (i : Fin n) := lookup (folds.val.drop l.depth.val) i.val
  have suffix : folds.val.drop l.depth.val = List.ofFn r := by
    apply List.ext_getElem (by rw [List.length_drop,List.length_ofFn]; omega)
    intro i hi hj
    rw [List.getElem_ofFn]
    exact (by simp only [r,lookup,List.getElem?_eq_getElem hi,Option.getD_some])
  have bound : l.split.val ≤ l.weights.val.length := by
    have len := congrArg List.length draw
    rw [List.length_drop,List.length_ofFn] at len
    omega
  rw [dim] at table fits
  rw [linkTerm_eq (s := s) a small r suffix p order w draw]
  exact link_value table small fits v a data l folds r (by omega) suffix p order w bound draw

end Ironwood.Verifier.Rust.Native
