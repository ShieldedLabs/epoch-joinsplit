import Boundary.Authentication
import Boundary.Equations
import Boundary.Program
import Privacy.RSView

/-! Honest Merkle commitments. Hash once on the shared compression oracle,
then prune the cached tree after the verifier chooses its sample. -/
noncomputable section
namespace Review.OuterProof
open DriftLab Binary FiatShamir.Blake3 Ironwood Outer Inner Commitment Projection
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

inductive Tree : ℕ → Type
  | leaf (d : Digest) : Tree 0
  | node {n} (d : Digest) (l r : Tree n) : Tree (n+1)

namespace Tree
variable {n : ℕ} {J V : Type}

def digest : {n : ℕ} → Tree n → Digest
  | _, .leaf d | _, .node d .. => d

def build (iv : Digest) (leafHash : ℕ → Algo Answer Digest) : (n : ℕ) → ℕ → Algo Answer (Tree n)
  | 0, i => (leafHash i).bind fun d => .done (.leaf d)
  | n+1, i =>
    (build iv leafHash n i).bind fun l =>
    (build iv leafHash n (i + 2^n)).bind fun r =>
    (compress (iv,(l.digest,r.digest),0,64,4)).bind fun d => .done (.node d l r)

variable (pos : J → ℕ)

/-- An untouched subtree supplies exactly one digest. -/
def prune : {n : ℕ} → Tree n → ℕ → Proof J n
  | _, .leaf d, i => if h : ∃ j, pos j = i then .leaf h.choose else .hidden d
  | n+1, .node d l r, i =>
    if ∃ j, i ≤ pos j ∧ pos j < i + 2^(n+1) then
      .branch (prune l i) (prune r (i + 2^n))
    else .hidden d

theorem opened (inj : Function.Injective pos) (t : Tree n) (i : ℕ) (j : J)
    (lo : i ≤ pos j) (hi : pos j < i + 2^n) :
    (t.prune pos i).opening i (pos j) = some j := by
  induction t generalizing i with
  | leaf =>
    have eq : pos j = i := by simp at hi; omega
    have hit : ∃ k, pos k = i := ⟨j,eq⟩
    rw [prune,dite_eq_left hit,Proof.opening,ite_eq_left eq,inj (hit.choose_spec.trans eq.symm)]
  | @node n d l r left right =>
    rw [prune,ite_eq_left (show ∃ k, i ≤ pos k ∧ pos k < i + 2^(n+1) from ⟨j,lo,hi⟩),
      Proof.opening]
    split
    · exact left _ lo (by assumption)
    · exact right _ (by omega) (by rw [pow_succ] at hi; omega)

theorem rehash (fmt : Layout V) (v : ℕ → V) (h : History) (t : Tree n) (i : ℕ)
    (built : (build fmt.iv (fun j => fmt.hash j (v j)) n i).replay h = some t) :
    (((t.prune pos i).map (v ∘ pos)).hash fmt i).replay h = some t.digest := by
  induction n generalizing i with
  | zero =>
    simp only [build,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay,Option.some.injEq] at built
    obtain ⟨d,leaf,rfl⟩ := built
    rw [prune]
    split
    · rename_i found
      simpa only [Proof.map,Proof.hash,Function.comp_apply,found.choose_spec,digest] using leaf
    · rfl
  | succ n ih =>
    simp only [build,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay,Option.some.injEq] at built
    obtain ⟨l,left,r,right,d,hash,rfl⟩ := built
    rw [prune]
    split
    · simp only [Proof.map,Proof.hash,Algo.replay_bind,ih _ _ left,ih _ _ right,
        Option.bind_some,digest]
      exact hash
    · rfl

end Tree

open Boundary Ironwood.Privacy.RS.Concrete

variable {s : Schedule} {n : ℕ} (id : BitVec 16) (width : 2^s.shape.depth = n*4)
  (v : s.Position → Cube s.shape.depth GF128)

/-- The sender uses just the raw branch. No sample is needed to commit. -/
def commit := scope .raw (Tree.build LaneCodec.iv
  (fun i => (LaneCodec.layout id _ n width).hash i (if h : i < s.positions then v ⟨i,h⟩ else 0)) s.logN 0)

variable (t : Tree s.logN) (pos : Fin s.queries ↪ s.Position)

def reveal : Opening GF128 s :=
  ⟨fun j i => v (pos j) i.val, t.prune (fun j => (pos j).val) 0⟩

/-- No collision or freshness hypothesis is needed for honest authentication.
The log can include all later queries. -/
theorem authentic (h : Online.Log) (built : (commit id width v).replay h = some t)
    (path : Path GF128 s.shape.depth 0) :
    (scope .raw (authenticate id width (reveal v t pos) t.digest path pos
      (fun j => path.apply (v (pos j)) Fin.elim0))).replay h = some True ↔ coefficient path ≠ 0 := by
  constructor
  · intro pass
    rw [scope_replay,authenticate_eq,Opening.check,Algo.replay_bind,Option.bind_eq_some_iff] at pass
    obtain ⟨_,_,out⟩ := pass
    rw [Algo.replay,Option.some.injEq,eq_iff_iff,iff_true] at out
    exact out.2.1
  intro ok
  rw [commit,scope_replay] at built
  rw [scope_replay,authenticate_eq,Opening.check]
  let idx := fun j => (pos j).val
  let table := fun i => if h : i < s.positions then v ⟨i,h⟩ else 0
  have restore_eq : (fun j => restore path (path.apply (v (pos j)) Fin.elim0)
      ((reveal v t pos).sent j)) = table ∘ idx := by
    funext j
    rw [Function.comp_apply,show table (idx j) = v (pos j) from dite_eq_left (pos j).isLt]
    exact roundtrip path ok _
  have all : ∀ j, (reveal v t pos).tree.opening 0 (pos j).val = some j :=
    fun j => Tree.opened idx (fun _ _ e => pos.injective (Fin.ext e)) t 0 j
      (Nat.zero_le _) (by rw [zero_add]; exact (pos j).isLt)
  simp only [restore_eq,Algo.replay_bind]
  rw [show (((reveal v t pos).tree.map (table ∘ idx)).hash _ 0).replay _ = some t.digest
    from Tree.rehash idx _ _ _ _ _ built]
  exact congrArg some (eq_true ⟨rfl,ok,all⟩)

/-- Use the public encoder for each lane of a committed table. -/
def encoded (s : Schedule) (t : Table GF128 s.shape.m s.shape.depth)
    (i : s.Position) : Cube s.shape.depth GF128 := fun j => encode (t j) i.val

variable (fits : s.shape.m ≤ s.logN) (small : s.logN ≤ 64)
include fits small

/-- Every position in a privacy tree uses the sender's lane encoding. -/
theorem encodedAt (c : Coins s) (input : Input s) (w : Composition.Word)
    (code : c.code = RS.Additive.code (s := s) (RS.domain s small) fits)
    (i : s.Position) :
    encoded s (input w) i = leaves c.code input w ((addr s.logN).symm i) := by
  funext k
  change encode (input w k) i.val =
    c.code.encode (input w k) (addr s.logN ((addr s.logN).symm i))
  rw [encode_eq fits small,code]
  exact congrArg (fun i : s.Position =>
    (RS.Additive.code (s := s) (RS.domain s small) fits).encode (input w k) i)
    ((addr s.logN).apply_symm_apply i).symm

/-- The field disclosure in the privacy game opens exactly these leaves. -/
theorem disclosed (c : Coins s) (input : Input s) (w : Composition.Word)
    (code : c.code = RS.Additive.code (s := s) (RS.domain s small) fits)
    (j : Fin s.queries) : encoded s (input w) (c.sample j) = (disclose c input w).1 j :=
  encodedAt fits small c input w code (c.sample j)

/-- Folding the leaf gives the encoding of the projected column. -/
theorem projected (u : Table GF128 s.shape.m s.shape.depth)
    (path : Path GF128 s.shape.depth 0) (i : s.Position) :
    path.apply (encoded s u i) Fin.elim0 = encode (path.apply u Fin.elim0) i.val := by
  let code := RS.Additive.code (s := s) (RS.domain s small) fits
  let view := s.view code.encode (fun i => some (encoded s u i))
  have initial : i ∈ view.support .start u := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,congrArg some (funext fun j => encode_eq fits small (u j) i)⟩
  have hit := (Finset.mem_filter.mp (view.support_path path u initial)).2
  rw [encode_eq fits small _ i]
  exact congrFun (Option.some.inj hit) Fin.elim0

theorem columnAuthentic (u : Table GF128 s.shape.m s.shape.depth)
    (h : Online.Log) (path : Path GF128 s.shape.depth 0) (column : Table GF128 s.shape.m 0)
    (folded : path.apply u = column) (built : (commit id width (encoded s u)).replay h = some t) :
    (scope .raw (authenticate id width (reveal (encoded s u) t pos) t.digest path pos
      (fun j => encode (column Fin.elim0) (pos j).val))).replay h = some True ↔
      coefficient path ≠ 0 := by
  subst column
  simpa only [projected fits small] using authentic id width (encoded s u) t pos h built path

end Review.OuterProof
