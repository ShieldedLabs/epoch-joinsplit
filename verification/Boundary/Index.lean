import Ironwood.Commitment.TreeLog

/-! Index the producer of each Merkle digest in one pass over the typed log.
Each insertion follows 256 bits. A later entry overwrites an earlier one,
matching the reference lookup even on histories with collisions. -/
namespace Ironwood.Boundary.Index
open DriftLab.FiatShamir.Blake3 Commitment

private def bits {n : ℕ} (x : BitVec n) := List.ofFn fun i : Fin n => x.getLsbD i.val

private theorem bits_eq {n : ℕ} {x y : BitVec n} : bits x = bits y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg _⟩
  exact BitVec.eq_of_getLsbD_eq fun i hi => congrFun (List.ofFn_injective h) ⟨i,hi⟩

private theorem split_eq {m n : ℕ} {x y : BitVec m} {a b : BitVec n} :
    x ++ a = y ++ b ↔ x = y ∧ a = b := by
  refine ⟨fun h => ⟨?_,?_⟩,by rintro ⟨rfl,rfl⟩; rfl⟩
  · simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' n m) h
  · simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 n) h

private def pack (x : Digest) := x.1 ++ x.2

inductive Trie where
  | empty
  | node (value : Option Key) (zero one : Trie)

namespace Trie

def value : Trie → Option Key
  | .empty => none
  | .node v _ _ => v

def child (b : Bool) : Trie → Trie
  | .empty => .empty
  | .node _ l r => if b then r else l

def read (t : Trie) : List Bool → Option Key
  | [] => t.value
  | b :: bs => (t.child b).read bs

def write (t : Trie) (key : Key) : List Bool → Trie × ℕ
  | [] => (.node (some key) (t.child false) (t.child true),0)
  | b :: bs =>
    let (u,n) := (t.child b).write key bs
    (if b then .node t.value (t.child false) u else .node t.value u (t.child true),n+1)

theorem edges (t : Trie) (key : Key) (p : List Bool) :
    (t.write key p).2 = p.length := by
  induction p generalizing t with
  | nil => rfl
  | cons b bs ih => simp [write,ih]

theorem get_write (t : Trie) (key : Key) (p q : List Bool) :
    (t.write key p).1.read q = if p = q then some key else t.read q := by
  induction p generalizing t q with
  | nil => cases q with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  | cons b bs ih =>
    cases q with
    | nil => cases b <;> simp [write,read,value]
    | cons a as => cases a <;> cases b <;> simp [write,read,child,ih]

@[simp] theorem empty_read (p : List Bool) : (empty : Trie).read p = none := by
  induction p <;> simp_all [read,child,value]
end Trie

structure Reverse where
  trie : Trie := .empty
  edges : ℕ := 0

def add (t : Reverse) (e : DriftLab.Entry Answer) : Reverse :=
  if isTree e.input then
    let (trie,n) := t.trie.write e.input (bits (pack e.output.1))
    ⟨trie,t.edges + n⟩
  else t

def build (l : History) : Reverse := l.foldl add {}

def Reverse.producer (t : Reverse) (d : Digest) := t.trie.read (bits (pack d))

private theorem append (l : History) (e : DriftLab.Entry Answer) :
    build (l ++ [e]) = add (build l) e := by simp [build]

theorem edges (l : History) : (build l).edges = 256 * (treeLog l).length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have width (d : Digest) : (bits (pack d)).length = 256 := by
      rw [bits,List.length_ofFn]
    rw [append]
    unfold treeLog at ih ⊢
    by_cases h : isTree e.input = true <;>
      simp [add,h,Trie.edges,width,List.filter_append,Nat.mul_add,ih]

theorem producer (l : History) (d : Digest) :
    (build l).producer d = Commitment.producer (treeLog l) d := by
  induction l using List.reverseRecOn with
  | nil => simp [build,Reverse.producer,treeLog,Commitment.producer]
  | append_singleton l e ih =>
    rw [append]
    have ext : treeLog (l ++ [e]) = treeLog l ++
        (if isTree e.input then [e] else []) := by
      simp [treeLog,List.filter_append,List.filter_cons]
    rw [ext]
    by_cases h : isTree e.input = true
    · have eq : bits (pack e.output.1) = bits (pack d) ↔ d = e.output.1 := by
        rw [bits_eq,pack,pack,split_eq,← Prod.ext_iff,eq_comm]
      simp only [Reverse.producer,add,h,ite_true,Trie.get_write,eq,Commitment.producer] at ih ⊢
      rw [ih]; simp
    · simpa [add,h] using ih

end Ironwood.Boundary.Index
