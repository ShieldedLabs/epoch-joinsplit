import Boundary.Recovery

/-! A single pass over the original history builds both lookup directions.
Count radix edges traversed during construction. -/
namespace Ironwood.Boundary.Index
open Security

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
private def path (k : Key) :=
  let (cv,(a,b),counter,len,flags) := k
  bits (pack cv ++ pack a ++ pack b ++ counter ++ len ++ flags)

private theorem path_eq {x y : Key} : path x = path y ↔ x = y := by
  rcases x with ⟨cv,⟨a,b⟩,ctr,n,f⟩
  rcases y with ⟨cv',⟨a',b'⟩,ctr',n',f'⟩
  simp only [path,bits_eq,pack,split_eq,Prod.mk.injEq,← Prod.ext_iff,and_assoc]

inductive Trie (α : Type) where
  | empty
  | node (value : Option α) (zero one : Trie α)

namespace Trie
variable {α : Type}

def value : Trie α → Option α
  | .empty => none
  | .node v _ _ => v

def child (b : Bool) : Trie α → Trie α
  | .empty => .empty
  | .node _ l r => if b then r else l

def read (t : Trie α) : List Bool → Option α
  | [] => t.value
  | b :: bs => (t.child b).read bs

def write (t : Trie α) (f : Option α → Option α) : List Bool → Trie α × ℕ
  | [] => (.node (f t.value) (t.child false) (t.child true),0)
  | b :: bs =>
    let (u,n) := (t.child b).write f bs
    (if b then .node t.value (t.child false) u else .node t.value u (t.child true),n+1)

theorem edges (t : Trie α) (f : Option α → Option α) (p : List Bool) :
    (t.write f p).2 = p.length := by
  induction p generalizing t with
  | nil => rfl
  | cons b bs ih => simp [write,ih]

theorem get_write (t : Trie α) (f : Option α → Option α) (p q : List Bool) :
    (t.write f p).1.read q = if p = q then f (t.read q) else t.read q := by
  induction p generalizing t q with
  | nil => cases q with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  | cons b bs ih =>
    cases q with
    | nil => cases b <;> simp [write,read,value]
    | cons a as => cases a <;> cases b <;> simp [write,read,child,ih]

@[simp] theorem empty_read (p : List Bool) : (empty : Trie α).read p = none := by
  induction p <;> simp_all [read,child,value]
end Trie

structure Tables where
  forward : Trie Answer := .empty
  reverse : Trie Key := .empty
  edges : ℕ := 0

def add (t : Tables) (e : Key × Answer) : Tables :=
  let fw := t.forward.write (fun old => some (old.getD e.2)) (path e.1)
  if Commitment.isTree e.1 then
    let rv := t.reverse.write (fun _ => some e.1) (bits (pack e.2.1))
    ⟨fw.1,rv.1,t.edges+fw.2+rv.2⟩
  else ⟨fw.1,t.reverse,t.edges+fw.2⟩

def build (l : History) : Tables := l.foldl add {}

def Tables.lookup (t : Tables) (k : Key) := t.forward.read (path k)
def Tables.producer (t : Tables) (d : Digest) := t.reverse.read (bits (pack d))

theorem edges (l : History) : (build l).edges ≤ 1152 * l.length := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l e ih =>
    rw [show build (l ++ [e]) = add (build l) e by simp [build],List.length_append]
    dsimp only [add]
    split <;> simp only [Trie.edges,path,bits,pack,List.length_ofFn,List.length_singleton] <;> omega

theorem lookup (l : History) (k : Key) : (build l).lookup k = Security.lookup l k := by
  induction l using List.reverseRecOn with
  | nil => simp [build,Tables.lookup,Security.lookup]
  | append_singleton l e ih =>
    rw [show build (l ++ [e]) = add (build l) e by simp [build]]
    have f : (add (build l) e).forward =
        ((build l).forward.write (fun old => some (old.getD e.2)) (path e.1)).1 := by
      by_cases h : Commitment.isTree e.1 = true <;> simp [add,h]
    simp only [Tables.lookup,f,Trie.get_write,path_eq]
    unfold Tables.lookup Security.lookup at ih
    rw [ih,Security.lookup,List.findSome?_append]
    cases (l.findSome? fun e => if e.1 = k then some e.2 else none) <;> simp

theorem producer (l : History) (d : Digest) :
    (build l).producer d = Commitment.producer (Raw.treeCalls l) d := by
  induction l using List.reverseRecOn with
  | nil => simp [build,Tables.producer,Raw.treeCalls,Raw.entries,Commitment.treeLog,Commitment.producer]
  | append_singleton l e ih =>
    rw [show build (l ++ [e]) = add (build l) e by simp [build]]
    have ext : Raw.treeCalls (l ++ [e]) = Raw.treeCalls l ++
        (if Commitment.isTree e.1 then [⟨e.1,e.2⟩] else []) := by
      simp [Raw.treeCalls,Raw.entries,Commitment.treeLog,List.filter_append,List.filter_cons]
    rw [ext]
    by_cases h : Commitment.isTree e.1 = true
    · have eq : bits (pack e.2.1) = bits (pack d) ↔ d = e.2.1 := by
        rw [bits_eq,pack,pack,split_eq,← Prod.ext_iff,eq_comm]
      simp only [Tables.producer,add,h,ite_true,Trie.get_write,eq,Commitment.producer] at ih ⊢
      rw [ih]; simp
    · simpa [Tables.producer,add,h] using ih

end Ironwood.Boundary.Index
