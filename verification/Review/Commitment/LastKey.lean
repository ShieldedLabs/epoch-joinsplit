import Review.Commitment.Swap
import Review.Commitment.Scan

/-! Hide the final compression answer of each unopened leaf.
The flag separates these calls from their own prefixes and the counters
distinguish positions. No independence of different leaf contents is needed. -/
noncomputable section
namespace Review.Raw
open Drift FiatShamir.Blake3 Ironwood Commitment Finset
open scoped Classical BigOperators
set_option maxRecDepth 5000

structure Leaves (I : Type) where
  iv : Digest
  counter : I → BitVec 64
  distinct : Function.Injective counter
  prior : I → ℕ

namespace Leaves
variable {I R : Type} (s : Leaves I)

abbrev Data := ∀ i, Fin (s.prior i + 1) → Block

def front (x : s.Data) (i : I) :=
  Blocks.hash Leaf.flags s.iv (s.counter i) (s.prior i) false (Fin.init (x i))

def key (x : s.Data) (t : Oracle) (i : I) : Key :=
  (eval t (s.front x i), x i (Fin.last _),s.counter i,64,Leaf.flags (s.prior i) true)

theorem digest (x : s.Data) (t : Oracle) (i : I) :
    eval t (Blocks.hash Leaf.flags s.iv (s.counter i) (s.prior i + 1) true (x i)) =
      (t (s.key x t i)).1 := by
  rw [Blocks.hash,bind]
  rfl

private theorem frontStable (t u : Oracle)
    (same : ∀ k : Key, ∀ n, k.2.2.2.2 = Leaf.flags n false → u k = t k)
    (c : BitVec 64) (n : ℕ) (b : Fin n → Block) :
    eval u (Blocks.hash Leaf.flags s.iv c n false b) =
    eval t (Blocks.hash Leaf.flags s.iv c n false b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Blocks.hash,bind,bind,ih]
    simp only [compress,eval]
    exact congrArg Prod.fst (same _ n rfl)

def slots (x : s.Data) : Slots I where
  key := s.key x
  distinct _ _ _ eq := s.distinct (congrArg (fun k => k.2.2.1) eq)
  stable t u keep := by
    have agree (k : Key) (n : ℕ) (h : k.2.2.2.2 = Leaf.flags n false) : u k = t k := by
      apply keep
      rintro ⟨i,rfl⟩
      change Leaf.flags (s.prior i) true = Leaf.flags n false at h
      unfold Leaf.flags at h
      split_ifs at h <;> contradiction
    funext i
    unfold key front
    rw [frontStable s t u agree]

/-- The observer's log alone predicts the entire leaf if its last key
occurs and the post-observation scan has a safe compression history. -/
def Predicts (h : History) (k : Key) (x : s.Data) :=
  ∃ i, s.counter i = k.2.2.1 ∧
    Blocks.read Leaf.flags s.iv (s.counter i) h (s.prior i) false k.1 = some (Fin.init (x i)) ∧
    x i (Fin.last _) = k.2.1

theorem unique (h : History) (k : Key) (x : R → s.Data)
    (inj : ∀ i, Function.Injective fun r => x r i)
    {r u : R} (a : s.Predicts h k (x r)) (b : s.Predicts h k (x u)) : r = u := by
  obtain ⟨i,ai,head,last⟩ := a
  obtain ⟨j,aj,other,tail⟩ := b
  obtain rfl := s.distinct (ai.trans aj.symm)
  apply inj i
  dsimp only
  have eq := Option.some.inj (head.symm.trans other)
  exact (Fin.snoc_init_self _).symm.trans (by rw [eq,last,← tail,Fin.snoc_init_self])

variable [Fintype I]

def check (x : s.Data) := scan (s.front x) univ.toList

def extra := ∑ i, s.prior i

theorem size (t : Oracle) (x : s.Data) (h : History) :
    (trace t (s.check x) h).length ≤ h.length + s.extra := by
  have bound := scanLength t (s.front x) univ.toList h s.prior
    (fun i l => hashLength t s.iv (s.counter i) (s.prior i) false _ l)
  simpa only [check,extra,Finset.sum_map_toList] using bound

theorem predict (t : Oracle) (x : s.Data) (h : History) (ok : Agrees t h)
    (safe : Safe s.iv (trace t (s.check x) h)) (hit : (s.slots x).hit t h) :
    ∃ e ∈ h, s.Predicts h e.input x := by
  obtain ⟨e,mem,i,eq⟩ := hit
  change s.key x t i = e.input at eq
  refine ⟨e,mem,?_⟩
  have cut := extendsLog t (s.check x) h
  have known := fixed safe cut e mem
  rw [← eq] at known ⊢
  refine ⟨i,rfl,?_,rfl⟩
  exact Blocks.recover _ _ _ safe cut known
    (scanned t (s.front x) univ.toList h ok i (by simp))

end Leaves
end Review.Raw
