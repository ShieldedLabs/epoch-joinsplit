module

public import Ironwood.Commitment.History
public import Mathlib.Data.Fin.Tuple.Basic

/-! The same inverse reads Merkle leaves and the public Fiat–Shamir header.
Compression runs forwards. Inversion must reach the specified starting state
after exactly the prescribed blocks, with the correct flags at each step. -/

@[expose] public section
noncomputable section
namespace Ironwood.Commitment
open DriftLab FiatShamir.Blake3

namespace Blocks
variable (flags : ℕ → Bool → BitVec 32) (iv : Digest) (counter : BitVec 64)

def hash : (n : ℕ) → Bool → (Fin n → Block) → Algo Answer Digest
  | 0, _, _ => .done iv
  | n+1, last, bs =>
    (hash n false (Fin.init bs)).bind fun cv =>
      compress (cv, bs (Fin.last n), counter, 64, flags n last)

def read (h : History) : (n : ℕ) → Bool → Digest → Option (Fin n → Block)
  | 0, _, d => if d = iv then some Fin.elim0 else none
  | n+1, last, d => do
    let (cv, b, ctr, len, tag) ← producer h d
    guard (ctr = counter ∧ len = 64 ∧ tag = flags n last)
    let prev ← read h n false cv
    return Fin.snoc prev b

theorem recover {h l : History} {guardIV : Digest} (ok : Safe guardIV l) (cut : h <+: l)
    {n : ℕ} {last : Bool} {bs : Fin n → Block} {d : Digest}
    (fixed : Fixed h l d) (run : (hash flags iv counter n last bs).replay l = some d) :
    read flags iv counter h n last d = some bs := by
  induction n generalizing d last with
  | zero =>
    obtain rfl : iv = d := Option.some.inj run
    simpa [read] using (Subsingleton.elim (Fin.elim0 : Fin 0 → Block) bs)
  | succ n ih =>
    rw [hash, Algo.replay_bind, Option.bind_eq_some_iff] at run
    obtain ⟨cv,prev,step⟩ := run
    obtain ⟨key,earlier⟩ := fixed.peel ok cut step
    have init := ih (earlier cv (.inl rfl)) prev
    simp [read, key, init, guard, Fin.snoc_init_self]

end Blocks

def Leaf.flags (i : ℕ) (last : Bool) : BitVec 32 :=
  (if i = 0 then 1 else 0) + (if last then 2 else 0)

/-- Stage-specific data. The packing equivalence fixes the order of
    field elements in a leaf independently of the authentication tree. -/
structure Layout (α : Type) where
  iv : Digest
  stage : BitVec 16
  blocks : ℕ
  pack : α ≃ (Fin blocks → Block)

namespace Layout
variable {α : Type} (s : Layout α)

def counter (i : ℕ) : BitVec 64 := s.stage ++ BitVec.ofNat 48 i

def hash (i : ℕ) (x : α) :=
  Blocks.hash Leaf.flags s.iv (s.counter i) s.blocks true (s.pack x)

def read (h : History) (i : ℕ) (d : Digest) :=
  (Blocks.read Leaf.flags s.iv (s.counter i) h s.blocks true d).map s.pack.symm

theorem recover {h l : History} (ok : Safe s.iv l) (cut : h <+: l)
    {i : ℕ} {x : α} {d : Digest} (fixed : Fixed h l d)
    (run : (s.hash i x).replay l = some d) : s.read h i d = some x := by
  rw [read, Blocks.recover Leaf.flags s.iv (s.counter i) ok cut fixed run, Option.map_some,
    Equiv.symm_apply_apply]

end Layout
end Ironwood.Commitment
