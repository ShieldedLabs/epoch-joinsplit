module

public import Ironwood.Commitment.Leaf

/-!
A parsed multiproof is a sparse binary tree. A hidden subtree costs one
digest. An expanded parent is checked once for all the openings below it.
The extractor takes no proof or sample as input.
-/

@[expose] public section
noncomputable section
namespace Ironwood.Commitment
open DriftLab FiatShamir.Blake3

inductive Proof (α : Type) : ℕ → Type
  | hidden {n} (digest : Digest) : Proof α n
  | leaf (value : α) : Proof α 0
  | branch {n} (left right : Proof α n) : Proof α (n+1)

variable {α : Type} {n : ℕ} (s : Layout α)

/-- The base is the absolute position of the leftmost leaf. -/
def Proof.hash : {height : ℕ} → Proof α height → ℕ → Algo Answer Digest
  | _, .hidden d, _ => .done d
  | _, .leaf x, base => s.hash base x
  | n+1, .branch left right, base =>
    (left.hash base).bind fun a =>
    (right.hash (base + 2^n)).bind fun b =>
      compress (s.iv, (a,b), 0, 64, 4)

def Proof.opening : {height : ℕ} → Proof α height → ℕ → ℕ → Option α
  | _, .hidden _, _, _ => none
  | _, .leaf x, base, i => if i = base then some x else none
  | n+1, .branch left right, base, i =>
    let mid := base + 2^n
    if i < mid then left.opening base i else right.opening mid i

/-- Fill the slots of a sparse proof without changing any hidden sibling. -/
def Proof.map {β : Type} (f : α → β) : {n : ℕ} → Proof α n → Proof β n
  | _, .hidden d => .hidden d
  | _, .leaf x => .leaf (f x)
  | _, .branch a b => .branch (a.map f) (b.map f)

theorem Proof.opening_map {β : Type} (f : α → β) (p : Proof α n) (base i : ℕ) :
    (p.map f).opening base i = (p.opening base i).map f := by
  induction p generalizing base with
  | hidden => rfl
  | leaf => simp only [map, opening]; split <;> rfl
  | branch _ _ left right =>
    simp only [map, opening]
    split <;> [apply left; apply right]

/-- Follow just one path in the prefix. Reject malformed parent keys. -/
def extract (h : History) : ℕ → Digest → ℕ → ℕ → Option α
  | 0, d, base, i => if i = base then s.read h base d else none
  | n+1, d, base, i => do
    let (cv, (a,b), ctr, len, tag) ← producer h d
    guard (cv = s.iv ∧ ctr = 0 ∧ len = 64 ∧ tag = 4)
    let mid := base + 2^n
    if i < mid then extract h n a base i else extract h n b mid i

theorem Proof.recover {h l : History} (ok : Safe s.iv l) (cut : h <+: l)
    {p : Proof α n} {d : Digest} {base i : ℕ} {x : α}
    (fixed : Fixed h l d) (run : (p.hash s base).replay l = some d)
    (opened : p.opening base i = some x) : extract s h n d base i = some x := by
  induction p generalizing base d with
  | hidden => simp [opening] at opened
  | leaf y =>
    simp only [opening, ite_eq_iff, Option.some.injEq,
      reduceCtorEq, and_false, or_false] at opened
    obtain ⟨rfl,rfl⟩ := opened
    simpa [extract] using s.recover ok cut fixed (i := i) (x := y) run
  | @branch n left right ih₁ ih₂ =>
    simp only [hash, Algo.replay_bind, Option.bind_eq_some_iff] at run
    obtain ⟨a,ha,b,hb,parent⟩ := run
    obtain ⟨key,child⟩ := fixed.peel ok cut parent
    rw [opening] at opened
    rw [extract, key]
    by_cases side : i < base + 2^n
    · simp only [side, ite_true] at opened
      simpa [guard, side] using ih₁ (child a (.inr (.inl rfl))) ha opened
    · simp only [side, ite_false] at opened
      simpa [guard, side] using ih₂ (child b (.inr (.inr rfl))) hb opened

/-- A root and the log strictly before its entry query. -/
structure Root where
  prior : History
  digest : Digest

namespace Root
variable (r : Root)

def bound (l : History) : Prop :=
  ∃ e : Entry Answer, ∃ t, l = r.prior ++ [e] ++ t ∧ e.input.2.1.1 = r.digest

def word (height : ℕ) (i : Fin (2^height)) : Option α :=
  extract s r.prior height r.digest 0 i.val

/-- One event covers all prefixes, layouts, heights, proofs and positions. -/
theorem authentic {l : History} (ok : Safe s.iv l) (bound : r.bound l)
    {p : Proof α n} (run : (p.hash s 0).replay l = some r.digest)
    {i : Fin (2^n)} {x : α} (opened : p.opening 0 i.val = some x) :
    r.word s n i = some x := by
  obtain ⟨e,t,rfl,eq⟩ := bound
  have cut : r.prior <+: r.prior ++ [e] ++ t := ⟨[e] ++ t, (List.append_assoc ..).symm⟩
  exact Proof.recover s ok cut (ok.pin (.inr (.inl eq.symm))) run opened

end Root
end Ironwood.Commitment
