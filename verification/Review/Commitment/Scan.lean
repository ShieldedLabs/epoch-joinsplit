import Review.Commitment.Raw
import Ironwood.Commitment.Leaf

/-! After the observer has finished, run the hidden leaf prefixes on
the same compression oracle. A safe extended log certifies that any
chaining value used by the observer was already explained at its cut. -/
noncomputable section
namespace Review.Raw
open Drift FiatShamir.Blake3 Ironwood Commitment Finset
open scoped Classical BigOperators
set_option maxRecDepth 5000

variable {A I : Type} (t : Oracle)

theorem replayLater (p : Algo Answer A) {h l : History} (before : h <+: l)
    {a : A} (ran : p.replay h = some a) : p.replay l = some a := by
  obtain ⟨u,rfl⟩ := before
  induction p with
  | done => exact ran
  | query k next ih =>
    rw [Algo.replay,Option.bind_eq_some_iff] at ran
    obtain ⟨b,hit,rest⟩ := ran
    rw [Algo.replay,Log.lookup_append,hit]
    exact ih b rest

theorem fixed {iv : Digest} {h l : History} (ok : Safe iv l) (before : h <+: l)
    (e : Entry Answer) (mem : e ∈ h) : Fixed h l e.input.1 := by
  have old : Safe iv h := by
    obtain ⟨u,rfl⟩ := before
    induction u using List.reverseRecOn with
    | nil => simpa using ok
    | append_singleton u a ih =>
      rw [← List.append_assoc] at ok
      exact ih ok.split.1
  exact ok.follow before (old.here e mem) _ (.inl rfl)

variable (p : I → Algo Answer Digest)

def scan : List I → Algo Answer Unit
  | [] => .done ()
  | i :: is => (p i).bind fun _ => scan is

theorem scanned (xs : List I) (h : History) (ok : Agrees t h) (i : I) (mem : i ∈ xs) :
    (p i).replay (trace t (scan p xs) h) = some (eval t (p i)) := by
  induction xs generalizing h with
  | nil => cases mem
  | cons j js ih =>
    rw [scan,trace_bind]
    obtain ⟨agree,_,seen⟩ := ran t (p j) h ok
    rcases List.mem_cons.mp mem with rfl|tail
    · exact replayLater _ (extendsLog _ _ _) seen
    · exact ih _ agree tail

theorem scanLength (xs : List I) (h : History) (size : I → ℕ)
    (limit : ∀ i l, (trace t (p i) l).length ≤ l.length + size i) :
    (trace t (scan p xs) h).length ≤ h.length + (xs.map size).sum := by
  induction xs generalizing h with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    rw [scan,trace_bind,List.map_cons,List.sum_cons]
    exact (ih _).trans (by have := limit j h; omega)

theorem hashLength (iv : Digest) (c : BitVec 64) (n : ℕ) (last : Bool)
    (bs : Fin n → Block) (h : History) :
    (trace t (Blocks.hash Leaf.flags iv c n last bs) h).length ≤ h.length + n := by
  induction n generalizing last with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Blocks.hash,trace_bind]
    specialize ih false (Fin.init bs)
    generalize trace t (Blocks.hash Leaf.flags iv c n false (Fin.init bs)) h = l at *
    unfold trace compress
    rw [Drift.Table.play]
    split <;> simp only [Drift.Table.play,List.length_append,List.length_singleton] <;> omega

def fee (n : ℕ) : ℝ := 2 * ((n:ℝ) * (n + (1:ℝ))) / 2^256

def bad (iv : Digest) (h : History) : ℝ := if Safe iv h then 0 else 1

theorem unsafeBound (iv : Digest) (g : Algo Answer A) (h : History) (clean : h.Clean) (n : ℕ)
    (limit : ∀ u, (trace u g h).length ≤ n) :
    (𝔼 u : Oracle, bad iv (trace (fill h u) g h)) ≤ bad iv h + fee n := by
  have drift := Algo.bound_from (guard_drift iv) g h clean (fun l _ => bad iv l)
    (fun _ _ _ _ => le_rfl)
  rw [law,law] at drift
  refine drift.trans ((sub_le_self _ (by unfold cost; positivity)).trans (add_le_add_right ?_ _))
  apply expect_le univ_nonempty
  intro u _
  have le : ((trace (fill h u) g h).length : ℝ) ≤ n := by exact_mod_cast limit _
  dsimp only [cost,fee]
  gcongr

end Review.Raw
