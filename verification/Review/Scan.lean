import Review.Raw
import Ironwood.Commitment.Leaf

/-! After the observer has finished, run the hidden leaf prefixes on
the same compression oracle. A safe extended log certifies that any
chaining value used by the observer was already explained at its cut. -/
noncomputable section
namespace Review.Raw
open DriftLab FiatShamir.Blake3 Ironwood Commitment Finset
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
    rw [Table.play]
    split <;> simp only [Table.play,List.length_append,List.length_singleton] <;> omega

def fee (n : ℕ) : ℝ := 2 * ((n:ℝ) * (n + (1:ℝ))) / 2^256

theorem unsafeBound (iv : Digest) (g : Algo Answer A) (n : ℕ)
    (limit : ∀ u, (trace u g).length ≤ n) :
    (𝔼 u : Oracle, if ¬Safe iv (trace u g) then (1:ℝ) else 0) ≤ fee n := by
  have h := Commitment.failure iv g
  unfold Algo.prob at h
  rw [law,law] at h
  refine le_trans ?_ (h.trans (expect_le univ_nonempty ?_))
  · apply expect_le_expect
    intro u _
    by_cases ok : Safe iv (trace u g) <;> simp [ok]
  intro u _
  have le : ((trace u g).length : ℝ) ≤ n := by exact_mod_cast limit u
  dsimp only [cost,fee]
  gcongr

end Review.Raw
