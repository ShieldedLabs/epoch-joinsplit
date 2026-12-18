import Drift.Probability.Proofs.Draw
import Drift.Data.Proofs.BitPath

/-! Finite, lazy oracle experiment for the separate ideal-leaf privacy result.
Only this experiment uses programmed answers. -/
namespace IdealLeaf
open Drift.Probability Drift.Data Finset
open scoped BigOperators Classical

/-- A family of independent typed random oracles indexed by `Idx`. -/
structure Oracles where
  Idx : Type
  In : Idx → Type
  Out : Idx → Type
  dist : (i : Idx) → In i → Draw (Out i)

namespace Oracles

/-- A typed query key `(i, x)`. -/
abbrev Key (O : Oracles) : Type := (i : O.Idx) × O.In i

end Oracles

/-- A randomized, adaptive oracle algorithm over `O` returning `α`. -/
inductive PAlgo (O : Oracles) : Type → Type 1 where
  | pure : {α : Type} → α → PAlgo O α
  | query : {α : Type} → (i : O.Idx) → (x : O.In i) →
      (O.Out i → PAlgo O α) → PAlgo O α
  | sample : {α β : Type} → Draw β → (β → PAlgo O α) → PAlgo O α

namespace PAlgo

variable {O O' : Oracles} {α β : Type}

def bind : PAlgo O α → (α → PAlgo O β) → PAlgo O β
  | .pure a, f => f a
  | .query i x k, f => .query i x (fun y => bind (k y) f)
  | .sample d k, f => .sample d (fun b => bind (k b) f)

instance : Monad (PAlgo O) where
  pure := PAlgo.pure
  bind := PAlgo.bind

def call (i : O.Idx) (x : O.In i) : PAlgo O (O.Out i) :=
  .query i x .pure

def draw (d : Draw β) : PAlgo O β :=
  .sample d .pure


end PAlgo

/-- A recorded fresh query entry `(idx, input, output)`. -/
structure Entry (O : Oracles) : Type where
  idx : O.Idx
  input : O.In idx
  output : O.Out idx

/-- Chronological list of distinct fresh oracle queries. -/
abbrev Log (O : Oracles) : Type := List (Entry O)

namespace Log

variable {O : Oracles}

def entryKey (e : Entry O) : Oracles.Key O := ⟨e.idx, e.input⟩

def snoc (ℓ : Log O) (i : O.Idx) (x : O.In i) (y : O.Out i) : Log O :=
  ℓ ++ [Entry.mk i x y]

noncomputable def keysOf (ℓ : Log O) : Finset (Oracles.Key O) :=
  (ℓ.map entryKey).toFinset


noncomputable def lookup : Log O → (i : O.Idx) → O.In i → Option (O.Out i)
  | [], _, _ => none
  | Entry.mk j x' y :: rest, i, x =>
      if h : j = i then
        if h ▸ x' = x then some (h ▸ y) else lookup rest i x
      else
        lookup rest i x

end Log

noncomputable section

/-- Exact expectation of `f ℓ' a` when running `p` from starting log `ℓ` under lazy caching. -/
def evalMean {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (f : Log O → α → ℝ) : ℝ :=
  match p with
  | .pure a => f ℓ a
  | .sample d k => d.mean (fun b => evalMean (k b) ℓ f)
  | .query i x k =>
      match Log.lookup ℓ i x with
      | some y => evalMean (k y) ℓ f
      | none => (O.dist i x).mean (fun y => evalMean (k y) (Log.snoc ℓ i x y) f)

/-- Exact probability of event `P ℓ' a` when running `p` from log `ℓ`. -/
def evalProb {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : ℝ :=
  evalMean p ℓ (fun ℓ' a => if P ℓ' a then 1 else 0)

end

/-- Predicate asserting every reachable terminal leaf `(ℓ', a)` of `p` from `ℓ` satisfies `P`. -/
def EveryLeaf {O : Oracles} {α : Type} :
    PAlgo O α → Log O → (Log O → α → Prop) → Prop
  | .pure a, ℓ, P => P ℓ a
  | .sample d k, ℓ, P => ∀ b ∈ d.support, EveryLeaf (k b) ℓ P
  | .query i x k, ℓ, P =>
      match Log.lookup ℓ i x with
      | some y => EveryLeaf (k y) ℓ P
      | none => ∀ y ∈ (O.dist i x).support, EveryLeaf (k y) (Log.snoc ℓ i x y) P

/-- Total weighted query work across all fresh oracle queries recorded in `ℓ`. -/
def totalWork {O : Oracles} (work : O.Idx → ℝ) (ℓ : Log O) : ℝ :=
  (ℓ.map (fun e => work e.idx)).sum

/-- A randomized, adaptive programmable-ROM simulator over `O` returning `α`.
`.program i x y k` programs `(i, x) ↦ y` into the log iff `(i, x)` is not yet present. -/
inductive SimAlgo (O : Oracles) : Type → Type 1 where
  | pure : {α : Type} → α → SimAlgo O α
  | query : {α : Type} → (i : O.Idx) → (x : O.In i) →
      (O.Out i → SimAlgo O α) → SimAlgo O α
  | sample : {α β : Type} → Draw β → (β → SimAlgo O α) → SimAlgo O α
  | program : {α : Type} → (i : O.Idx) → (x : O.In i) → O.Out i →
      SimAlgo O α → SimAlgo O α

namespace SimAlgo

variable {O : Oracles} {α β : Type}

def bind : SimAlgo O α → (α → SimAlgo O β) → SimAlgo O β
  | .pure a, f => f a
  | .query i x k, f => .query i x (fun y => bind (k y) f)
  | .sample d k, f => .sample d (fun b => bind (k b) f)
  | .program i x y k, f => .program i x y (bind k f)

instance : Monad (SimAlgo O) where
  pure := SimAlgo.pure
  bind := SimAlgo.bind

def ofPAlgo : PAlgo O α → SimAlgo O α
  | .pure a => .pure a
  | .query i x k => .query i x (fun y => ofPAlgo (k y))
  | .sample d k => .sample d (fun b => ofPAlgo (k b))

end SimAlgo

noncomputable section
def evalSimMean {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (f : Log O → α → ℝ) : ℝ :=
  match s with
  | .pure a => f ℓ a
  | .sample d k => d.mean (fun b => evalSimMean (k b) ℓ f)
  | .query i x k =>
      match Log.lookup ℓ i x with
      | some y => evalSimMean (k y) ℓ f
      | none => (O.dist i x).mean (fun y => evalSimMean (k y) (Log.snoc ℓ i x y) f)
  | .program i x y k =>
      match Log.lookup ℓ i x with
      | some _ => evalSimMean k ℓ f
      | none => evalSimMean k (Log.snoc ℓ i x y) f

def evalSimProb {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : ℝ :=
  evalSimMean s ℓ (fun ℓ' a => if P ℓ' a then 1 else 0)

/-- Sibling authentication path of length `d` (head = top sibling, last = leaf-level sibling). -/
inductive MerkleProof (Digest : Type) : ℕ → Type where
  | nil : MerkleProof Digest 0
  | cons {d : ℕ} (sib : Digest) (rest : MerkleProof Digest d) :
      MerkleProof Digest (d + 1)
  deriving DecidableEq

end
end IdealLeaf
