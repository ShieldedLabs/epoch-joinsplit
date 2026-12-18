module
public import Drift.Folding.Proofs.Close
public import Ironwood.Outer.Wire
public import Drift.Oracle.Proofs.Probe
import Mathlib.Tactic.Positivity

/-! Ideal queries and the potential at fold boundaries. The original
    word stays fixed throughout the stage. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open Drift Binary Folding Finset
open scoped Classical BigOperators

variable {F I D : Type} [Field F] {s : Shape} {n : ℕ}

/-- The ideal entry key is fixed with the received word. In particular it
does not depend on the linear claim, which can be selected after the draw.
The surrounding protocol has its own, uncharged, key family D. -/
inductive Key (F : Type) (s : Shape) (D : Type) where
  | entry
  | probes {n : ℕ} (x : State F s (n+1)) (a : Packet F s) (id : Wire.ProbeId)
  | close {n : ℕ} (x : State F s (n+1)) (a : Packet F s) (id : Wire.ProbeId)
      (p : Points F s n) (e : Reply F s n) (i : Nonce s)
  | outside (d : D)

abbrev Pins (F : Type) (s : Shape) := Fin s.anchors → Point F s.m s.depth

abbrev Answer (F : Type) (s : Shape) (O : D → Type) : Key F s D → Type
  | .entry => Pins F s
  | .probes (n := n) .. => Points F s n
  | .close (n := n) .. => Coins F s n
  | .outside d => O d

variable (O : D → Type)
instance [Fintype F] [∀ d, Fintype (O d)] (k : Key F s D) :
    Fintype (Answer F s O k) := by
  cases k <;> simp only [Answer] <;> infer_instance

instance [∀ d, Nonempty (O d)] (k : Key F s D) : Nonempty (Answer F s O k) := by
  cases k with
  | @close n => cases n <;> simp only [Answer, Coins, Weights] <;> infer_instance
  | _ => simp only [Answer]; infer_instance

def draws (origin : Wire.ProbeId) : Draws F s (Answer F s O) where
  entry _ := .query .entry .done
  probes x a := .query (.probes x a origin) .done
  close x a p e i := .query (.close x a origin p e i) .done

variable [Fintype I] [Fintype F] (v : View F I s.m s.depth)

abbrev q (F : Type) [Fintype F] : ℝ := Fintype.card F

theorem qpos (F : Type) [Field F] [Fintype F] : 0 < q F := by
  unfold q
  positivity

/-- These are the only local estimates needed for adaptive composition.
The sum includes every reply and every admissible nonce, even those the
adversary asks about before learning the probe points. -/
structure Budget (s : Shape) (v : View F I s.m s.depth) where
  bad : Pins F s → Prop
  entry : Coding.chance bad ≤ 1 / q F
  size (n : ℕ) (reachable : n < s.depth) : q F ≤ Fintype.card (Points F s n)
  probes {n : ℕ} (x : State F s (n+1)) (a : Packet F s)
      (good : ¬bad (fun j => (x.pins j).point)) :
    (𝔼 p, ∑ k : Reply F s n × Nonce s,
      max 0 (q F * (𝔼 c, increase v x a p k.1 c) - 1)) ≤ 1

variable (bad : Pins F s → Prop)

/-- During extraction the recovered table must also explain the original
anchor replies. This is essential when the previous stage relies on them. -/
def pinnedBoundary {K : Type} {R : K → Type} (n : ℕ) : Boundary R :=
  { Public := State F s n
    Private := Table F s.m n
    Witness := Table F s.m s.depth
    potential := fun _ x w => if ∃ t, w = some t ∧ x.pinned v t then 1 else x.best v }

/-- Entry pays once for ambiguity. Later folds carry that fact without
testing it, since the identities of the entry points never change. -/
def guarded (n : ℕ) : Boundary (Answer F s O) :=
  { pinnedBoundary (s := s) (R := Answer F s O) v n with
    potential := fun l x w => if bad (fun j => (x.pins j).point) then 1
      else (pinnedBoundary (s := s) (R := Answer F s O) v n).potential l x w }

end Ironwood.Outer
