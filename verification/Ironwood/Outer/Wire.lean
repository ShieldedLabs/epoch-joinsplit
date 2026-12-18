module
public import Mathlib.Algebra.CharP.Basic
public import Drift.Folding.Proofs.Stage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Fold messages in field elements. A linear claim needs two coefficients.
The inherited slopes and fresh endpoints are separate messages, on opposite
sides of the probe draw. The bounded nonce closes the round. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Wire
open Drift Binary Folding
open scoped Classical

variable {F I : Type} [Field F] {s : Shape} {n : ℕ}

/-- Only this prefix is known when the verifier draws the fresh points. -/
structure Header (F : Type) (s : Shape) where
  constant : F
  quadratic : F
  slopes : Fin s.anchors → F

def Header.packet (h : Header F s) : Packet F s :=
  (⟨h.constant,h.quadratic,0⟩,h.slopes)

def header (x : State F s (n+1)) (t : Table F s.m (n+1)) : Header F s :=
  let a := packet x t
  ⟨a.1.atZero,a.1.constant,a.2⟩

structure Fold (F : Type) (s : Shape) (n : ℕ) extends Header F s where
  endpoints : Reply F s n
  nonce : Nonce s

/-- Analysis label for a probe and all its closing trials. The wire
still carries only the fold. The simulator derives the label from the
probe's compression family, before reading any of its answers. -/
abbrev ProbeId := List UInt64 × UInt64

structure Named (F : Type) (s : Shape) (n : ℕ) extends Fold F s n where
  origin : ProbeId

def Rounds (F : Type) (s : Shape) : ℕ → Type
  | 0 => Unit
  | n+1 => Named F s n × Rounds F s n

def expand (m : Fold F s n) : Message F s n :=
  (m.toHeader.packet,m.endpoints,m.nonce)

def compress (m : Message F s n) : Fold F s n :=
  ⟨⟨m.1.1.atZero,m.1.1.constant,m.1.2⟩,m.2.1,m.2.2⟩

theorem roundtrip (m : Fold F s n) : compress (expand m) = m := rfl

/-- The probe label occupies the verifier move in the analysis. -/
def pack : (Header F s × ProbeId × Reply F s n × Nonce s) ≃ Named F s n where
  toFun := fun (h,id,e,i) => ⟨⟨h,e,i⟩,id⟩
  invFun m := (m.toHeader,m.origin,m.endpoints,m.nonce)
  left_inv _ := rfl
  right_inv _ := rfl

section
variable [CharP F 2]

private theorem sub_eq_add (a b : F) : a - b = a + b := by
  have h : (2:F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  calc
    _ = a + b - 2 * b := by ring
    _ = _ := by rw [h,zero_mul,sub_zero]

/-- The target formula evaluated by sumcheck::evaluate_linear_round. -/
theorem evaluate (m : Fold F s n) (target r : F) :
    (expand m).1.1.atPoint target r =
      m.constant + r * (target + m.quadratic + r * m.quadratic) := by
  simp only [expand,Header.packet,Binary.Sum.Cubic.atPoint,sub_eq_add,mul_zero,add_zero]
  have h : (2:F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  linear_combination (r * m.constant) * h

theorem inherited {d : ℕ} (a : Evaluation F d (n+1)) (δ r : F) :
    (a.advance δ r).value = a.value + (r + a.point.1 0) * δ := by
  simp only [Evaluation.advance,sub_eq_add]

theorem fresh (u v r : F) : (1-r)*u + r*v = u + r*(u+v) := by
  rw [sub_eq_add]
  ring
end

def linear (x : State F s n) := x.ordinary.quadratic = 0

theorem honest_packet (x : State F s (n+1)) (t : Table F s.m (n+1)) (h : linear x) :
    (header x t).packet = packet x t := by
  have hz : (packet x t).1.slope = 0 := by
    unfold linear at h
    simp [packet,State.ready,Binary.Sum.batch,Binary.Sum.message,h,side]
  simp only [header,Header.packet,← hz]

theorem stays_linear (x : State F s (n+1)) (h : linear x) (a : Packet F s)
    (p : Points F s n) (e : Reply F s n) (c : Coins F s n) :
    linear (advance x a p e c) := by
  change fold c.2.1 x.ordinary.quadratic = 0
  unfold linear at h
  rw [h]
  funext i j
  simp [fold,side]

variable [Fintype I] (v : View F I s.m s.depth)

def valid (original : Table F s.m s.depth) (x : State F s n) (t : Table F s.m n) :=
  invariant v original x t ∧ linear x

/-- At the final fold the tag, ordinary claim, all projected anchors
and all fresh answers must hold separately for an eligible candidate. -/
theorem exit (x : State F s 1) (m : Fold F s 0) (p : Points F s 0)
    (c : Coins F s 0) (t : Table F s.m 0) :
    (advance x (expand m).1 p m.endpoints c).eligible t ↔
      (x.ok ∧ c.1.val = 0) ∧
      (x.ready.advance (expand m).1.1 c.2.1).holds t ∧
      (∀ i, ((x.anchors i).advance (m.slopes i) c.2.1).holds t) ∧
      ∀ i, eval (p i) t = (1-c.2.1) * (m.endpoints i).1 + c.2.1 * (m.endpoints i).2 :=
  Iff.rfl

end Ironwood.Outer.Wire
