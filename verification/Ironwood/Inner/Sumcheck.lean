module
public import Ironwood.Inner.Completeness
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Ironwood.Inner.SC
open DriftLab Sumcheck Polynomial
open scoped Classical

variable {H W E F : Type} [Field F] [CharP F 2] {b n : ℕ}

theorem eq_bit (y x : F) : eqWeight y x = 1 + y + x := by
  unfold eqWeight
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add]
  calc
    _ = 1 + y + x + (y*x + y*x) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

theorem filter (y x : F) : eqWeight y x ≠ 0 ↔ x ≠ 1+y := by
  rw [eq_bit,add_comm,Ne,CharTwo.add_eq_zero]

/-- Rust RoundPoly::from_sums. The endpoint switches to zero at y = 1. -/
def fromSums (y target v q : F) : Message F :=
  if y = 1 then (v + target + q, q)
  else ((target + y*v) / (1+y) + v + q,q)

theorem from_sums (g : F[X]) (deg : g.natDegree ≤ 2) (y target : F)
    (h : target = (1-y)*g.eval 0 + y*g.eval 1) :
    fromSums y target (if y = 1 then g.eval 0 else g.eval 1) (g.coeff 2) =
      (g.coeff 1,g.coeff 2) := by
  have linear : g.eval 0 + g.eval 1 + g.coeff 2 = g.coeff 1 := by
    have e := quadratic g deg
    conv_lhs => lhs; lhs; rw [e]
    conv_lhs => lhs; rhs; rw [e]
    simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X,zero_pow (by decide : 2 ≠ 0),
      one_pow,mul_one,mul_zero,add_zero]
    rw [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold fromSums
  split
  · subst y
    simp only [sub_self,zero_mul,one_mul,zero_add] at h
    simp [h,linear]
  · rename_i ne
    have nz : 1+y ≠ 0 := fun e => ne (CharTwo.add_eq_zero.mp e).symm
    have e : (target + y*g.eval 1) / (1+y) = g.eval 0 := by
      rw [div_eq_iff nz,h,CharTwo.sub_eq_add,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
    simp [e,linear]

/-- Each pair is (packet coordinate, fold challenge), in low-bit-first order. -/
abbrev Coins (F : Type) (n : ℕ) := Messages (F × F) n

def suffix : (n : ℕ) → Coins F n → F × Messages (Message F) n
  | 0,_ => (1,())
  | n+1,((y,x),xs) =>
    let (u,ws) := suffix n xs
    let e := u * eqWeight y x
    (e,((e * (y+x),e * (y+x^2)),ws))

def dot : (n : ℕ) → Messages (Message F) n → Messages (Message F) n → F
  | 0,_,_ => 0
  | n+1,((a,b),ws),((u,v),ms) => a*u + b*v + dot n ws ms

def replay (n : ℕ) (cs : Coins F n) (m : Messages (Message F) n) (start : F) :=
  (suffix n cs).1 * start + dot n (suffix n cs).2 m

theorem advance_eval (x : State H F b (n+1)) (m : Message F) (z : F) :
    (proposed x m).eval z =
      x.target + (x.y 0 + z)*m.1 + (x.y 0 + z^2)*m.2 := by
  simp only [proposed,eval_add,eval_mul,eval_C,eval_X,eval_pow,CharTwo.sub_eq_add]
  ring

variable (src : Source H W F b) (replies : E → Type)
  (o : ∀ q, Sumcheck.Answer (H := H) (F := F) (b := b) replies q)

/-- Record challenges chosen from the actual message-dependent requests. -/
def coins : (n : ℕ) → State H F b n → Messages (Message F) n → Coins F n
  | 0,_,_ => ()
  | n+1,x,(m,ms) =>
    let z := o (.step n (x,m))
    ((x.y 0,z.val),coins n (advance (x,m) z) ms)

theorem reverse_replay (n : ℕ) (x : State H F b n) (m : Messages (Message F) n) :
    let out := run o ((rounds src replies n).reduce x m)
    let cs := coins replies o n x m
    out.scale = x.scale * (suffix n cs).1 ∧ out.target = replay n cs m x.target := by
  induction n with
  | zero =>
    change x.scale = x.scale * 1 ∧ x.target = _
    simp [suffix,replay,dot]
  | succ n ih =>
    obtain ⟨m,ms⟩ := m
    let z := o (.step n (x,m))
    let y := advance (x,m) z
    change (run o ((rounds src replies n).reduce y ms)).scale = _ ∧
      (run o ((rounds src replies n).reduce y ms)).target = _
    rw [(ih y ms).1,(ih y ms).2]
    simp only [coins,replay,suffix,dot,y,z,advance,advance_eval]
    constructor <;> ring

end Ironwood.Inner.SC
