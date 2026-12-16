module
public import Ironwood.Composition.Layout
import Mathlib.Tactic.Ring

/-! Compile a scalar expression into a dense linear claim. A form carries
its meaning in its type. Constants accumulate in the public offset, and
multiple contributions to one address add without a disjointness premise. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Binary Ironwood.Inner Finset
open scoped Classical

structure Form (f : Word → GF128) where
  coeff : Word
  offset : GF128
  correct (t : Word) : f t = offset + ∑ i, ∑ j, coeff i j * t i j

namespace Form
variable {f g : Word → GF128}

def constant (c : GF128) : Form (fun _ => c) :=
  ⟨0,c,by intro t; simp⟩

def atSlot (s : Slot) : Form (fun t => get t s) :=
  ⟨fun i j => if i = s.1 then if j = s.2 then 1 else 0 else 0,0,by
    intro t
    simp [get,ite_mul]⟩

def dense (u : Word) : Form (fun t => ∑ i, ∑ j, u i j * t i j) :=
  ⟨u,0,by intro t; rw [zero_add]⟩

def add (x : Form f) (y : Form g) : Form (fun t => f t + g t) :=
  ⟨x.coeff + y.coeff,x.offset + y.offset,by
    intro t
    rw [x.correct,y.correct]
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    ring⟩

def scale (c : GF128) (x : Form f) : Form (fun t => c * f t) :=
  ⟨fun i j => c * x.coeff i j,c*x.offset,by
    intro t
    rw [x.correct]
    simp only [mul_add,mul_sum,mul_assoc]⟩

def sum {A : Type} [Fintype A] {h : A → Word → GF128}
    (x : ∀ a, Form (h a)) : Form (fun t => ∑ a, h a t) :=
  ⟨fun i j => ∑ a, (x a).coeff i j,∑ a, (x a).offset,by
    intro t
    simp_rw [(x _).correct t,sum_add_distrib,sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm⟩

/-- Keep the sum abstract when instantiating it at the full witness size. -/
def dot {A : Type} [Fintype A] (q : A → GF128) (w : Word → A → GF128)
    (x : ∀ i, Form (fun t => w t i)) : Form (fun t => pairing q (w t)) :=
  sum (fun i => scale (q i) (x i))

def claim (x : Form f) : Claim := ⟨0,x.coeff,x.offset⟩

theorem holds (x : Form f) (t : Word) : x.claim.holds t ↔ f t = 0 := by
  rw [x.correct,CharTwo.add_eq_zero]
  simp [claim,Binary.Sum.holds,Binary.Sum.value,eq_comm]

end Form
end Ironwood.Composition
