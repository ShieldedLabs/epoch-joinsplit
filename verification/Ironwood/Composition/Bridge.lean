module
public import Ironwood.Composition.Masked
public import Ironwood.Count
import Mathlib.Tactic.Ring

/-! Three chances to turn a false equation into a true one.
Each expression is evaluated on the same opening, including the helper C.
No honest relation between the helpers is assumed. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Ironwood.Inner Ironwood.Linear
open scoped Classical

structure Opening where
  words : Packed
  pads : Pads
  r : GF128
  s : GF128
  c : GF128
  mask : Word → GF128

def pairing {A : Type} [Fintype A] (q w : A → GF128) := ∑ i, q i * w i

namespace Opening
variable (w : Opening) (z : Plan)

def lhs := pairing z.coeff w.words + padLinear gf128Grid z.coins z.cipher w.pads
def target := score gf128Grid z.coins z.cipher
def root := rootTerms 7 (Switch.weights 7 z.coins.rho).2 w.pads.frob

def error := w.lhs z + target z + lambda z.coins * w.pads.a * w.pads.b + w.root z ^ 2
def defect := w.c + w.r^2 + w.s*w.pads.b
def shifted (u : GF128) := w.error z + u^2*w.defect

theorem equation :
    w.error z = 0 ↔ ∑ i, z.coeff i * w.words i = (output z w.pads).value := by
  rw [← CharTwo.add_eq_zero (a := ∑ i, z.coeff i * w.words i)]
  simp only [error,lhs,pairing,root,target,output,unmask_score]
  apply iff_of_eq
  apply congrArg (· = (0 : GF128))
  ring

variable (v : Response)

def mixed (a d : GF128) :=
  residual (w.lhs v.plan) (target v.plan) (w.root v.plan) w.pads.a w.pads.b
    (lambda v.plan.coins) w.r w.s w.c v.u v.x v.y a d

def final (b : Batch) (alpha : GF128) :=
  w.mixed b.response b.a b.d + alpha * (w.mask b.weights + b.mu)

/-- The honest prover combines the same pads and helpers that the
extractor will later read from the first table. -/
def answer (u : GF128) : Response :=
  ⟨z,u,w.root z + u*w.r,lambda z.coins*w.pads.a + u^2*w.s⟩

def respond (u a d : GF128) (weights : Word) : Batch :=
  ⟨w.answer z u,a,d,weights,w.mask weights⟩

theorem honest (weights : Word) (u a d alpha : GF128) (helper : w.c = w.r^2 + w.s*w.pads.b) :
    w.final (w.respond z u a d weights) alpha = 0 ↔
      ∑ i, z.coeff i * w.words i = (output z w.pads).value := by
  simp only [final,respond,answer,mixed,helper,CharTwo.add_self_eq_zero,mul_zero,add_zero,Linear.honest]
  exact w.equation z

def badResponse (u : GF128) := w.error z ≠ 0 ∧ w.shifted z u = 0
def badMix (ad : GF128 × GF128) := w.shifted v.plan v.u ≠ 0 ∧ w.mixed v ad.1 ad.2 = 0
def badMask (b : Batch) (t : Fin 256 × GF128) :=
  t.1 = 0 ∧ w.mixed b.response b.a b.d ≠ 0 ∧ w.final b t.2 = 0

def exceptional : ∀ k : Key, Answer k → Prop
  | .respond plan => w.badResponse plan
  | .mix response => w.badMix response
  | .weights _ => fun _ => False
  | .mask b _ => w.badMask b

open Finset

private theorem unique {A : Type} [Fintype A] (P : A → Prop)
    (h : ∀ a, P a → ∀ b, P b → a = b) : #{x | P x} ≤ 1 :=
  card_le_one.mpr fun a ha b hb => h a (mem_filter.mp ha).2 b (mem_filter.mp hb).2

private theorem restrict {A : Type} [Fintype A] (P Q : A → Prop)
    (h : ∀ a, P a → Q a) : #{x | P x} ≤ #{x | Q x} :=
  card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _,h a (mem_filter.mp ha).2⟩

theorem response_count :
    #{u | w.badResponse z u} ≤ 1 := by
  apply unique (w.badResponse z)
  exact fun _ hu _ hv => oneBadChallenge hu.1 hu.2 hv.2

theorem mix_count :
    #{ad | w.badMix v ad} ≤ Fintype.card GF128 := by
  let e := v.x + w.root v.plan + v.u*w.r
  let f := v.y + lambda v.plan.coins*w.pads.a + v.u^2*w.s
  let k := w.shifted v.plan v.u + e^2 + w.pads.b*f
  have split (a d) : w.mixed v a d = k + a*e + d*f := deviations ..
  by_cases ne : e ≠ 0 ∨ f ≠ 0
  · apply le_trans _ (affineCount k e f ne)
    apply restrict (w.badMix v)
    exact fun p hp => (split p.1 p.2).symm.trans hp.2
  push Not at ne
  have impossible (p : GF128 × GF128) : ¬w.badMix v p := by
    rintro ⟨bad,pass⟩
    rw [split] at pass
    exact bad (by simpa [k,ne.1,ne.2] using pass)
  simp [impossible]

theorem mask_count (b : Batch) :
    #{t | w.badMask b t} ≤ 1 := by
  apply unique (w.badMask b)
  rintro x ⟨tx,bad,ex⟩ y ⟨ty,_,ey⟩
  have nz : w.mask b.weights + b.mu ≠ 0 := by
    intro h
    exact bad (by simpa [final,h] using ex)
  exact Prod.ext (tx.trans ty.symm) (oneBadWeight nz ex ey)

end Opening
end Ironwood.Composition
