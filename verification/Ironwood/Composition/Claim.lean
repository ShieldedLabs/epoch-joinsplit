module
public import Ironwood.Composition.Form

/-! Read this file from the bottom up. The outer claim is the bridge
plus one weighted mask equation. Each term is a sum of
scaled forms and public constants. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition.Layout
open DriftLab Ironwood.Inner Form
open scoped Classical

def pairs : (n : ℕ) → (w : SC.Coins GF128 n) → (p : Messages (Slot × Slot) n) →
    Form (fun t => SC.dot n w (gather (Prod.map (get t) (get t)) n p))
  | 0,_,_ => constant 0
  | n+1,((a,b),ws),((i,j),ps) =>
    add (add (scale a (atSlot i)) (scale b (atSlot j))) (pairs n ws ps)

def switches : (n : ℕ) → (w : Messages GF128 n) → (p : Messages Slot n) →
    Form (fun t => linearTerms n w (gather (get t) n p))
  | 0,_,_ => constant 0
  | n+1,(r,rs),(i,is) => add (scale r (atSlot i)) (switches n rs is)

def roots : (n : ℕ) → (w : Messages GF128 n) → (p : Messages Slot n) →
    Form (fun t => rootTerms n w (gather (get t) n p))
  | 0,_,_ => constant 0
  | n+1,(r,rs),(i,is) => add (scale ((Frobenius.phi 1).symm r) (atSlot i)) (roots n rs is)

variable (L : Layout) (I : Circuit)

def packed (i : Fin N) : Form (fun t => (L.opening I t).words i) := by
  change Form (fun t => L.words I t i)
  unfold words restore
  by_cases h : i.val < 13
  · simp only [ite_eq_left h]
    exact constant _
  · simp only [ite_eq_right h]
    cases L.privateAt i with
    | none => exact constant 0
    | some j => exact atSlot j

def padTerms (z : Plan) :
    Form (fun t => padLinear gf128Grid z.coins z.cipher (L.readPads t)) :=
  let y := z.coins
  let l := lambda y
  let skip := Form.sum (fun i => scale (gf128Grid.beta y.z i) (atSlot (L.pads.skip i)))
  let rounds := pairs 21 (SC.suffix 21 y.sc).2 L.pads.rounds
  let a := scale (1 + l*z.cipher.b) (atSlot L.pads.a)
  let b := scale (y.mix 0 + l*z.cipher.a) (atSlot L.pads.b)
  add (add (add (add (scale l skip) (scale (y.mix 1) rounds)) a) b)
    (switches 7 y.rho L.pads.frob)

def linear (z : Plan) : Form (fun t => (L.opening I t).lhs z) :=
  add (dot z.coeff (fun t => (L.opening I t).words) (L.packed I)) (L.padTerms z)

def root (z : Plan) : Form (fun t => (L.opening I t).root z) :=
  roots 7 (Switch.weights 7 z.coins.rho).2 L.pads.frob

/-- Lift the bridge identity once, independently of the witness size. -/
def residual {l h p q r s c : Word → GF128}
    (L : Form l) (S : Form h) (A : Form p) (B : Form q) (R : Form r) (T : Form s) (C : Form c)
    (target lam u X Y a d : GF128) :
    Form (fun t => Linear.residual (l t) target (h t) (p t) (q t) lam (r t) (s t) (c t) u X Y a d) :=
  let x := add S (scale u R)
  let y := add (scale lam A) (scale (u^2) T)
  let base := add (add L (scale Y B)) (scale (u^2) C)
  let left := add (add base (scale a x)) (scale d y)
  let right := add (add left (constant target)) (constant (X^2))
  add (add right (constant (a*X))) (constant (d*Y))

def mixed (v : Response) (a d : GF128) :
    Form (fun t => (L.opening I t).mixed v a d) :=
  residual (L.linear I v.plan) (L.root I v.plan) (atSlot L.pads.a) (atSlot L.pads.b)
    (atSlot L.r) (atSlot L.s) (atSlot L.c)
    (Opening.target v.plan) (lambda v.plan.coins) v.u v.x v.y a d

def compile (b : Batch) (alpha : GF128) : Form (fun t => (L.opening I t).final b alpha) :=
  add (L.mixed I b.response b.a b.d) (scale alpha (add (dense b.weights) (constant b.mu)))

def claim (b : Batch) (alpha : GF128) := (L.compile I b alpha).claim

theorem claim_iff (b : Batch) (alpha : GF128) (t : Word) :
    (L.claim I b alpha).holds t ↔ (L.opening I t).final b alpha = 0 :=
  (L.compile I b alpha).holds t

/-- An honest bridge preserves the exact inner equation, for every draw. -/
theorem honest (t weights : Word) (z : Plan) (u a d alpha : GF128)
    (helper : (L.opening I t).c = (L.opening I t).r^2 + (L.opening I t).s*(L.opening I t).pads.b) :
    let w := L.opening I t
    (L.claim I (w.respond z u a d weights) alpha).holds t ↔
      ∑ i, z.coeff i * w.words i = (output z w.pads).value :=
  (L.claim_iff I _ alpha t).trans ((L.opening I t).honest z weights u a d alpha helper)

end Ironwood.Composition.Layout
