module
public import Ironwood.Inner.Skip
public import Ironwood.Inner.Sumcheck
public import Ironwood.Inner.Profiles
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! Algebraic replay on a fixed challenge sequence. This exposes the coefficients
for additive unmasking without any knowledge of a commitment or pad layout. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary BinaryR1CS Finset
open scoped Classical

structure Scalars (F : Type) (n : ℕ) where
  skip : LaneSkip.Message F
  rounds : Messages (Sumcheck.Message F) n
  (a b : F)
  frob : Messages F 7

structure Challenges (F : Type) (n : ℕ) where
  z : F
  sc : SC.Coins F n
  mix : Mix F
  rho : Messages F 7

variable {F H D : Type} [Field F] [CharP F 2] [Fintype F] {N s t n : ℕ}

def Scalars.wire (m : Scalars F n) := ((((),m.skip),(((),m.rounds),(m.a,m.b))),m.frob)

/-- Add corresponding messages, including pairs of sumcheck coefficients. -/
def combine {A : Type} [Add A] : (n : ℕ) → Messages A n → Messages A n → Messages A n
  | 0,_,_ => ()
  | n+1,(x,xs),(y,ys) => (x+y,combine n xs ys)

theorem combine_cancel {A : Type} [Add A] (twice : ∀ x y : A, x + (x + y) = y)
    (k : ℕ) (x y : Messages A k) : combine k x (combine k x y) = y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_,_⟩ := x
    obtain ⟨_,_⟩ := y
    simp only [combine,twice,ih]
    rfl

theorem combine_comm {A : Type} [AddCommSemigroup A] (k : ℕ) (x y : Messages A k) :
    combine k x y = combine k y x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    simp only [combine,add_comm a b,ih x y]
    rfl

def Scalars.unmask (c p : Scalars F n) : Scalars F n :=
  -- In characteristic two, adding the same pad twice cancels it.
  ⟨c.skip + p.skip,combine n c.rounds p.rounds,c.a+p.a,c.b+p.b,combine 7 c.frob p.frob⟩

omit [CharP F 2] [Fintype F] in
theorem Scalars.unmask_comm (a b : Scalars F n) : a.unmask b = b.unmask a := by
  simp only [Scalars.unmask]
  rw [add_comm,combine_comm,add_comm a.a,add_comm a.b,combine_comm 7]

variable (G : Grid F) (y : Challenges F n)

def skipTarget (m : LaneSkip.Message F) := ∑ i, G.beta y.z i * m i

def score (m : Scalars F n) :=
  let e := (SC.suffix n y.sc).1
  let s := SC.replay n y.sc m.rounds (skipTarget G y m.skip)
  Switch.target 7 y.rho m.frob (m.a + y.mix 0 * m.b + y.mix 1 * (s + e * (m.a*m.b)))

def lambda := y.mix 1 * (SC.suffix n y.sc).1

def linearTerms : (n : ℕ) → Messages F n → Messages F n → F
  | 0,_,_ => 0
  | n+1,(r,rs),(p,ps) => r*p + linearTerms n rs ps

def rootTerms : (n : ℕ) → Messages F n → Messages F n → F
  | 0,_,_ => 0
  -- The inverse of the first Frobenius map takes a field square root.
  | n+1,(b,bs),(p,ps) => (Frobenius.phi 1).symm b * p + rootTerms n bs ps

def padLinear (c p : Scalars F n) :=
  lambda y * skipTarget G y p.skip +
    y.mix 1 * SC.dot n (SC.suffix n y.sc).2 p.rounds +
    (1 + lambda y * c.b) * p.a + (y.mix 0 + lambda y * c.a) * p.b +
    linearTerms 7 y.rho p.frob

omit [CharP F 2] [Fintype F] in
theorem dot_add (n : ℕ) (w c p : SC.Coins F n) :
    SC.dot n w (combine n c p) = SC.dot n w c + SC.dot n w p := by
  induction n with
  | zero => simp [SC.dot]
  | succ n ih => obtain ⟨⟨_,_⟩,_⟩ := w; obtain ⟨⟨_,_⟩,_⟩ := c; obtain ⟨⟨_,_⟩,_⟩ := p; simp only [combine,Prod.mk_add_mk,SC.dot,ih]; ring

theorem terms_add (n : ℕ) (r b c p : Messages F n) :
    Switch.terms n r b (combine n c p) = Switch.terms n r b c +
      linearTerms n r p + rootTerms n b p ^ 2 := by
  induction n with
  | zero => simp [Switch.terms,linearTerms,rootTerms]
  | succ n ih =>
    have sq (x : F) : ((Frobenius.phi 1).symm x)^2 = x := by
      rw [← iterateFrobeniusEquiv_one_apply F 2,RingEquiv.apply_symm_apply]
    obtain ⟨_,_⟩ := r; obtain ⟨_,_⟩ := b; obtain ⟨_,_⟩ := c; obtain ⟨_,_⟩ := p
    simp only [Switch.terms,combine,ih,linearTerms,rootTerms,CharTwo.add_sq,mul_pow,sq]
    ring

theorem unmask_score (c p : Scalars F n) :
    score G y (c.unmask p) = score G y c + padLinear G y c p +
      lambda y * p.a * p.b + rootTerms 7 (Switch.weights 7 y.rho).2 p.frob ^ 2 := by
  have add : skipTarget G y (c.skip + p.skip) = skipTarget G y c.skip + skipTarget G y p.skip := by
    simp [skipTarget,mul_add,sum_add_distrib]
  simp only [score,Scalars.unmask,SC.replay,Switch.target,add,dot_add,terms_add,padLinear,lambda]
  ring

variable (P : Prefix F) (I : Instance H (N*128) (7+s) t) (fixed : H → Bits (N*128))
  (B : Frobenius.Basis F) (later : D → Type)
  (o : ∀ q, Answer (H := H) (N := N) (s := s) (t := t) G.nodes later q)

/-- The challenges are obtained from the actual public algorithm. In particular,
the terminal mix depends on both messages and the switch depends on the
transposed bit functional. -/
theorem replay (h : H) (m : Scalars F (7+s+t)) :
    let r := reply H F N s t later
    let src := source I fixed G.nodes
    let orc := BinaryR1CS.ToPacked.oracle (H := H) (N := N) (b := 7+s+t) G.nodes (extra (H := H) F s t later)
    let point := full P (s := s) (t := t) (o (.prior (.later (.inr (.inl h)))))
    let k := ((h,point),m.skip)
    let z := (o (.prior (.skip k))).val
    let x := Sumcheck.start ((h,point),z) point (LaneSkip.proposed G.nodes m.skip |>.eval z)
    let sc := SC.coins (Replies G.nodes r) o (7+s+t) x m.rounds
    let last := run o ((Sumcheck.rounds src (Replies G.nodes r) (7+s+t)).reduce x m.rounds)
    let mix : Mix F := o (.prior (.mix last (m.a,m.b)))
    let d := transpose I G.nodes last (m.a,m.b) mix
    let rho := Switch.coins orc o 7 (Frobenius.start B d) m.frob
    let y : Challenges F (7+s+t) := ⟨z,sc,mix,rho⟩
    run o ((protocol P I fixed G.nodes later B).reduce h m.wire) =
      ⟨d.handle,Switch.coeff B d 7 rho,score G y m⟩ := by
  intro r src orc point k z x sc last mix d rho y
  have eq := SC.reverse_replay src (Replies G.nodes r) o (7+s+t) x m.rounds
  have scale : last.scale = (SC.suffix (7+s+t) sc).1 := eq.1.trans (one_mul _)
  have target : last.target = SC.replay (7+s+t) sc m.rounds (skipTarget G y m.skip) := by
    refine eq.2.trans ?_
    exact congrArg (SC.replay (7+s+t) sc m.rounds) (G.skip_replay m.skip z)
  simp only [protocol,Scalars.wire,Reduction.compose,run_bind]
  change run o ((Frobenius.protocol B fixed (publicHolds I) orc).reduce d m.frob) = _
  rw [Switch.switched]
  have value : d.value = m.a + mix 0 * m.b +
      mix 1 * (SC.replay (7+s+t) sc m.rounds (skipTarget G y m.skip) +
        (SC.suffix (7+s+t) sc).1 * (m.a*m.b)) := by
    change rhs last (m.a,m.b) mix = _
    rw [rhs,target,scale]
  rw [value]
  rfl

end Ironwood.Inner
