module
public import Ironwood.Privacy.Simulation.Plain

/-! Run the actual inner sender and verifier at fixed admissible
challenges. Only the running target depends on the scalar messages.
The public coefficients can therefore be calculated on ciphertext. -/
@[expose] public section
noncomputable section
namespace Ironwood.Privacy
open DriftLab Ironwood.Inner Ironwood.Composition R1CS
open scoped Classical

structure InnerTape where
  high : High GF128 10 4
  skip : {z : GF128 // ∀ i, z ≠ LaneSkip.lane gf128Grid.nodes i}
  step : ℕ → (y : GF128) → {x : GF128 // Sumcheck.eqWeight y x ≠ 0}
  mix : Mix GF128
  frob : ℕ → GF128
  origin : Attempts.Label

namespace InnerTape
variable (t : InnerTape) (I : Circuit)
abbrev Request := Ironwood.Inner.Query Unit GF128 Empty N 10 4
abbrev Reply (q : Request) := Ironwood.Inner.Answer gf128Grid.nodes closed q

def oracle : (q : Request) → Reply q
  | .prior (.later (.inr (.inl _))) => t.high
  | .prior (.later (.inr (.inr z))) => z.elim
  | .prior (.later (.inl ⟨k,_,_⟩)) => t.frob k
  | .prior (.packet _) => fun _ => (0 : GF128)
  | .prior (.skip _) => t.skip
  | .step n k => t.step n (k.1.y 0)
  | .prior (.mix ..) => t.mix

abbrev State := Sumcheck.State (R1CS.Input Unit GF128 21 × GF128) GF128 21
abbrev replies := R1CS.Replies (H := Unit) (b := 21) gf128Grid.nodes (reply Unit GF128 N 10 4 closed)
abbrev fixed : Unit → Binary.Bits (N*128) := fun _ _ => false
abbrev src := R1CS.source I fixed gf128Grid.nodes

def last (n : ℕ) (x : State n) (m : SC.Coins GF128 n) :=
  run t.oracle ((Sumcheck.rounds (src I) replies n).reduce x m)

def sc (n : ℕ) (x : State n) (m : SC.Coins GF128 n) :=
  SC.coins replies t.oracle n x m

structure Same {n : ℕ} (x y : State n) : Prop where
  handle : x.handle = y.handle
  path : x.path = y.path
  point : x.y = y.y
  scale : x.scale = y.scale

theorem invariant (n : ℕ) (x y : State n) (m k : SC.Coins GF128 n) (h : Same x y) :
    t.sc n x m = t.sc n y k ∧ Same (t.last I n x m) (t.last I n y k) := by
  induction n with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    obtain ⟨u,m⟩ := m
    obtain ⟨v,k⟩ := k
    let l := Sumcheck.advance (x,u) (t.step n (x.y 0))
    let r := Sumcheck.advance (y,v) (t.step n (y.y 0))
    have same : Same l r := by
      have e := congrArg (fun z => (t.step n (z 0)).val) h.point
      constructor <;> simp only [l,r,Sumcheck.advance,h.handle,h.path,h.point,h.scale,e]
    have next := ih l r m k same
    refine ⟨?_,next.2⟩
    change ((x.y 0,(t.step n (x.y 0)).val),t.sc n l m) =
      ((y.y 0,(t.step n (y.y 0)).val),t.sc n r k)
    exact Prod.ext (congrArg (fun z => (z 0,(t.step n (z 0)).val)) h.point) next.1

abbrev switchOracle := DriftLab.Inner.oracle (H := Unit) (N := N) (b := 21)
  gf128Grid.nodes (extra (H := Unit) GF128 10 4 closed)

def rho : (k : ℕ) → Messages GF128 k
  | 0 => ()
  | k+1 => (t.frob k,rho k)

theorem rho_eq (k : ℕ) (x : Frobenius.State Unit GF128 N k) (m : Messages GF128 k) :
    Switch.coins switchOracle t.oracle k x m = t.rho k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u,m⟩ := m
    rw [Switch.coins,rho]
    exact Prod.ext rfl (ih _ _)

def start (c : Pads) : State 21 :=
  let point := Ironwood.Inner.full gf128FriendlyPrefix t.high
  Sumcheck.start (((),point),t.skip.val) point
    ((LaneSkip.proposed gf128Grid.nodes c.skip).eval t.skip.val)

def terminal (c : Pads) := t.last I 21 (t.start c) c.rounds
def functional (c : Pads) := transpose I gf128Grid.nodes (t.terminal I c) (c.a,c.b) t.mix

def plan (c : Pads) : Plan where
  coeff := Switch.coeff gf128TraceBasis (t.functional I c) 7 (t.rho 7)
  coins := ⟨t.skip.val,t.sc 21 (t.start c) c.rounds,t.mix,t.rho 7⟩
  cipher := c
  origin := t.origin

theorem public_data (c m : Pads) :
    (t.plan I c).coeff = (t.plan I m).coeff ∧ (t.plan I c).coins = (t.plan I m).coins := by
  have base : Same (t.start c) (t.start m) := by
    constructor <;> simp only [start,Sumcheck.start]
  obtain ⟨same,eq⟩ := t.invariant I 21 (t.start c) (t.start m) c.rounds m.rounds base
  have linear : (t.functional I c).coeff = (t.functional I m).coeff := by
    funext j
    simp only [functional,terminal,transpose,lhs,values,eq.handle,eq.path,eq.scale]
  exact ⟨by funext j; simp only [plan,Switch.coeff,linear],by simp only [plan,same]⟩

def proof (w : Binary.Bits (N*128)) := run t.oracle ((inner I (fun _ => w) closed).prove () w)

abbrev Wire := ((Unit × LaneSkip.Message GF128) ×
  (Unit × SC.Coins GF128 21) × GF128 × GF128) × Messages GF128 7

def unpack (m : Wire) : Pads :=
  ⟨m.1.1.2,m.1.2.1.2,m.1.2.2.1,m.1.2.2.2,m.2⟩

theorem pack (m : Wire) : m = (unpack m).wire := rfl

def clear (w : Binary.Bits (N*128)) : Pads := unpack (t.proof I w).1

theorem reduce (f : Unit → Binary.Bits (N*128)) (m : Pads) :
    run t.oracle ((inner I f closed).reduce () m.wire) =
      ⟨(),(t.plan I m).coeff,score gf128Grid (t.plan I m).coins m⟩ := by
  have eq := Ironwood.Inner.replay gf128Grid gf128FriendlyPrefix I f gf128TraceBasis
    closed t.oracle () m
  dsimp only at eq
  rw [rho_eq] at eq
  exact eq

private theorem equation (f : Unit → Binary.Bits (N*128)) (m : Wire) (a : Packed)
    (h : Frobenius.output gf128TraceBasis f (publicHolds I)
      (run t.oracle ((inner I f closed).reduce () m)) a) :
    pairing (t.plan I (unpack m)).coeff a = score gf128Grid (t.plan I (unpack m)).coins (unpack m) := by
  have replay := t.reduce I f (unpack m)
  rw [← pack m] at replay
  rw [replay] at h
  exact h.2

private theorem from_output (f : Unit → Binary.Bits (N*128)) (p : Wire × Packed)
    (h : Frobenius.output gf128TraceBasis f (publicHolds I)
      (run t.oracle ((inner I f closed).reduce () p.1)) p.2) :
    Bridge.Correct p.2 (unpack p.1) (t.plan I) := by
  intro c
  refine ⟨rfl,?_⟩
  obtain ⟨coef,coins⟩ := t.public_data I c (unpack p.1)
  rw [coef,coins]
  exact t.equation I f p.1 p.2 h

private theorem consequence {Q : Type} {O : Q → Type} {A B U V M : Type}
    {p : A → U → Prop} {q : B → V → Prop}
    {R : Reduction (O := O) (.input p U) (.input q V) M} {o : ∀ i, O i}
    (complete : Ironwood.Inner.Correct o R) (a : A) (u : U) (ok : p a u)
    (P : M × V → Prop) (use : ∀ z, q (run o (R.reduce a z.1)) z.2 → P z) :
    P (run o (R.prove a u)) := use _ (complete a u ok)

theorem packed (w : Binary.Bits (N*128)) (ok : R1CS.statement I (fun _ => w) () w) :
    (t.proof I w).2 = Frobenius.pack gf128TraceBasis w :=
  consequence (inner_complete I (fun _ => w) closed t.oracle) () w ok
    (fun p => p.2 = Frobenius.pack gf128TraceBasis w) (fun _ h => h.1.1)

theorem correct (w : Binary.Bits (N*128)) (ok : R1CS.statement I (fun _ => w) () w) :
    Bridge.Correct (t.proof I w).2 (t.clear I w) (t.plan I) :=
  consequence (inner_complete I (fun _ => w) closed t.oracle) () w ok
    (fun p => Bridge.Correct p.2 (unpack p.1) (t.plan I))
    (t.from_output I (fun _ => w))

end InnerTape
end Ironwood.Privacy
