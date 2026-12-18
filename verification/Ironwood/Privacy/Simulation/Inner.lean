module
public import Ironwood.Privacy.Simulation.Plain
public import Ironwood.Composition.Tape

/-! The honest sender uses the same challenge tape as the typed verifier. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition.InnerTape
open Drift Ironwood.Inner Ironwood.Privacy BinaryR1CS
open scoped Classical
variable (t : InnerTape) (I : Circuit)

def proof (w : Binary.Bits (N*128)) := run t.oracle ((inner I (fun _ => w) closed).prove () w)

abbrev Wire := ((Unit × LaneSkip.Message GF128) ×
  (Unit × SC.Coins GF128 21) × GF128 × GF128) × Messages GF128 7

def unpack (m : Wire) : Pads :=
  ⟨m.1.1.2,m.1.2.1.2,m.1.2.2.1,m.1.2.2.2,m.2⟩

theorem pack (m : Wire) : m = (unpack m).wire := rfl

def clear (w : Binary.Bits (N*128)) : Pads := unpack (t.proof I w).1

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

theorem packed (w : Binary.Bits (N*128)) (ok : BinaryR1CS.statement I (fun _ => w) () w) :
    (t.proof I w).2 = Frobenius.pack gf128TraceBasis w :=
  consequence (inner_complete I (fun _ => w) closed t.oracle) () w ok
    (fun p => p.2 = Frobenius.pack gf128TraceBasis w) (fun _ h => h.1.1)

theorem correct (w : Binary.Bits (N*128)) (ok : BinaryR1CS.statement I (fun _ => w) () w) :
    Bridge.Correct (t.proof I w).2 (t.clear I w) (t.plan I) :=
  consequence (inner_complete I (fun _ => w) closed t.oracle) () w ok
    (fun p => Bridge.Correct p.2 (unpack p.1) (t.plan I))
    (t.from_output I (fun _ => w))

end Ironwood.Composition.InnerTape
