import Review.Verifier
import Review.Observation
import Boundary.Layout
import Privacy.RS
import Ironwood.Privacy.Simulation.Bridge

/-! The certificate returns one key, sender and verifier. All guarantees
refer to that system. The simulator has no access to the witness, observer
state or continuation when it draws a proof and an oracle table. -/
noncomputable section
namespace Review
open Drift Ironwood Boundary Finset Prefix
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

structure System {Q : Type} (O : Q → Type) (P : Type) where
  key : Key
  placement : Placement.Checked
  send : Placement.Checked → Security.Public → Flat →
    Privacy.Bridge.Seeds → Privacy.RS.Masks → Digest → Algo O (Option P)
  verify : Composition.Layout → Verifier O P

/-- Read the same four binary matrices as the verifier. -/
def Key.Satisfies (k : Key) (x : Security.Public) (w : Flat) :=
  (∀ j : Fin (Composition.N*128), j.val < 26*64 → w j = publicBits x j) ∧
  (∀ i j, (Ironwood.BinaryR1CS.parity w (k.a i j) && Ironwood.BinaryR1CS.parity w (k.b i j)) = Ironwood.BinaryR1CS.parity w (k.c i j)) ∧
  ∀ i j, Ironwood.BinaryR1CS.parity w (k.copy i j) = false

/-- Keep the public prefix and the private pairs assigned a slot. -/
def kept (p : Placement.Checked) (w : Flat) : Flat :=
  fun j => if j.val < 13*128 ∨ p.entry (j.val/128) < Composition.N then w j else false

section
variable {Q P : Type} {O : Q → Type} [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
variable (sys : System O P)

def System.failure (p : Placement.Checked) (x : Security.Public) (w : Flat) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect [] fun l out =>
    -- Refusal counts as failure. A released proof uses the sender's oracle log.
    out.elim 1 fun proof => (sys.verify p.layout x proof).expect l fun _ z => if z.isSome then 0 else 1

def System.real (p : Placement.Checked) (x : Security.Public) (w : Flat)
    (h : Drift.Log O) (after : Digest → Option P → Algo O Bool) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect h fun l out => yes l (after d out)

/-- The loader fixes the answer family O, the proof type P and the projection
of the shared log onto its compression entries. No party chooses these. -/
structure System.Secure (sys : System O P) (raw : Drift.Log O → Commitment.History) : Prop where
  knowledge : ∀ layout, Knowledge raw (sys.verify layout)
  sound : ∀ x w, sys.key.Satisfies x w → ∃ t, Security.Opens x t
  complete : ∀ x t, Security.Opens x t → ∃ w, sys.key.Satisfies x (kept sys.placement w)
  acceptance : ∀ p x w, sys.key.Satisfies x (kept p w) → sys.failure p x w ≤ 9216 / 100000
  zeroKnowledge : ∃ sim : Placement.Checked → Security.Public → (h : Drift.Log O) → Digest → Rank.Sampler P h,
    ∀ {A : Type} (start : Algo O A) (place : A → Placement.Checked)
      (input : A → Security.Public) (wit : A → Flat) (observe : A → Digest → Option P → Algo O Bool),
      (∀ a, sys.key.Satisfies (input a) (kept (place a) (wit a))) →
      ∀ q, Reference.maxCalls start + q ≤ 2^63 →
      (∀ a d out, Reference.maxCalls (observe a d out) ≤ q) →
      |start.expect [] (fun h a => sys.real (place a) (input a) (wit a) h (observe a)) -
       start.expect [] (fun h a => 𝔼 d, (sim (place a) (input a) h d).run d (observe a))| ≤
        3561 / 2^128

end

end Review
