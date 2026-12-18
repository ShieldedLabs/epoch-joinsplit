module
public import Ironwood.Inner.Knowledge

/-! The public experiment. A masked request describes how to read the
same trial at each possible pad. The answer space cannot depend
on which pad the extractor will use. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open Drift Ironwood.Inner
open scoped Classical

-- IWK1 has word, packet and port logarithms 21, 21 and 17.
abbrev Word := Binary.Table GF128 16 4
abbrev N := 2^20
abbrev Circuit := BinaryR1CS.Instance Unit (N*128) (7+10) 4
abbrev Packed := Frobenius.Words GF128 N
abbrev Pads := Scalars GF128 21
abbrev Coins := Challenges GF128 21
abbrev work : Work := { target128 with init := 5 }
abbrev closed (_ : Empty) := Unit
abbrev Request := Query Unit GF128 Empty N 10 4 × Attempts.Label
abbrev Trial (i : Request) := Raw work closed i
abbrev fee (i : Request) := price work closed i

/-- The flat names include the unused generic packet query, so even
speculative queries have exactly the answer spaces of the reductions. -/
inductive Question where
  | packet
  | skip (point : Fin 21 → GF128) (message : LaneSkip.Message GF128)
  | step (n : ℕ) (x : Sumcheck.State (BinaryR1CS.Input Unit GF128 21 × GF128) GF128 21 (n+1))
      (message : GF128 × GF128)
  | mix (x : BinaryR1CS.Terminal Unit GF128 21) (message : GF128 × GF128)
  | frob (n : ℕ) (x : Frobenius.State Unit GF128 N (n+1)) (message : GF128)
  | unused

abbrev Skip := {z : GF128 // ∀ i, z ≠ gridLane i}
abbrev Step (y : GF128) := {r : GF128 // Sumcheck.eqWeight y r ≠ 0}

/-- Answer, work bits and the number of excluded draws. -/
def Question.shape : Question → Type × ℕ × ℕ
  -- Each triple gives the answer type, work bits and number of excluded outcomes.
  | .packet => (High GF128 10 4, 5, 0)
  -- The 64 excluded values are the original lane points.
  | .skip .. => (Skip, 8, 64)
  | .step _ x _ => (Step (x.y 0), 6, 1)
  | .mix .. => (BinaryR1CS.Mix GF128, 4, 0)
  | .frob .. => (GF128, 4, 0)
  | .unused => (Fin 21 → GF128, 0, 0)

abbrev Question.sample (q : Question) := Attempts.Trial q.shape.1 q.shape.2.1 q.shape.2.2

/-- Arbitrary adversary keys can identify answers by any bijection.
Verifier keys use only the identity transport. -/
structure Masked where
  publicKey : Question × Attempts.Label
  atPad : Pads → Question × Attempts.Label
  -- One draw, reinterpreted for each possible pad w by a bijection.
  identify : ∀ w, publicKey.1.sample ≃ (atPad w).1.sample

abbrev Draw (i : Masked) := i.publicKey.1.sample

abbrev Local := Query Unit GF128 Empty N 10 4

def Question.localKey : Question → Local
  | .packet => .prior (.later (.inr (.inl ())))
  | .skip y m => .prior (.skip (((),y),m))
  | .step n x m => .step n (x,m)
  | .mix x m => .prior (.mix x m)
  | .frob n x m => .prior (.later (.inl ⟨n,x,m⟩))
  | .unused => .prior (.packet ())

def Question.equiv : Question ≃ Local where
  toFun := localKey
  invFun
    | .prior (.later (.inr (.inl _))) => .packet
    | .prior (.later (.inr (.inr e))) => e.elim
    | .prior (.skip ((_,y),m)) => .skip y m
    | .step n (x,m) => .step n x m
    | .prior (.mix x m) => .mix x m
    | .prior (.later (.inl ⟨n,x,m⟩)) => .frob n x m
    | .prior (.packet _) => .unused
  left_inv q := by cases q <;> rfl
  right_inv q := by
    rcases q with (e|⟨n,k⟩)
    · rcases e with (a|_|_|⟨_,_⟩)
      · rcases a with h|h|h
        · rfl
        · rfl
        · contradiction
      all_goals rfl
    · rfl

theorem Question.spec (q : Question) :
    q.shape = (Ironwood.Inner.Answer gf128Grid.nodes closed q.localKey,
      (schedule work).bits q.localKey, (schedule work).excluded q.localKey) := by
  cases q <;> rfl

theorem Question.trial (q : Question) (l : Attempts.Label) :
    q.sample = Trial (q.localKey,l) := by cases q <;> rfl

instance (i : Masked) : Fintype (Draw i) := by
  unfold Draw
  rw [i.publicKey.1.trial i.publicKey.2]
  infer_instance

instance (i : Masked) : Nonempty (Draw i) := by
  unfold Draw
  rw [i.publicKey.1.trial i.publicKey.2]
  infer_instance

def Masked.clear (i : Masked) (p : Pads) : Request :=
  ((i.atPad p).1.localKey,(i.atPad p).2)

def Masked.read (i : Masked) (p : Pads) : Draw i ≃ Trial (i.clear p) :=
  (i.identify p).trans (Equiv.cast ((i.atPad p).1.trial (i.atPad p).2))

/-- The coefficients and masked messages are fixed before u. -/
structure Plan where
  -- The final inner claim pairs these coefficients with the packed words.
  coeff : Packed
  coins : Coins
  cipher : Pads
  /-- The raw family at which u is requested. Distinguishes histories
  with equal algebraic data but different successful nonces. -/
  origin : Attempts.Label

structure Response where
  plan : Plan
  (u x y : GF128)

structure Batch where
  response : Response
  (a d : GF128)
  /-- Soundness allows arbitrary public coefficients fixed before the α trial.
  Privacy separately models their uniform draw on the marked slots. -/
  weights : Word
  -- The prover claims the weighted sum of the reserved entries equals mu.
  mu : GF128

inductive Key where
  | respond (plan : Plan)
  | mix (response : Response)
  /-- The mask trial may be requested with only weight counter zero
  visible. The simulator needs the whole array privately at first touch. -/
  | weights (origin : Attempts.Label)
  | mask (batch : Batch) (nonce : UInt32)

abbrev Answer : Key → Type
  | .respond _ => GF128
  | .mix _ => GF128 × GF128
  | .weights _ => Fin 2696 → GF128
  | .mask .. => Fin 256 × GF128

instance (k : Key) : Fintype (Answer k) := by cases k <;> simp only [Answer] <;> infer_instance
instance (k : Key) : Nonempty (Answer k) := by cases k <;> simp only [Answer] <;> infer_instance

end Ironwood.Composition
