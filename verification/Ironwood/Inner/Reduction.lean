module
public import Ironwood.Inner.Packet

/-! Use Drift's extensible key space to replace just the initial packet
draw. The original fully random packet keys are unused and uncharged. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary BinaryR1CS
open scoped Classical BigOperators

variable {H F D : Type} [Field F] {N s t : ℕ} (P : Prefix F)
  (I : Instance H (N*128) (7+s) t) (fixed : H → Bits (N*128))
  (nodes : LaneSkip.Nodes F) (later : D → Type)

def extra (F : Type) (s t : ℕ) (later : D → Type) : H ⊕ D → Type
  | .inl _ => High F s t
  | .inr q => later q

instance [Fintype F] [∀ q, Fintype (later q)] (q : H ⊕ D) :
    Fintype (extra F s t later q) := by
  cases q with
  | inl => exact inferInstanceAs (Fintype (High F s t))
  | inr q => exact inferInstanceAs (Fintype (later q))

instance [∀ q, Nonempty (later q)] (q : H ⊕ D) : Nonempty (extra F s t later q) := by
  cases q with
  | inl => exact ⟨(fun _ => (0 : F),fun _ => (0 : F))⟩
  | inr q => exact inferInstanceAs (Nonempty (later q))

abbrev Query (H F D : Type) [Field F] (N s t : ℕ) :=
  BinaryR1CS.ToPacked.Query H F (H ⊕ D) N (7+s+t)

abbrev reply (H : Type) (F : Type) (N s t : ℕ) (later : D → Type) :=
  BinaryR1CS.ToPacked.reply (H := H) (F := F) (N := N) (extra (H := H) F s t later)

abbrev Answer (q : Query H F D N s t) := BinaryR1CS.Answer nodes (reply H F N s t later) q

def packet : Reduction (O := Answer (H := H) (N := N) (s := s) (t := t) nodes later)
    (.input (statement I fixed) (Bits (N*128)))
    (.input (weighted (F := F) I fixed) (Bits (N*128))) Unit where
  reduce h _ := .query (.prior (.later (.inr (.inl h)))) fun y => .done (h,full P y)
  prove _ w := .done ((),w)
  extract _ _ _ := some

private def bad : (q : Query H F D N s t) → Answer nodes later q → Prop
  | .prior (.later (.inr (.inl h))), y =>
    ¬ statement I fixed h (fixed h) ∧ weighted I fixed (h,full P y) (fixed h)
  | _, _ => False

variable [Fintype F] [CharP F 2] (B : Frobenius.Basis F)

def protocol :=
  let r := reply H F N s t later
  let o := BinaryR1CS.ToPacked.oracle (H := H) (N := N) (b := 7+s+t) nodes
    (extra (H := H) F s t later)
  (((packet P I fixed nodes later).compose (skip I fixed nodes r)).compose
    ((Sumcheck.plain (source I fixed nodes) (Replies nodes r)).compose
      (batch I fixed nodes r))).compose
    (Frobenius.protocol B fixed (publicHolds I) o)

def highRate : Query H F D N s t → ℝ
  | .prior (.later (.inr (.inl _))) => ((t : ℝ) + s) / Fintype.card F
  | _ => 0

variable [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)]

theorem packet_sound : Sound (packet P I fixed nodes later) (Log.weightedCount highRate) := by
  apply Sound.ofQuery (fun e => if bad P I fixed nodes later e.input e.output then 1 else 0)
    (by intro e; split <;> simp)
  · rintro (e|⟨⟩)
    · cases e with
      | later q =>
        rcases q with _|h|_
        · simp [bad,highRate]
        · exact packet_bound P I fixed h (fixed h)
        · simp [bad,highRate]
      | _ => simp [bad,highRate]
    · simp [bad,highRate]
  · intro l h m x run a
    simp [packet,Algo.replay,Option.bind_eq_some_iff] at run
    obtain ⟨y,hit,rfl⟩ := run
    refine ⟨_,Log.mem_of_lookup hit,?_⟩
    have gain (w) (no : ¬statement I fixed h w) (ok : weighted I fixed (h,full P y) w) :
        ¬statement I fixed h (fixed h) ∧ weighted I fixed (h,full P y) (fixed h) := by
      have e : w = fixed h := ok.1.1
      subst w
      exact ⟨no,ok⟩
    cases a <;> simp [packet,bad,Boundary.input] <;> split_ifs <;> grind

def rate (q : Query H F D N s t) :=
  let r := reply H F N s t later
  let o := BinaryR1CS.ToPacked.oracle (H := H) (N := N) (b := 7+s+t) nodes
    (extra (H := H) F s t later)
  ((highRate q + skipRate nodes q) + (Sumcheck.rate (Replies nodes r) (7+s+t) q + mixRate q))
    + Frobenius.rate o 7 q

theorem verified : Sound (protocol P I fixed nodes later B) (Log.weightedCount (rate nodes later)) := by
  let r := reply H F N s t later
  exact (((packet_sound P I fixed nodes later).composeRates
    (skip_sound I fixed nodes r)).composeRates
    ((Sumcheck.plain_sound (source I fixed nodes) (Replies nodes r)).composeRates
      (batch_sound I fixed nodes r))).composeRates
    (Frobenius.verified H F N B fixed (publicHolds I) _ _
      (BinaryR1CS.ToPacked.oracle nodes (extra F s t later)))

theorem knowledge {Y V M : Type} {accept : Y → Prop}
    (tail : Reduction (O := Answer (H := H) (N := N) (s := s) (t := t) nodes later)
      (.input (Frobenius.output B fixed (publicHolds I)) (Frobenius.Words F N))
      (.output accept V) M)
    (cost : Log (Answer (H := H) (N := N) (s := s) (t := t) nodes later) → ℝ)
    (hs : Sound tail cost) :
    KnowledgeSound (statement I fixed) ((protocol P I fixed nodes later B).compose tail).verify
      (fun l h m => ((protocol P I fixed nodes later B).compose tail).extract l h m ())
      (fun l => Log.weightedCount (rate nodes later) l + cost l) := by
  apply ((verified P I fixed nodes later B).compose hs).knowledge
  exact fun _ _ _ w ext valid => ⟨w,ext,valid⟩

end Ironwood.Inner
