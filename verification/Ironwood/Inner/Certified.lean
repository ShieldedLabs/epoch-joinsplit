module
public import Ironwood.Inner.Certificate
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary BinaryR1CS
open scoped Classical

variable {H F D W Q : Type} [Field F] [Fintype F] {N s t b : ℕ}

section SC
open Sumcheck
variable (src : Source H W F b) (replies : D → Type)
  [∀ q, Fintype (replies q)] [∀ q, Nonempty (replies q)]

theorem certified_sc (n : ℕ) :
    Certified (rounds src replies n) id (Sumcheck.rate replies n) := by
  induction n with
  | zero =>
    have z : Sumcheck.rate (b := b) (H := H) (F := F) replies 0 = fun _ => 0 := by
      funext q; cases q <;> simp [Sumcheck.rate]
    rw [z]
    exact deterministic (fun x _ => x) (by intros; rfl) (by intros; assumption)
  | succ n ih =>
    have e : Sumcheck.rate (b := b) (H := H) (F := F) replies (n+1) =
        fun q => stepRate replies n q + Sumcheck.rate replies n q := by
      funext q
      cases q with
      | prior => simp [Sumcheck.rate,stepRate]
      | step j k =>
        simp only [Sumcheck.rate,stepRate]
        split_ifs <;> first | omega | simp
    rw [e]
    have h : Certified (Sumcheck.round src replies n) id (stepRate replies n) := by
      apply oneQuery (round_sound src replies) _ (key D n) (fun k z => Sumcheck.advance k z)
        (by intros; rfl) (by intros; rfl)
      rintro (_|⟨⟩)
      · exact le_rfl
      · simp only [stepRate]; split <;> positivity
    exact h.compose ih

theorem certified_plain : Certified (plain src replies) id (Sumcheck.rate replies b) := by
  have h : Certified (init src replies) id (fun _ => 0) := by
    refine deterministic (fun x _ => Sumcheck.start x.handle x.y x.target) (by intros; rfl) ?_
    simp [holds,Sumcheck.statement,Sumcheck.start,Tables.atPath,Path.apply]
  simpa only [zero_add,Function.id_comp,plain] using h.compose (certified_sc src replies b)
end SC

section Switch
open Frobenius
variable [CharP F 2] (B : Basis F) (fixed : H → Bits (N*128)) (keep : H → Bits (N*128) → Prop)
  {O : Q → Type} [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)] (oracle : Oracle H F N O)

theorem certified_switch (k : ℕ) :
    Certified (rounds B fixed keep oracle k) id (Frobenius.rate oracle k) := by
  induction k with
  | zero =>
    have z : Frobenius.rate oracle 0 = fun _ => 0 := by
      funext q; simp [Frobenius.rate,Function.extend]
    rw [z]
    exact deterministic (fun x _ => x) (by intros; rfl) (by intros; assumption)
  | succ k ih =>
    have e : Frobenius.rate oracle (k+1) =
        fun q => charge oracle k q + Frobenius.rate oracle k q := by
      funext q
      by_cases h : ∃ a, oracle.key a = q
      · obtain ⟨a,rfl⟩ := h
        simp only [Frobenius.rate,charge,oracle.key.injective.extend_apply]
        split_ifs <;> first | omega | simp
      · simp [Frobenius.rate,charge,Function.extend,h]
    rw [e]
    have h : Certified (round B fixed keep oracle k) id (charge oracle k) := by
      let key : (State H F N (k+1) × F) ↪ Q :=
        ⟨fun p => oracle.key ⟨k,p.1,p.2⟩,by
          rintro ⟨x,m⟩ ⟨y,n⟩ eq
          have he := oracle.key.injective eq
          cases he; rfl⟩
      apply oneQuery (round_sound B fixed keep oracle k) _ key
        (fun p z => Frobenius.advance p.1 p.2 (oracle.draw ⟨k,p.1,p.2⟩ z))
        (by intros; rfl) (by intros; rfl)
      intro q
      by_cases hit : ∃ a, oracle.key a = q
      · obtain ⟨a,rfl⟩ := hit
        simp only [charge,oracle.key.injective.extend_apply]; split <;> positivity
      · simp [charge,Function.extend,hit]
    exact h.compose ih

theorem certified_frob :
    Certified (Frobenius.protocol B fixed keep oracle) (unpack B) (Frobenius.rate oracle 7) := by
  obtain ⟨bad,avg,ok⟩ := certified_switch B fixed keep oracle 7
  refine ⟨bad,avg,?_⟩
  intro d m y h W valid
  have finishPath {a : Algo O (State H F N 0)}
      (run : PathOK bad (a.bind fun x => .done (result x)) y) :
      ∃ x, PathOK bad a x ∧ result x = y := by
    induction a with
    | done x => exact ⟨x,rfl,run⟩
    | query q f ih =>
      obtain ⟨u,no,r⟩ := run
      obtain ⟨x,p,e⟩ := ih u r
      exact ⟨x,⟨u,no,p⟩,e⟩
  obtain ⟨x,hx,rfl⟩ := finishPath (a := (rounds B fixed keep oracle 7).reduce
    (Frobenius.start B d) m) h
  have v := ok _ m x hx W ⟨valid.1,(finish x W).mpr valid.2⟩
  change holds B fixed keep (Frobenius.start B d) W at v
  obtain ⟨⟨rfl,pub⟩,eq⟩ := v
  rw [entry,CharTwo.add_eq_zero] at eq
  rw [unpack_pack] at pub ⊢
  exact ⟨⟨rfl,pub⟩,eq⟩
end Switch

variable [CharP F 2] (P : Prefix F)
  (I : Instance H (N*128) (7+s) t) (fixed : H → Bits (N*128))
  (nodes : LaneSkip.Nodes F) (later : D → Type)
  [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)] (B : Frobenius.Basis F)

theorem certified : Certified (protocol P I fixed nodes later B) (Frobenius.unpack B)
    (rate nodes later) := by
  let r := reply H F N s t later
  have pkt : Certified (packet P I fixed nodes later) id highRate := by
    apply oneQuery (packet_sound P I fixed nodes later) _
      ⟨fun k => .prior (.later (.inr (.inl k.1))),by
        rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ h; cases h; rfl⟩
      (fun k y => (k.1,full P y)) (by intros; rfl) (by intros; rfl)
    intro q
    unfold highRate
    split <;> positivity
  have sk : Certified (skip I fixed nodes r) id (skipRate nodes) := by
    apply oneQuery (skip_sound I fixed nodes r) _
      ⟨fun k => .prior (.skip k),by intro x y h; cases h; rfl⟩
      (fun k z => advance nodes k z.val) (by intros; rfl) (by intros; rfl)
    intro q
    unfold skipRate
    split <;> positivity
  have mix : Certified (batch I fixed nodes r) id mixRate := by
    apply oneQuery (batch_sound I fixed nodes r) _
      ⟨fun k => .prior (.mix k.1 k.2),by rintro ⟨x,m⟩ ⟨y,n⟩ h; cases h; rfl⟩
      (fun k z => transpose I nodes k.1 k.2 z) (by intros; rfl) (by intros; rfl)
    intro q
    unfold mixRate
    split <;> positivity
  exact ((pkt.compose sk).compose ((certified_plain (source I fixed nodes)
    (Replies nodes r)).compose mix)).compose
    (certified_frob B fixed (publicHolds I) (BinaryR1CS.ToPacked.oracle nodes (extra F s t later)))

end Ironwood.Inner
