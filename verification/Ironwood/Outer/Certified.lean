module
public import Ironwood.Outer.Schedule
public import Ironwood.Outer.Composition
public import library.Coding.Interleaving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Turn a numerical certificate and two scalar code properties into a
stage reduction. The encoder is arbitrary and the partial word is fixed.
The final results are `Schedule.honest` and `Schedule.sound`. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Schedule
open DriftLab Binary Folding Coding Finset
open scoped Classical BigOperators

variable (s : Schedule) {F D : Type} [Field F] [Fintype F]

abbrev Position := Fin s.positions
abbrev Column (F : Type) := Cube s.shape.m F
abbrev Encoder (F : Type) [Field F] := s.Column F →ₗ[F] (s.Position → F)
abbrev Word (F : Type) := s.Position → Option (Cube s.shape.depth F)

structure CodeBounds (encode : s.Encoder F) : Prop where
  scalar : ∀ y : s.Position → F, #{x | s.cutoff < #{i | encode x i = y i}} ≤ s.scalar
  determine : ∀ S : Finset s.Position, s.cutoff < S.card → ∀ x y,
    (∀ i ∈ S, encode x i = encode y i) → x = y

variable (encode : s.Encoder F) (word : s.Word F) (O : D → Type)

def view : View F s.Position s.shape.m s.shape.depth :=
  ⟨encode,word,s.cutoff,s.width⟩

def ambiguous (z : Pins F s.shape) :=
  ∃ n : Fin (s.shape.depth+1), s.pairs n < (s.view encode word).ambiguity n z

theorem unambiguous (cert : s.Valid) {p : Pins F s.shape}
    (good : ¬s.ambiguous encode word p) :
    (s.view encode word).ambiguity s.shape.depth p = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← cert.unique]
  exact le_of_not_gt fun h => good ⟨⟨s.shape.depth,Nat.lt_succ_self _⟩,h⟩

def stage := reduceStage (s := s.shape) O (s.view encode word) (s.ambiguous encode word)

/-- Extracting through a complete stage recovers the same table that
the entry selected, regardless of the incoming linear claim. -/
theorem pinned (cert : s.Valid) (l : Log (Answer F s.shape O))
    {x m y w} (found : (s.stage encode word O).extract l x m y = some w) :
    ∃ p, l.lookup .entry = some p ∧
      (Pin.mk (s := s.shape) p m.1).candidate (s.view encode word) = some w := by
  obtain ⟨_,_,folds⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,_,entry⟩ := Option.bind_eq_some_iff.mp folds
  obtain ⟨_,_,attached⟩ := Option.bind_eq_some_iff.mp entry
  obtain ⟨_,_,keep⟩ := Option.bind_eq_some_iff.mp attached
  simp only [initialPin,retain] at keep
  split at keep
  · rename_i ok
    obtain ⟨p,hit,good,agrees⟩ := ok
    cases keep
    refine ⟨p,hit,?_⟩
    apply Pin.fixed (s.view encode word) (Pin.mk (s := s.shape) p m.1)
    · exact s.unambiguous encode word cert good
    · exact agrees
  · contradiction

/-- Honest execution needs neither a certificate nor a scalar list bound. -/
theorem honest (t : Table F s.shape.m s.shape.depth) :
    Preserves (s.stage encode word O)
      (fun x h => ((s.view encode word).valid x h ∧ h = t) ∧ x.quadratic = 0)
      (Wire.valid (s := s.shape) (s.view encode word) t) :=
  stage_honest O _ _ t

variable {s} (ok : s.Valid) (card : Fintype.card F = Q)

omit [Field F] in
theorem point_space (n : ℕ) (hn : n < s.shape.depth) (cert : s.Valid) :
    q F ≤ Fintype.card (Points F s.shape n) := by
  let f : F → Points F s.shape n := fun z _ => (fun _ => z,fun _ => z)
  let j : Fin (s.shape.fresh n) := ⟨0,cert.points ⟨n,hn⟩⟩
  let i : Fin s.shape.m := ⟨0,cert.column⟩
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective f fun _ _ h =>
    congrArg (fun p : Points F s.shape n => (p j).2 i) h)

include ok card

/-- One list bit pays for projection to a scalar word, uniformly over paths. -/
theorem lists (bounds : s.CodeBounds encode) (n : ℕ) (p : Path F s.shape.depth n) :
    ((s.view encode word).candidates p).card ≤ s.lifted := by
  have le := (s.view encode word).interleaved_bound p bounds.scalar bounds.determine
  rw [card,Fintype.card_fin] at le
  have short := ok.short
  have pos : 0 < Q - s.positions := by unfold Q at *; omega
  apply Nat.le_of_mul_le_mul_right _ pos
  apply le_trans _ (show s.scalar * Q ≤ s.lifted * (Q - s.positions) from ?_)
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.sub_le _ _) _)).trans le
  · have lift : s.lifted = 2*s.scalar := by
      unfold lifted scalar
      rw [← pow_succ', Nat.sub_add_cancel ok.bits]
    rw [lift,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

/-- The union includes entry, all interior dimensions and the exit. -/
theorem entry_bound (cap : ∀ n, ∀ p : Path F s.shape.depth n,
    ((s.view encode word).candidates p).card ≤ s.lifted) :
    chance (s.ambiguous encode word) ≤ 1 / q F := by
  have h := (s.view encode word).simultaneous s.shape.anchors s.pairs
    (fun _ => s.lifted) (D := 32 * Q) (by unfold Q; positivity)
    (fun n _ => cap n) (by
      intro n _
      right
      rw [card]
      exact s.pair_budget n)
  apply h.trans
  unfold q
  rw [card,div_le_div_iff₀ (by unfold Q; positivity) (by unfold Q; positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ok.levels) (by positivity)

/-- Simultaneous entry bounds apply to every packet, including one chosen
after seeing the pins. The quadratic estimate is supplied by DriftLab. -/
theorem probe_bound (cap : ∀ n, ∀ p : Path F s.shape.depth n,
    ((s.view encode word).candidates p).card ≤ s.lifted)
    {n : ℕ} (x : State F s.shape (n+1)) (a : Packet F s.shape)
    (good : ¬s.ambiguous encode word (fun j => (x.pins j).point)) :
    (𝔼 p, ∑ k : Reply F s.shape n × Nonce s.shape,
      max 0 (q F * (𝔼 c, increase (s.view encode word) x a p k.1 c) - 1)) ≤ 1 := by
  let v := s.view encode word
  have hn : n < s.shape.depth := x.path.remaining
  have pairs (j : ℕ) (hj : j ≤ s.shape.depth) :
      v.ambiguity j (fun i => (x.pins i).point) ≤ s.pairs j :=
    le_of_not_gt fun h => good ⟨⟨j,Nat.lt_succ_of_le hj⟩,h⟩
  have pin : v.ambiguity s.shape.depth (fun i => (x.pins i).point) = 0 :=
    Nat.eq_zero_of_le_zero ((pairs _ le_rfl).trans ok.unique.le)
  have pool : poolSize v x a ≤ s.pool n := by
    obtain ⟨all,lin,sq⟩ := pool_caps v x a (pairs n hn.le) (cap n)
    rw [card] at all lin sq
    exact le_min all (le_min lin (root_bound sq))
  have width : ((Fintype.card s.Position - v.cutoff : ℕ) : ℝ) / v.width.val ≤ s.ramp := by
    rw [Fintype.card_fin]
    apply (div_le_iff₀ (by exact_mod_cast s.width.pos : (0:ℝ) < v.width.val)).mpr
    exact_mod_cast ok.width
  have size : (poolSize v x a : ℝ) ≤ s.pool n := Nat.cast_le.mpr pool
  have six : (6:ℝ) ≤ s.ramp := by exact_mod_cast ok.six
  refine Budget.probe v x a six width pin size ?_ ?_
  · unfold q
    rw [card]
    exact ok.fresh_budget hn
  · unfold q
    rw [card]
    exact ok.tag_budget hn

/-- A direct bound on folded tables avoids a second projection loss. -/
def budgetOfPaths (cert : s.Valid) (cardinality : Fintype.card F = Q)
    (cap : ∀ n, ∀ p : Path F s.shape.depth n,
      ((s.view encode word).candidates p).card ≤ s.lifted) :
    Budget s.shape (s.view encode word) :=
  { bad := s.ambiguous encode word
    entry := entry_bound encode word cert cardinality cap
    size := fun n hn => point_space n hn cert
    probes := fun x a => probe_bound encode word cert cardinality cap x a }

def budget (cert : s.Valid) (cardinality : Fintype.card F = Q)
    (bounds : s.CodeBounds encode) : Budget s.shape (s.view encode word) :=
  budgetOfPaths encode word cert cardinality (lists encode word cert cardinality bounds)

variable [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

/-- Only distinct stage keys are charged, including abandoned attempts. -/
theorem sound (bounds : s.CodeBounds encode) :
    Accounted (s.stage encode word O) (Log.weightedCount price) :=
  stage_sound O _ (budget encode word ok card bounds)

end Ironwood.Outer.Schedule
