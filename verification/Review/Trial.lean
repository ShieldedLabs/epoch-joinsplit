import Review.Commit
import Review.Fresh
import Boundary.Reference

/-! Commit the masked table on the shared oracle. After hashing, draw the
public trial identifier independently. It occupies the existing state field
of the typed stamp. No uniformity assumption on the Merkle root is needed. -/
noncomputable section
namespace Review.OuterProof
open DriftLab Ironwood Boundary Online Outer Inner
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 700000

private theorem average {I : Type} [Fintype I] (f g b : I → ℝ)
    (point : ∀ i, |f i - g i| ≤ b i) :
    |(𝔼 i, f i) - (𝔼 i, g i)| ≤ 𝔼 i, b i := by
  rw [abs_sub_le_iff,← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  exact ⟨Finset.expect_le_expect fun i _ => (abs_sub_le_iff.mp (point i)).1,
    Finset.expect_le_expect fun i _ => (abs_sub_le_iff.mp (point i)).2⟩

/-- Only the queries before commitment can have mentioned the trial stamp.
Compression calls during commitment never enter a structured branch. -/
private theorem rawBound {A : Type} (p : Algo FiatShamir.Blake3.Answer A)
    (prior : Online.Log) (f g : Online.Log → A → ℝ) (cost : ℝ)
    (bound : ∀ h, (∀ a, Fresh prior a → Fresh h a) → ∀ t, |f h t - g h t| ≤ cost) :
    |(scope .raw p).expect prior f - (scope .raw p).expect prior g| ≤ cost := by
  induction p generalizing prior with
  | done t => exact bound prior (fun _ => id) t
  | query k next ih =>
    simp only [scope,Algo.expect]
    split
    · exact ih _ prior bound
    · refine (average _ _ (fun _ => cost) ?_).trans (Fintype.expect_const _).le
      intro y
      apply ih
      intro h fresh
      apply bound h
      intro a clean
      apply fresh
      intro e he
      rcases List.mem_append.mp he with mem | mem
      · exact clean e mem
      · obtain rfl := List.mem_singleton.mp mem
        exact nofun

open Ironwood.Privacy.RS.Concrete

def firstTree (w : Composition.Word) :=
  commit (s := First.schedule) (n := 4) 0 rfl (encoded First.schedule w)

def entry (w : Composition.Word) (a : Stamp) : Algo Online.Oracle EntryPin :=
  .query ⟨.first a,.entry⟩ fun points =>
    .done ⟨points,fun i => evaluate (points i) Plan.start w⟩

/-- The entry values are the anchor component of the privacy disclosure. -/
theorem entryValues (c : Ironwood.Privacy.RS.Concrete.Coins First.schedule)
    (w : Composition.Word) :
    (fun i => evaluate (c.anchors i) Plan.start w) = (disclose c Plan.start w).2.1 := rfl

/-- The same oracle key supplies the verifier's points. The claim may be
chosen later, after the inner proof and bridge. -/
theorem entryExact (w : Composition.Word) (a : Stamp) (h : Online.Log) (pin : EntryPin)
    (seen : (entry w a).replay h = some pin) (claim : Boundary.Claim) (valid : claim.holds w) :
    Check.Pass h (atKey (.first a) (Check.ask (O := Online.Reply (.first a)) .entry)) pin.points ∧
    (Folding.start (s := First.shape) claim pin.points pin.values).exact w := by
  rw [entry,Algo.replay,Option.bind_eq_some_iff] at seen
  obtain ⟨points,hit,out⟩ := seen
  rw [Algo.replay,Option.some.injEq] at out
  subst pin
  refine ⟨?_,trivial,valid,fun _ => rfl,fun i => Fin.elim0 i⟩
  rw [pass_key,Check.pass_ask,Outer.Family.lookup]
  exact hit

abbrev FirstTree := Tree First.schedule.logN

variable {A : Type}

private theorem inRange {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ)
    (ok : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) : (𝔼 i, f i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.expect_nonneg fun i _ => (ok i).1,
   Finset.expect_le Finset.univ_nonempty fun i _ => (ok i).2⟩

private theorem boundedDraws (p : Algo Online.Oracle A) (l : Online.Log)
    (pay : Online.Log → A → ℝ) (bound : ∀ l y, pay l y ∈ Set.Icc 0 1) :
    p.expect l pay ∈ Set.Icc 0 1 ∧ independent p l pay ∈ Set.Icc 0 1 := by
  induction p generalizing l with
  | done => exact ⟨bound ..,bound ..⟩
  | query k f ih =>
    rw [Algo.expect,independent]
    constructor
    · split
      · exact (ih _ _).1
      · exact inRange _ fun i => (ih i _).1
    · split
      · split
        · exact (ih _ _).2
        · exact inRange _ fun i => (ih i _).2
      · exact inRange _ fun i => (ih i _).2

/-- The continuation can retain the cached tree, inspect the trial state
and continue on the populated oracle. A refusal can also be observed. -/
def trial (x : Security.Public) (w : Composition.Word) (h : Online.Log)
    (send : FirstTree → Stamp → Algo Online.Oracle A)
    (run : Algo Online.Oracle A → Online.Log → (Online.Log → A → ℝ) → ℝ)
    (pay : FirstTree → Stamp → Online.Log → A → ℝ) :=
  (firstTree w).expect h fun l t => 𝔼 d : Digest,
    let a := Reference.stamp x ⟨d,t.digest⟩
    run (send t a) l (pay t a)

theorem trialBound (x : Security.Public) (w : Composition.Word) (h : Online.Log)
    (send : FirstTree → Stamp → Algo Online.Oracle A)
    (pay : FirstTree → Stamp → Online.Log → A → ℝ)
    (bounded : ∀ t a l y, pay t a l y ∈ Set.Icc 0 1)
    (replace : ∀ t a l, Fresh l a →
      (send t a).expect l (pay t a) = independent (send t a) l (pay t a)) :
    |trial x w h send Algo.expect pay - trial x w h send independent pay| ≤
      (h.length : ℝ) / 2^256 := by
  unfold trial firstTree commit
  apply rawBound
  intro l fresh t
  let stamp := fun d => Reference.stamp x ⟨d,t.digest⟩
  have hit := stale h stamp (fun _ _ eq => congrArg Stamp.state eq)
    (fun d => ¬Fresh h (stamp d)) (fun _ ok => not_not.mpr ok)
  rw [FiatShamir.Blake3.stateSize,Nat.cast_pow,Nat.cast_ofNat] at hit
  apply le_trans _ hit
  unfold DriftLab.Coding.chance
  apply average
  intro d
  by_cases good : Fresh h (stamp d)
  · rw [ite_eq_right (not_not.mpr good),replace _ _ _ (fresh _ good),sub_self,abs_zero]
  · rw [ite_eq_left good,abs_sub_le_iff]
    obtain ⟨u,v⟩ := boundedDraws (send t (stamp d)) l _ (bounded t (stamp d))
    exact ⟨(sub_le_self _ v.1).trans u.2,(sub_le_self _ u.1).trans v.2⟩

theorem entryBound (x : Security.Public) (w : Composition.Word) (h : Online.Log)
    (pay : FirstTree → Stamp → Online.Log → EntryPin → ℝ)
    (bounded : ∀ t a l pin, pay t a l pin ∈ Set.Icc 0 1) :
    |trial x w h (fun _ => entry w) Algo.expect pay - trial x w h (fun _ => entry w) independent pay| ≤
      (h.length : ℝ) / 2^256 := by
  apply trialBound _ _ _ _ _ bounded
  intro t a l fresh
  have miss : l.lookup ⟨.first a,.entry⟩ = none := by
    cases e : l.lookup ⟨.first a,.entry⟩ with
    | none => rfl
    | some y => exact (fresh _ (DriftLab.Log.mem_of_lookup e) rfl).elim
  simp only [entry,Algo.expect,independent,branch,reduceCtorEq,ite_false,miss]

end Review.OuterProof
