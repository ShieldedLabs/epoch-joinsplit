import Boundary.Compression.Recovery

/-! Intermediate result. One log, any number of public statements, and the
actual application relation. No efficiency or Fiat–Shamir premise is hidden
in this statement. The raw oracle simulation is a separate obligation. -/
noncomputable section
namespace Ironwood.Boundary
open Ironwood.Composition Online
open scoped Classical

abbrev Choose := Online.Log → Stamp → EntryPin → Security.Public × Layout

variable {C : R1CS.ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)

def policy (f : Choose) : Adaptive.Policy := fun h a p =>
  let z := f h a p
  (binary d z.1,z.2)

def chosen (f : Choose) (h : Online.Log) (t : Composition.Transcript) :=
  f (Adaptive.prior h t.outer.a t.pin) t.outer.a t.pin

def Failure (s : Codes) (f : Choose) (h : Online.Log) : Prop :=
  ∃ t : Composition.Transcript,
    let z := chosen f h t
    t.Accepts (s t.outer.a) (binary d z.1) z.2 h ∧
    ¬∃ w, extract d cert (s t.outer.a) z.1 z.2 h t = some w ∧ Security.Opens z.1 w

set_option maxHeartbeats 900000 in
theorem covered {s f} (h : Online.Log) (safe : Commitment.Safe Commitment.LaneCodec.iv (raw h))
    (early : hits h < 1) (bad : Failure d cert s f h) : Adaptive.FailureAt (policy d f) s h := by
  obtain ⟨t,pass,miss⟩ := bad
  let z := chosen f h t
  refine ⟨t,?_⟩
  simp only [Adaptive.selectAt,policy]
  refine ⟨publicPrefix d z.1,pass,?_⟩
  rintro ⟨w,found,sol⟩
  obtain ⟨result,decoded,valid⟩ := opens d cert z.1 w sol
  apply miss
  refine ⟨result,?_,valid⟩
  change t.extract (s t.outer.a) (binary d z.1) z.2 h = some w at found
  unfold extract
  rw [ite_eq_left (And.intro safe early),found,Option.bind_some]
  exact decoded

theorem extraction_bound {s : Codes} (ok : ∀ a, Valid (s a)) (f : Choose) {X : Type}
    (p : Drift.Algo Online.Oracle X) :
    p.prob (fun l _ => Failure d cert s f l) ≤ p.expect [] (fun l _ => Composition.bound l) :=
  Adaptive.controlAt (policy d f) ok (covered d cert) p

-- Call depth bounds fresh entries, even if a program retries known keys.
def Calls {X : Type} : Drift.Algo Online.Oracle X → ℕ → Prop
  | .done _, _ => True
  | .query .., 0 => False
  | .query _ next, n+1 => ∀ x, Calls (next x) n

theorem spend {X : Type} (p : Drift.Algo Online.Oracle X) (h : Online.Log)
    {n : ℕ} (cap : Calls p n) :
    p.expect h (fun l _ => ceiling l.length) ≤ ceiling (h.length + n) := by
  induction p generalizing h n with
  | done => exact ceiling_mono (Nat.le_add_right _ _)
  | query i next ih =>
    cases n with
    | zero => exact False.elim cap
    | succ n =>
      rw [Drift.Algo.expect]
      split
      · exact (ih _ _ (cap _)).trans (ceiling_mono (by omega))
      · apply Finset.expect_le Finset.univ_nonempty
        intro x _
        exact (ih x _ (cap x)).trans (ceiling_mono (by simp; omega))

theorem ideal {u : Security.Setup} (good : Ready u) (f : Choose) {X : Type}
    (p : Drift.Algo Online.Oracle X) {n : ℕ} (cap : Calls p n) :
    p.prob (fun l _ => Failure d cert (setup u) f l) ≤ ceiling n := by
  have le := extraction_bound d cert good.valid f p
  have bound := spend p [] cap
  rw [List.length_nil,zero_add] at bound
  exact le.trans ((p.expect_mono _ _ _ (fun l _ => bound_le l)).trans bound)

end Ironwood.Boundary
