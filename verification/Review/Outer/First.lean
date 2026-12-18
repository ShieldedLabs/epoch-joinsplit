import Review.Outer.Trial
import Review.Outer.Unique

/-! The first stage of the standalone outer argument. The public claim may
depend on the stamp and entry evaluations. Recovery additionally runs the
inner and bridge oracles between the entry query and these folds. -/
noncomputable section
namespace Review.OuterProof
open Drift Ironwood Boundary Online Outer Inner Check
open Outer.Family (slice)
open Outer.Routes (Closed)
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

abbrev FirstResult := EntryPin × Sender.Result First.shape First.shape.depth

variable (ids : List (Folding.Nonce First.shape)) (w : Composition.Word)
  (claim : Stamp → EntryPin → Boundary.Claim)

def localFirst (a : Stamp) : Check (Online.Reply (.first a)) FirstResult :=
  ⟨.query .entry fun p =>
    let pin : EntryPin := ⟨p,fun i => Binary.eval (p i) w⟩
    let start := Folding.start (s := First.shape) (claim a pin) p pin.values
    (do
      let r ← Sender.rounds Closed ids First.shape.depth start w
      pure (pin,r) : Check (Online.Reply (.first a)) FirstResult).run⟩

def first (a : Stamp) := scope (.first a) (localFirst ids w claim a).run

theorem firstTrace (a : Stamp) (h : Online.Log) (z : FirstResult)
    (sent : (first ids w claim a).replay h = some (some z)) :
    (entry w a).replay h = some z.1 ∧
    Pass (slice h (.first a)) (Sender.rounds Closed ids First.shape.depth
      (Folding.start (s := First.shape) (claim a z.1) z.1.points z.1.values) w) z.2 := by
  rw [first,localFirst,scope,Algo.replay,Option.bind_eq_some_iff] at sent
  obtain ⟨points,hit,run⟩ := sent
  rw [scope_replay] at run
  change Pass _ (_ >>= _) _ at run
  simp only [pass_bind,pass_pure] at run
  obtain ⟨r,ok,rfl⟩ := run
  refine ⟨?_,ok⟩
  rw [entry,Algo.replay,hit]
  rfl

/-- For every released first stage, the public verifier recovers the
same exit and the private column is the correct projection. -/
theorem firstCorrect (a : Stamp) (h : Online.Log) (pin : EntryPin)
    (r : Sender.Result First.shape First.shape.depth)
    (sent : (first ids w claim a).replay h = some (some (pin,r)))
    (valid : (claim a pin).holds w) (lin : (claim a pin).quadratic = 0) :
    Pass h (atKey (.first a) (ask (O := Online.Reply (.first a)) .entry)) pin.points ∧
    Pass h (atKey (.first a) (folds (O := Closed)
      (Folding.start (s := First.shape) (claim a pin) pin.points pin.values) r.message)) r.exit ∧
    r.exit.exact r.column ∧ Wire.linear r.exit ∧ r.exit.path.apply w = r.column := by
  obtain ⟨seen,ok⟩ := firstTrace ids w claim a h (pin,r) sent
  obtain ⟨entryHit,exact⟩ := entryExact w a h _ seen _ valid
  obtain ⟨played,rest⟩ := Sender.correct Closed ids _ w _ w _ rfl exact lin ok
  refine ⟨entryHit,?_,rest⟩
  rw [pass_key,folds,pass_use]
  exact played

theorem firstBound (distinct : ids.Nodup) (x : Security.Public) (h : Online.Log)
    (pay : FirstTree → Stamp → Online.Log → Option FirstResult → ℝ)
    (bounded : ∀ t a l r, pay t a l r ∈ Set.Icc 0 1) :
    |trial x w h (fun _ => first ids w claim) Algo.expect pay - trial x w h (fun _ => first ids w claim) independent pay| ≤
      (h.length : ℝ) / 2^256 := by
  apply trialBound _ _ _ _ _ bounded
  intro t a l fresh
  have miss (i : Online.Input (.first a)) : l.lookup ⟨.first a,i⟩ = none := by
    cases e : l.lookup ⟨.first a,i⟩ with
    | none => rfl
    | some y => exact (fresh _ (Drift.Log.mem_of_lookup e) rfl).elim
  simp only [first,localFirst,scope,Algo.expect,independent,branch,reduceCtorEq,ite_false,miss]
  apply Finset.expect_congr rfl
  intro points _
  apply Sender.draws (.first a) (by simp [branch]) _ _ (fun k => k ≠ .entry)
  · apply Sender.finish
    apply Sender.uniqueRounds _ ids distinct
    rintro _ _ eq _ rfl
    cases eq
  · intro i ne
    rw [Drift.Log.lookup_append,miss]
    have neq : (⟨.first a,.entry⟩ : Request) ≠ ⟨.first a,i⟩ := by simpa using Ne.symm ne
    simp [Drift.Log.lookup,neq]

/-- All four folds with the full 19-bit nonce range, including refusal.
The observation may depend on failed nonce queries and all private outputs. -/
theorem firstStage (x : Security.Public) (h : Online.Log)
    (pay : FirstTree → Stamp → Online.Log → Option FirstResult → ℝ)
    (bounded : ∀ t a l r, pay t a l r ∈ Set.Icc 0 1) :
    let send := fun _ : FirstTree => first (List.finRange _) w claim
    |trial x w h send Algo.expect pay - trial x w h send independent pay| ≤
      (h.length : ℝ) / 2^256 :=
  firstBound _ w claim (List.nodup_finRange _) x h pay bounded

end Review.OuterProof
