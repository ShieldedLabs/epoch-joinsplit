import Review.Schedule

/-! Concatenate locally distinct searches in disjoint typed contexts.
Raw queries keep their normal lookup behavior, even across stages. -/
noncomputable section
namespace Review.OuterProof
open DriftLab Ironwood Boundary Check Online Outer Sender
open scoped Classical
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 160000

variable {A B : Type}

private def once (free : Request → Prop) : Algo Online.Oracle A → Prop
  | .done _ => True
  | .query k f =>
    if branch k.1 = none then ∀ y, once free (f y)
    else free k ∧ ∀ y, once (fun i => free i ∧ i ≠ k) (f y)

private theorem replaceOnce (p : Algo Online.Oracle A) (h : Online.Log)
    (free : Request → Prop) (ok : once free p) (fresh : ∀ k, free k → branch k.1 ≠ none → h.lookup k = none)
    (pay : Online.Log → A → ℝ) : p.expect h pay = independent p h pay := by
  induction p generalizing h free with
  | done => rfl
  | query k f ih =>
    rw [Algo.expect,independent]
    rw [once] at ok
    by_cases raw : branch k.1 = none
    · rw [ite_eq_left raw] at ok ⊢
      cases hit : h.lookup k with
      | some y => exact ih _ _ _ (ok y) fresh
      | none =>
        apply Finset.expect_congr rfl
        intro y _
        apply ih _ _ _ (ok y)
        intro i avail structured
        rw [DriftLab.Log.lookup_append,fresh i avail structured]
        by_cases eq : k = i
        · subst i
          exact (structured raw).elim
        · simp [DriftLab.Log.lookup,eq]
    · rw [ite_eq_right raw] at ok ⊢
      rw [fresh k ok.1 raw]
      apply Finset.expect_congr rfl
      intro y _
      apply ih _ _ _ (ok.2 y)
      intro i avail structured
      rw [DriftLab.Log.lookup_append,fresh i avail.1 structured]
      simp [DriftLab.Log.lookup,Ne.symm avail.2]

private theorem more (p : Algo Online.Oracle A) {P Q : Request → Prop}
    (ok : once P p) (le : ∀ k, P k → Q k) : once Q p := by
  induction p generalizing P Q with
  | done => trivial
  | query k f ih =>
    rw [once] at ok ⊢
    split <;> rename_i eq
    · rw [ite_eq_left eq] at ok
      exact fun y => ih _ (ok y) le
    · rw [ite_eq_right eq] at ok
      exact ⟨le _ ok.1,fun y => ih _ (ok.2 y) (fun i h => ⟨le i h.1,h.2⟩)⟩

private theorem scopedBind (c : Context) (p : Algo (Online.Reply c) A)
    (f : A → Algo Online.Oracle B) (free : Request → Prop)
    (structured : branch c ≠ none) (ok : unique (fun k => free ⟨c,k⟩) p)
    (rest : ∀ x, once (fun k => free k ∧ k.1 ≠ c) (f x)) :
    once free ((scope c p).bind f) := by
  induction p generalizing free with
  | done x => exact more _ (rest x) (fun _ h => h.1)
  | query k g ih =>
    rw [scope,Algo.bind,once,ite_eq_right structured]
    refine ⟨ok.1,fun y => ih y _ ?_ ?_⟩
    · have eq (i : Online.Input c) : (⟨c,i⟩ : Request) ≠ ⟨c,k⟩ ↔ i ≠ k := by simp
      simpa only [eq] using ok.2 y
    · exact fun x => more _ (rest x) (fun i h =>
        ⟨⟨h.1,fun eq => h.2 (congrArg Sigma.fst eq)⟩,h.2⟩)

private theorem stageBind (c : Context) (p : Check (Online.Reply c) A)
    (f : A → Check Online.Oracle B) (free : Request → Prop)
    (structured : branch c ≠ none) (ready : ∀ i, free ⟨c,i⟩)
    (ok : unique (fun _ => True) p.run)
    (rest : ∀ x, once (fun k => free k ∧ k.1 ≠ c) (f x).run) :
    once free (atKey c p >>= f).run := by
  apply scopedBind c p.run _ _ structured
  · rwa [show (fun k => free ⟨c,k⟩) = (fun _ => True) from funext fun i => eq_true (ready i)]
  · rintro (_|x)
    · trivial
    · exact rest x

private theorem rawBind (p : Algo (Online.Reply .raw) A) (f : A → Check Online.Oracle B)
    (free : Request → Prop) (rest : ∀ x, once free (f x).run) :
    once free (useAlgo (scope .raw p) >>= f).run := by
  induction p with
  | done x => exact rest x
  | query k g ih => exact fun y => ih y

private theorem returnMap (p : Check Online.Oracle A) (f : A → B)
    (free : Request → Prop) (ok : once free p.run) :
    once free (p >>= fun a => pure (f a)).run := by
  change once free (p.run.bind _)
  generalize p.run = q at *
  induction q generalizing free with
  | done x => cases x <;> trivial
  | query k g ih =>
    rw [Algo.bind,once]
    rw [once] at ok
    split <;> rename_i eq
    · rw [ite_eq_left eq] at ok
      exact fun y => ih y _ (ok y)
    · rw [ite_eq_right eq] at ok
      exact ⟨ok.1,fun y => ih y _ (ok.2 y)⟩

def Trials.Distinct (ids : Trials) :=
  ids.first.Nodup ∧ ids.second.Nodup ∧ ids.third.Nodup ∧ ids.link.Nodup

theorem fullDistinct : full.Distinct := by
  simp only [Trials.Distinct,full,Link.trials]
  exact ⟨List.nodup_finRange _,List.nodup_finRange _,List.nodup_finRange _,
    (List.nodup_finRange (2^32)).map (f := fun i => (i,(default : Wire.ProbeId)))
      (fun _ _ eq => congrArg Prod.fst eq)⟩

variable (ids : Trials) (ok : ids.Distinct) (w : Composition.Word)
    (claim : Stamp → EntryPin → Boundary.Claim)

private theorem pureOnce (free : Request → Prop) (x : A) :
    once free (pure x : Check Online.Oracle A).run := by trivial

attribute [local irreducible] once Tree.build
include ok
private theorem laterOnce (tree : FirstTree) (a : Stamp) (r : FirstResult) :
    once (fun k => branch k.1 = some a ∧ k.1 ≠ .first a) (afterFirst ids w tree a r).run := by
  dsimp only [afterFirst,commit]
  refine rawBind _ _ _ ?_
  intro middle
  refine stageBind _ _ _ _ ?_ ?_ ?_ ?_
  · exact nofun
  · exact fun _ => ⟨rfl,nofun⟩
  · exact uniqueNext _ ok.2.2.2 _ _ _ _ _ ok.2.1
  intro y
  refine rawBind _ _ _ ?_
  intro last
  refine stageBind _ _ _ _ ?_ ?_ ?_ ?_
  · exact nofun
  · exact fun _ => ⟨⟨rfl,nofun⟩,nofun⟩
  · exact uniqueNext _ ok.2.2.2 _ _ _ _ _ ok.2.2.1
  intro z
  refine stageBind _ _ _ _ ?_ ?_ ?_ ?_
  · exact nofun
  · exact fun _ => ⟨⟨⟨rfl,nofun⟩,nofun⟩,nofun⟩
  · exact uniqueTerminal _ ok.2.2.2 _ _ _
  intro _
  exact pureOnce _ _

private theorem allOnce (tree : FirstTree) (a : Stamp) :
    once (fun k => branch k.1 = some a) (send ids w claim tree a).run := by
  let localFirst : Check (Online.Reply (.first a)) FirstResult :=
    ⟨.query .entry fun p =>
      let pin : EntryPin := ⟨p,fun i => Binary.eval (p i) w⟩
      let start := Folding.start (s := First.shape) (claim a pin) p pin.values
      (do
        let r ← Sender.rounds Routes.Closed ids.first First.shape.depth start w
        pure (pin,r) : Check (Online.Reply (.first a)) FirstResult).run⟩
  change once _ (atKey (.first a) localFirst >>= fun r => do
    let p ← afterFirst ids w tree a r
    pure (⟨a,claim a r.1⟩,p) : Check Online.Oracle (Statement × Proof)).run
  refine stageBind _ _ _ _ (by exact nofun) (fun _ => rfl) ?_ ?_
  · refine ⟨trivial,fun points => ?_⟩
    apply Sender.finish
    apply Sender.uniqueRounds _ _ ok.1
    rintro _ _ eq _
    refine ⟨trivial,?_⟩
    rintro rfl
    cases eq
  · intro r
    exact returnMap _ _ _ (laterOnce ids ok w tree a r)

theorem senderDraws (tree : FirstTree) (a : Stamp) (h : Online.Log) (fresh : Fresh h a)
    (pay : Online.Log → Option (Statement × Proof) → ℝ) :
    (send ids w claim tree a).run.expect h pay =
      independent (send ids w claim tree a).run h pay := by
  apply replaceOnce _ _ _ (allOnce ids ok w claim tree a)
  intro k used _
  cases e : h.lookup k with
  | none => rfl
  | some y => exact (fresh _ (DriftLab.Log.mem_of_lookup e) used).elim

end Review.OuterProof
