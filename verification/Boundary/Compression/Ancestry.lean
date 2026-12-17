import Boundary.Compression.Recognition

/-! Backward traversal of an arbitrary compression chain. This works for
mixed flags and variable-length messages. It follows only CV dependencies,
never a continuation counter whose reply is used as field data. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab FiatShamir.Blake3 Ironwood.Commitment
set_option maxHeartbeats 550000

inductive Path (d : Digest) (l : History) : Digest → List Key → Prop
  | start : Path d l d []
  | step {k : Key} {keys : List Key} {y : Security.Answer}
      (prev : Path d l k.1 keys) (record : l.lookup k = some y) :
      Path d l y.1 (keys ++ [k])

/-- Single reverse scan. The returned pair records both the initial
digest and the keys in forward order. -/
def ancestry (h : History) : Digest → Digest × List Key :=
  List.reverseRec (motive := fun _ => Digest → Digest × List Key) (fun cv => (cv,[]))
    (fun _ e prev cv =>
      if cv = e.output.1 then
        let (d,keys) := prev e.input.1
        (d,keys ++ [e.input])
      else prev cv) h

variable {iv d cv : Digest} {h l t : History} {keys : List Key} {e : DriftLab.Entry Answer}

theorem ordered (h : History) (cv : Digest) :
    (ancestry h cv).2.Sublist (h.map DriftLab.Entry.input) := by
  induction h using List.reverseRecOn generalizing cv with
  | nil => simp [ancestry]
  | append_singleton h e ih =>
    by_cases eq : cv = e.output.1
    · simpa [ancestry,eq] using (ih e.input.1).append_right [e.input]
    · simpa [ancestry,eq] using (ih cv).trans (List.sublist_append_left _ [e.input])

theorem no_output (miss : ∀ a ∈ h, a.output.1 ≠ d) : ancestry h d = (d,[]) := by
  induction h using List.reverseRecOn with
  | nil => simp [ancestry]
  | append_singleton h e ih =>
    have ne := (miss e (by simp)).symm
    have prev := ih fun a ha => miss a (List.mem_append_left _ ha)
    simpa [ancestry,ne] using prev

theorem Path.recover (path : Path d l cv keys)
    (ok : Safe iv l) (domain : ∀ a ∈ l, a.output.1 ≠ d)
    (cut : h <+: l) (fixed : Fixed h l cv) : ancestry h cv = (d,keys) := by
  induction path generalizing h with
  | start => exact no_output fun a mem => domain a (cut.subset mem)
  | @step k keys y prev record ih =>
    have read : producer h y.1 = some k := fixed _ (Log.mem_of_lookup record) rfl
    clear fixed
    induction h using List.reverseRecOn with
    | nil => simp [producer] at read
    | append_singleton h e rec =>
      by_cases eq : y.1 = e.output.1
      · have key : e.input = k := by simpa [producer,eq] using read
        obtain ⟨t,rfl⟩ := cut
        have early := ok.pin (d := e.input.1) (.inl rfl)
        rw [key] at early
        have left := ih (h := h) ⟨[e] ++ t,by simp⟩ early
        simp [ancestry,eq,key] at left ⊢
        exact ⟨left ▸ rfl,by rw [left]⟩
      · have prior : producer h y.1 = some k := by simpa [producer,eq] using read
        simpa [ancestry,eq] using rec ((List.prefix_append ..).trans cut) prior

theorem Path.before (path : Path d (h ++ [e] ++ t) e.input.1 keys)
    (good : ¬Entry.Bad d (h ++ [e] ++ t)) :
    ancestry h e.input.1 = (d,keys) ∧ keys.Sublist (h.map DriftLab.Entry.input) := by
  have ok := not_not.mp (not_or.mp good).1
  have back := path.recover ok (fun _ => avoids good)
    (h := h) ⟨[e] ++ t,by simp⟩ (ok.pin (.inl rfl))
  have sub := ordered h e.input.1
  rw [back] at sub
  exact ⟨back,sub⟩

theorem iv_fresh (safe : Safe iv l) : ∀ a ∈ l, a.output.1 ≠ iv := by
  intro a mem
  obtain ⟨m,u,rfl⟩ := List.append_of_mem mem
  clear mem
  change Safe iv (m ++ ([a] ++ u)) at safe
  rw [← List.append_assoc] at safe
  have first : Safe iv (m ++ [a]) := by
    induction u using List.reverseRecOn with
    | nil => simpa using safe
    | append_singleton u b ih =>
      rw [← List.append_assoc] at safe
      exact ih safe.split.1
  intro eq
  exact first.split.2.1 (by simp [Chain.avoid,eq])

theorem Path.unique {a : List Key} (p : Path d l cv keys) (q : Path d l cv a)
    (ok : Safe iv l) (domain : ∀ e ∈ l, e.output.1 ≠ d) : keys = a := by
  have fixed : Fixed l l cv := by
    intro e mem eq
    rw [← eq]
    exact ok.here e mem
  exact (Prod.mk.inj ((p.recover ok domain (List.prefix_refl _) fixed).symm.trans
    (q.recover ok domain (List.prefix_refl _) fixed))).2

end Ironwood.Boundary.Simulator
