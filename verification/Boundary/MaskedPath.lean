import Boundary.Program
import Ironwood.Composition.Tape
import Mathlib.Data.List.Nodup

/-! A public trial is shared across pad interpretations. Keep exactly
the calls made by this execution, in their original log order. Failed
and speculative trials cannot shadow them after unmasking. -/
noncomputable section
namespace Ironwood.Boundary.RSM3.InnerCheck
open DriftLab Ironwood.Inner Ironwood.Composition
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

abbrev Clear := InnerTape.Reply
abbrev tags : Attempts.Schedule InnerTape.Request := Ironwood.Inner.schedule work
abbrev Label := Attempts.Label
abbrev History := Log Draw
variable {X Y : Type} {l : History}

inductive Plays (l : History) :
    (Pads → Algo Clear X) → List Label → (Pads → X) → Prop
  | done (out : Pads → X) : Plays l (fun w => .done (out w)) [] out
  | step (m : Masked) (a : Draw m) (name : Label)
      (seen : l.lookup m = some a)
      (same : ∀ w, (m.clear w).2 = name)
      (legal : ∀ w, Attempts.legal tags (m.clear w).1 name)
      (x : ∀ w, Clear (m.clear w).1)
      (passed : ∀ w, Attempts.decode (m.read w a) = some (x w))
      (next : ∀ w, Clear (m.clear w).1 → Algo Clear X)
      {names : List Label} {out : Pads → X}
      (tail : Plays l (fun w => next w (x w)) names out) :
      Plays l (fun w => .query (m.clear w).1 (next w)) (name :: names) out

variable {g : Pads → Algo Clear X} {a b : List Label} {out : Pads → X}

theorem Plays.bind (path : Plays l g a out) (k : Pads → X → Algo Clear Y)
    {z : Pads → Y} (more : Plays l (fun w => k w (out w)) b z) :
    Plays l (fun w => (g w).bind (k w)) (a ++ b) z := by
  induction path with
  | done => exact more
  | step m r name seen same legal x passed next tail ih =>
    exact .step m r name seen same legal x passed
      (fun w y => (next w y).bind (k w)) (ih more)

theorem Plays.support (path : Plays l g a out) :
    ∃ used : History, used ⊆ l ∧
      (∀ w, used.map (fun e => (e.input.clear w).2) = a) ∧
      ∀ w (h : Log Trial), (∀ e ∈ used,
        h.lookup (read w e).input = some (read w e).output) →
        (Attempts.check tags (g w) a).replay h = some (some (out w)) := by
  induction path with
  | done => exact ⟨[],List.nil_subset _,fun _ => rfl,fun _ _ _ => rfl⟩
  | step m r name seen same legal x passed next tail ih =>
    obtain ⟨es,sub,names,replay⟩ := ih
    refine ⟨⟨m,r⟩::es,List.cons_subset.mpr ⟨Log.mem_of_lookup seen,sub⟩,
      fun w => by rw [List.map_cons,names,same],?_⟩
    intro w h hits
    have hit : h.lookup (m.clear w) = some (m.read w r) := hits ⟨m,r⟩ (by simp)
    rw [Attempts.check,ite_eq_left (legal w),Algo.replay,← same w,hit]
    simp only [Option.bind_some,passed]
    exact replay w h fun e he => hits e (List.mem_cons_of_mem _ he)

private theorem find {es : History} (w : Pads) (e : DriftLab.Entry Draw)
    (mem : e ∈ es) (unique : ∀ j ∈ es, (j.input.clear w).2 = (e.input.clear w).2 → j = e) :
    Log.lookup (es.map (read w)) (read w e).input = some (read w e).output := by
  induction es with
  | nil => simp at mem
  | cons j es ih =>
    by_cases eq : (read w j).input = (read w e).input
    · have := unique j (by simp) (congrArg Prod.snd eq)
      subst j
      simp [Log.lookup]
    · have ne : e ≠ j := fun h => eq (h ▸ rfl)
      have tail := ih ((List.mem_cons.mp mem).resolve_left ne)
        (fun i hi => unique i (List.mem_cons_of_mem _ hi))
      simpa only [List.map_cons,Log.lookup,List.findSome?_cons,eq,dite_false] using tail

theorem Plays.replay (path : Plays l g a out) (distinct : a.Nodup) :
    ∃ h : History, h.Sublist l ∧ ∀ w,
      (Attempts.check tags (g w) a).replay (h.map (read w)) = some (some (out w)) := by
  obtain ⟨es,sub,names,play⟩ := path.support
  let h := l.filter fun e => decide (e ∈ es)
  refine ⟨h,List.filter_sublist,fun w => play w _ ?_⟩
  intro e he
  have nodup : (es.map (fun j => (j.input.clear w).2)).Nodup := by rw [names]; exact distinct
  apply find (es := h) w e (by simp [h,sub he,he])
  intro j hj
  exact List.inj_on_of_nodup_map nodup (by simpa using (List.mem_filter.mp hj).2) he

def Follows (t : InnerTape) (l : History) (g : Pads → Algo Clear X) (names : List Label) :=
  Plays l g names (fun w => run t.oracle (g w))

variable {t : InnerTape}

theorem Follows.bind (path : Follows t l g a) (k : Pads → X → Algo Clear Y)
    (more : Follows t l (fun w => k w (run t.oracle (g w))) b) :
    Follows t l (fun w => (g w).bind (k w)) (a ++ b) := by
  unfold Follows at *
  simp only [run_bind]
  exact path.bind k more

theorem Follows.done (out : Pads → X) :
    Follows t l (fun w => .done (out w)) [] := Plays.done out

theorem Follows.replays {I : Circuit} {cipher : Pads}
    (path : Follows t l (fun w => (inner I InnerTape.fixed closed).reduce ()
      (cipher.unmask w).wire) a) (distinct : a.Nodup) :
    Replays I l (t.plan I cipher) a := by
  have same : output (t.plan I cipher) = fun w =>
      run t.oracle ((inner I InnerTape.fixed closed).reduce () (cipher.unmask w).wire) := by
    funext w
    obtain ⟨coeff,coins⟩ := t.public_data I (cipher.unmask w) cipher
    rw [t.reduce,coeff,coins]
    rfl
  obtain ⟨h,sub,ok⟩ := Plays.replay path distinct
  refine ⟨h,sub,fun w => ?_⟩
  simp only [check,tagged,Attempts.protocol,inner,public_reduction I (fixed 0) closed InnerTape.fixed,
    same]
  exact ok w

end Ironwood.Boundary.RSM3.InnerCheck
