import Boundary.Compression.InnerAssign
import Ironwood.Privacy.Simulation.Inner

/-! Execute the actual inner verifier on each interpretation of the
same ciphertext. Query evidence is shared across all pads. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Ironwood.Inner Ironwood.Composition Ironwood.Privacy
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {X Y : Type} {s : Online.Stamp} {p : Online.EntryPin} {h : Online.Log}
  {g : Pads → Algo ClearCoins X} {a b : List Attempts.Label} {out : Pads → X}

theorem Plays.bind (path : Plays h s p g a out) (k : Pads → X → Algo ClearCoins Y)
    {z : Pads → Y} (more : Plays h s p (fun w => k w (out w)) b z) :
    Plays h s p (fun w => (g w).bind (k w)) (a ++ b) z := by
  induction path with
  | done => exact more
  | step m r name seen same legal x passed next tail ih =>
    exact .step m r name seen same legal x passed
      (fun w y => (next w y).bind (k w)) (ih more)

def Follows (t : InnerTape) (h : Online.Log) (s : Online.Stamp) (p : Online.EntryPin)
    (g : Pads → Algo ClearCoins X) (names : List Attempts.Label) :=
  Plays h s p g names (fun w => run t.oracle (g w))

variable {t : InnerTape}

theorem Follows.bind (path : Follows t h s p g a) (k : Pads → X → Algo ClearCoins Y)
    (more : Follows t h s p (fun w => k w (run t.oracle (g w))) b) :
    Follows t h s p (fun w => (g w).bind (k w)) (a ++ b) := by
  unfold Follows at *
  simp only [run_bind]
  exact path.bind k more

theorem Follows.done (out : Pads → X) :
    Follows t h s p (fun w => .done (out w)) [] := Plays.done out

theorem Follows.replays {I : Circuit} {cipher : Pads}
    {sel : Select} {l : Speculation.RawLog} {c : Codec} {d : Security.Digest}
    (path : Follows t h s p
      (fun w => (inner I (fixed 0) closed).reduce () (cipher.unmask w).wire) a)
    (walk : Walk (dispatch d sel) l h c) (safe : Labeled sel) :
    Replays I (Outer.Family.slice h (.inner s p)) (t.plan I cipher) a := by
  apply Plays.replays _ walk safe
  have same : output (t.plan I cipher) = fun w =>
      run t.oracle ((inner I (fixed 0) closed).reduce () (cipher.unmask w).wire) := by
    funext w
    obtain ⟨coeff,coins⟩ := t.public_data I (cipher.unmask w) cipher
    rw [t.reduce,coeff,coins]
    rfl
  rw [same]
  exact path

variable {st : Stage} {block : FieldStream.Block} {u : Pads → Round st}

def Receipt (t : InnerTape) (h : Online.Log) (s : Online.Stamp) (p : Online.EntryPin)
    (block : FieldStream.Block) (u : Pads → Round st) :=
  (label block).2 ≠ 0xffffffffffffffff ∧
  ∃ (q : Round st) (x : st.Coins),
    h.lookup (q.key u s p block) = some (Round.parse block q x) ∧
    ∀ w, Attempts.decode (Round.parse block (u w) x) = some (t.oracle (u w).query)

theorem Receipt.follows (r : Receipt t h s p block u)
    (k : ∀ w, ClearCoins (u w).query → X) :
    Follows t h s p (fun w => .query (u w).query (fun y => .done (k w y))) [label block] := by
  obtain ⟨small,q,x,seen,passed⟩ := r
  refine Plays.step (Round.hide block q u) (Round.parse block q x) (label block) seen
    (fun _ => rfl) (fun w => legal_round (u w) small)
    (fun w => t.oracle (u w).query) ?_ (fun w y => .done (k w y))
    (Plays.done (fun w => k w (t.oracle (u w).query)))
  intro w
  rw [Round.read]
  exact passed w

theorem Receipt.record {f : Channel.Table} {q : Round st}
    {sel : Select} {l : Speculation.RawLog} {c : Codec} {d : Security.Digest}
    (later : st ≠ .init) (walk : Walk (dispatch d sel) l h c)
    (safe : Labeled sel) (hit : Recognized d sel l h block (q.ticket u s p block later))
    (seen : ∀ i : Fin (st.more+1), l.lookup (FieldStream.key block i.val) =
      some (f (FieldStream.key block i.val)))
    (small : (label block).2 ≠ 0xffffffffffffffff)
    (passed : ∀ w, Attempts.decode (Round.parse block (u w) (st.coins f block)) =
       some (t.oracle (u w).query)) : Receipt t h s p block u :=
  ⟨small,q,_,q.recorded u s p block later walk safe hit seen,passed⟩

end Ironwood.Boundary.Simulator
