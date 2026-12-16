import Boundary.OuterPipe

/-! Evaluate the raw verifier on a fixed table, discarding its auxiliary
log. This applies also to arbitrary decoder inputs, where no ideal
simulation, acceptance probability or collision bound is available. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Project
open DriftLab Folding Security FieldStream Speculation Ironwood.Inner Outer Binary
open scoped Classical
set_option maxHeartbeats 840000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6500

variable (f : Channel.Table) {X A : Type}

def eval : Game X → X
  | .done x => x
  | .ask k go => eval (go (f k))

theorem play (p : Game X) {m : RawLog} (ok : Sampling.Consistent f m) :
    (Table.play f (Raw.program p) m).2 = eval f p := by
  induction p generalizing m with
  | done => rfl
  | ask k go ih =>
    rw [Sampling.ask _ _ _ _ ok,eval]
    exact ih _ (Sampling.kept _ ok _)

theorem empty : Sampling.Consistent f [] := by simp [Sampling.Consistent,Log.lookup]

theorem chain (go : A → Game X) (p : Game A) :
    eval f (Front.chain go p) = eval f (go (eval f p)) := by
  induction p with
  | done => rfl
  | ask k go ih => exact ih (f k)

theorem receive (go : Channel.State → Game X) (t : Channel.State) (bs : Channel.Bytes) :
    eval f (Channel.receive go t bs) = eval f (go (Channel.absorb f t bs)) := by
  simpa only [play _ _ (Channel.consistent f (empty f) _)] using
    congrArg Prod.snd (Channel.receive_eq f go t bs (empty f))

variable {z : X} {bits : ℕ} {s : Split A} {go : Digest → A → Game (Option X)}
    {cv : Digest} {b : Block} {i : Option (BitVec 64)}

theorem draw (h : eval f (Squeeze.draw s bits b go) = some z) :
    eval f (go (Bridge.resume f b) (s.read f b)) = some z := by
  rw [← play f _ (empty f),Squeeze.draw_eq _ _ _ _ _ (empty f)] at h
  split at h
  · exact (play _ _ (Channel.consistent f (empty f) _)).symm.trans h
  · contradiction

def block (t : Channel.State) (bs : Channel.Bytes) (bits : ℕ) (i : BitVec 64) :=
  Channel.block (Channel.prepare f (Channel.absorb f t bs) bits) bits i

theorem squeeze {t : Channel.State} {bs : Channel.Bytes}
    (h : eval f (Squeeze.continueAt s bits go t bs i) = some z) :
    ∃ n, i = some n ∧
      let k := block f t bs bits n
      eval f (go (Bridge.resume f k) (s.read f k)) = some z := by
  rw [Squeeze.continueAt,receive] at h
  cases i with
  | none => contradiction
  | some n =>
    refine ⟨n,rfl,draw f (bits := bits) ?_⟩
    dsimp only at h
    simpa only [block,play _ _ (Channel.consistent f (empty f) _),h] using
      (congrArg Prod.snd (Squeeze.prepare_eq s bits go f (Channel.absorb f t bs) n (empty f))).symm

theorem game {bs : Channel.Bytes}
    (h : eval f (Squeeze.game s bits go cv bs i) = some z) :
    ∃ n, i = some n ∧
      let k := block f (Channel.empty cv) bs bits n
      eval f (go (Bridge.resume f k) (s.read f k)) = some z :=
  squeeze f h

theorem positions {n : ℕ} (width : n ≤ 64) (q : ℕ) (nonce : BitVec 64) (t : Channel.State)
    (fit : nonce.toNat < 2^32) :
    eval f (Channel.positionGame width q nonce t) =
      Verifier.Query.draw width q ((Counters.group f).1
        (Channel.block (Channel.prepare f t 18) 18 nonce)) := by
  rw [← play f _ (Channel.consistent f (empty f) t.calls),
    Channel.position_eq _ _ _ _ _ (empty f),ite_eq_right (by omega)]

end Ironwood.Boundary.Simulator.Flow.Project
