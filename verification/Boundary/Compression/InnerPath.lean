import Boundary.Compression.Shadow

/-! A single masked execution, quantified over the pad *inside* each
step. The witness path used by Replays is the whole inner slice. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Ironwood.Inner Ironwood.Composition
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

abbrev Question := Ironwood.Inner.Query Unit GF128 Empty N 10 4
abbrev ClearCoins : Question → Type := Ironwood.Inner.Answer gf128Grid.nodes closed
abbrev tags : Attempts.Schedule Question := Ironwood.Inner.schedule work

variable {X : Type} {s : Online.Stamp} {p : Online.EntryPin} {h : Online.Log}

inductive Plays (h : Online.Log) (s : Online.Stamp) (p : Online.EntryPin) :
    (Pads → Algo ClearCoins X) → List Attempts.Label → (Pads → X) → Prop
  | done (out : Pads → X) : Plays h s p (fun w => .done (out w)) [] out
  | step (m : Masked) (a : Draw m) (name : Attempts.Label)
      (seen : h.lookup ⟨.inner s p,m⟩ = some a)
      (same : ∀ w, (m.clear w).2 = name)
      (legal : ∀ w, Attempts.legal tags (m.clear w).1 name)
      (x : ∀ w, ClearCoins (m.clear w).1)
      (passed : ∀ w, Attempts.decode (m.read w a) = some (x w))
      (next : ∀ w, ClearCoins (m.clear w).1 → Algo ClearCoins X)
      {names : List Attempts.Label} {out : Pads → X}
      (tail : Plays h s p (fun w => next w (x w)) names out) :
      Plays h s p (fun w => .query (m.clear w).1 (next w)) (name :: names) out

variable {sel : Select} {l : Speculation.RawLog} {c : Codec} {d : Security.Digest}

theorem Plays.lookup {g : Pads → Algo ClearCoins X} {names : List Attempts.Label}
    {out : Pads → X} (path : Plays h s p g names out)
    (walk : Walk (dispatch d sel) l h c) (safe : Labeled sel) (w : Pads) :
    (Attempts.check tags (g w) names).replay
      ((Outer.Family.slice h (.inner s p)).map (Composition.read w)) = some (some (out w)) := by
  induction path with
  | done => rfl
  | step m a name seen same legal x passed next tail ih =>
    rw [Attempts.check,ite_eq_left (legal w),Algo.replay]
    have hit := walk.clear_lookup safe seen w
    rw [← same w,hit]
    simp only [Option.bind_some,passed]
    exact ih

theorem Plays.replays {I : Circuit} {z : Plan} {names : List Attempts.Label}
    (path : Plays h s p
      (fun w => (inner I (fixed 0) closed).reduce () (z.cipher.unmask w).wire)
      names (output z))
    (walk : Walk (dispatch d sel) l h c) (safe : Labeled sel) :
    Replays I (Outer.Family.slice h (.inner s p)) z names :=
  ⟨_,List.Sublist.refl _,path.lookup walk safe⟩

theorem legal_round {st : Stage} (r : Round st) {b : FieldStream.Block}
    (small : (label b).2 ≠ 0xffffffffffffffff) :
    Attempts.legal tags r.query (label b) := by
  cases r <;> simp [Attempts.legal,tags,Ironwood.Inner.schedule,target128,Round.query,Round.question,Question.localKey,small]

theorem label_nonce (state : Channel.State) {bits : ℕ} (work : 0 < bits) (n : BitVec 64) :
    (label (Channel.block state bits n)).2 = UInt64.ofBitVec n := by
  open Ironwood.Verifier.Query in
    have hi : (halves (Channel.tagged state.pending n).2.2).2 = n.toFin := by
      change eight (Channel.tagged state.pending n) 7 = _
      rw [Channel.tagged,eight.apply_symm_apply]
      rfl
    simp only [label,Channel.block,ite_eq_left work]
    apply congrArg UInt64.ofBitVec
    apply BitVec.eq_of_toNat_eq
    change ((Channel.tagged state.pending n).2.2.toNat >>> 64) % 2^64 = n.toNat
    rw [Nat.shiftRight_eq_div_pow,← high,hi]
    exact Nat.mod_eq_of_lt n.isLt

end Ironwood.Boundary.Simulator
