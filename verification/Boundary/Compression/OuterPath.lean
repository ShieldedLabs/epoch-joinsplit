import Boundary.Compression.OuterBytes
import Boundary.Compression.OuterIssue

/-! Agreement for an entire field message, up to the first counter
of its draw. Only the CV-producing calls belong to the inherited
path. Later counters of the parent are deliberately absent. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Inner Speculation
open scoped Classical
set_option maxHeartbeats 720000
set_option maxRecDepth 5800

namespace Frame
variable {n t : ℕ} {bits : ℕ} (f : Channel.Table)

private theorem aligned (cv : Digest) (calls : List Key) (ws : Fin n → Chunk)
    (pos : 0 < bits) :
    let out := absorbPath f n cv ws
    Channel.prepare f (Channel.absorb f (Channel.empty cv calls) (send ws [])) bits =
      ⟨out.1,[],calls ++ out.2⟩ := by
  induction n generalizing cv calls with
  | zero => simp [send,Channel.absorb,Channel.empty,Channel.prepare,absorbPath]
  | succ n ih =>
    have cut : send ws [] = piece (ws 0) ++ send (Fin.tail ws) [] := by
      rw [send,List.ofFn_succ,List.flatMap_cons,List.append_assoc]
      rfl
    rw [cut]
    by_cases nz : n = 0
    · subst n
      simp only [send,List.ofFn_zero,List.flatMap_nil,List.append_nil]
      rw [Channel.chunk _ _ _ (by simp [Channel.empty,piece])]
      simp [piece,Channel.prepare,pos,Channel.compressBuffer,Channel.resume,
        Channel.input,Channel.empty,Entry.full,absorbPath,absorbKey]
    · have more : send (Fin.tail ws) [] ≠ [] := by
        cases n with
        | zero => contradiction
        | succ n =>
          intro e
          have h := congrArg List.length e
          simp [send,List.ofFn_succ,piece] at h
      rw [Channel.full _ _ _ _ _ (by simp [piece]) more]
      simp only [piece,Entry.full,absorbPath,ih,absorbKey,List.append_assoc,List.singleton_append]

theorem prepare (cv : Digest) (x : Fin (n*4+t) → GF128) (fit : Fits t bits) :
    let out := absorbPath f n cv (full x)
    Channel.prepare f (Channel.absorb f (Channel.empty cv) (Entry.fields (List.ofFn x))) bits =
      ⟨out.1,suffix (last x),out.2⟩ := by
  rw [bytes]
  unfold Fits at fit
  by_cases empty : t = 0
  · subst t
    have pos : 0 < bits := by split at fit <;> omega
    change Channel.prepare _ (Channel.absorb _ _ (send (full x) [])) bits = _
    rw [aligned _ _ _ _ pos]
    rfl
  · have len : (suffix (last x)).length = 16*t := by simp [suffix,fields_len]
    have more : suffix (last x) ≠ [] := by intro h; rw [h,List.length_nil] at len; omega
    rw [absorb_send _ _ _ _ _ more (by split at fit <;> omega),Channel.prepare,
      ite_eq_right (by dsimp only; split at fit <;> omega)]
    rfl

def family (cv : Digest) (x : Fin (n*4+t) → GF128) (bits : ℕ) (nonce : BitVec 64) :=
  Channel.block (Channel.prepare f
    (Channel.absorb f (Channel.empty cv) (Entry.fields (List.ofFn x))) bits) bits nonce

theorem roundtrip (cv : Digest) (x : Fin (n*4+t) → GF128) (fit : Fits t bits) (nonce : BitVec 64) :
    parse (t := t) (full x) (family f cv x bits nonce) = x := by
  rw [family,prepare _ _ _ fit]
  exact recover _ _ _ _ _ fit

end Frame

variable {g : Context} {P : Channel.Table → Prop} {cv out : Digest}
    {n : ℕ} {ws : Fin n → Chunk} {k : (Fin n → Chunk) → Flow}

theorem Trail.weaken {z : Flow} {Q : Channel.Table → Prop}
    (pos : Trail g cv z P) (imp : ∀ f, P f → Q f) : Trail g cv z Q := by
  obtain ⟨ks,here,pin,prior⟩ := pos
  exact ⟨ks,here,pin,fun f h => imp f (prior f h)⟩

theorem Trail.collect {start : Channel.Table → Digest}
    (pos : Trail g cv (Flow.collect n k) P)
    (eq : ∀ f, P f → start f = cv)
    (path : through g n cv ws out) :
    Trail g out (k ws) (fun f => P f ∧ (absorbPath f n (start f) ws).1 = out) := by
  induction n generalizing cv start P with
  | zero =>
    change out = cv at path
    subst out
    rw [show ws = Fin.elim0 from funext fun i => Fin.elim0 i]
    exact pos.weaken fun f h => ⟨h,eq f h⟩
  | succ n ih =>
    rw [through] at path
    rw [Flow.collect] at pos
    let i := absorbKey cv (ws 0)
    have next := pos.absorb (k := i) path.1
    have more := ih (start := fun f => (f i).1) next
      (fun _ h => congrArg Prod.fst h.2) path.2
    simp only [i,absorbKey,Fin.cons_self_tail] at more
    apply more.weaken
    intro f h
    exact ⟨h.1.1,by rw [absorbPath,eq f h.1.1]; exact h.2⟩

end Ironwood.Boundary.Simulator.Flow
