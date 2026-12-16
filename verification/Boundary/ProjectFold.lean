import Boundary.ProjectGame

/-! Each fold advances the path with one field from counter zero.
A projection chooses which other fields to retain. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Project
open DriftLab Folding Security FieldStream Speculation Ironwood.Inner Outer Binary
open scoped Classical
set_option maxHeartbeats 840000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6500

variable {s : Shape} {n : ℕ} {D X : Type} {O : D → Type} (f : Channel.Table)

private theorem front {k m bits : ℕ} (fit : bits ≤ 64) (size : 3+n*8 = k*2+m)
    (r : Batch n) (i : Fin k) (hi : i.val = 0) :
    (workFields fit size r).1.2 i = Verifier.Recovery.value (r 0).2.1 := by
  let a : Fin (k*2) → Verifier.Query.Limb :=
    fun j => tape true r ((j.castAdd m).cast size.symm)
  change fields k a i = _
  apply Commitment.LaneCodec.halves.injective
  funext j
  rw [field_limb]
  have eq : a ⟨i.val*2+j.val,by omega⟩ = tape true r ⟨j.val,by simp [FieldStream.front]; omega⟩ :=
    by
      unfold a
      apply congrArg (tape true r)
      apply Fin.ext
      change i.val*2+j.val = j.val
      omega
  rw [eq]
  simp only [Verifier.Recovery.value,Commitment.LaneCodec.bits,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  fin_cases j <;> rfl

theorem challenge (lane : Lane s O) (b : Block) :
    ((lane.mix (n := n)).read f b).2.1 = Verifier.Recovery.value (f (key b 0)).2.1 := by
  let k := Split.count s n
  let t := Split.workMore k
  have size : 3+t*8 = k*2+(3+t*8-k*2) :=
    (Nat.add_sub_of_le ((Split.minimal_work k t).mp le_rfl)).symm
  let i : Fin k := ⟨0,by cases n <;> simp [k,Split.count]⟩
  have first (y : Fin k → GF128) : (Split.foldFields s n y).1 = y i := by
    cases n <;> rfl
  exact (first _).trans (front (bits := s.workBits) (by have := lane.fit; omega)
    size (stream f b t) i rfl)

structure Move (s : Shape) (n : ℕ) where
  header : Wire.Header GF128 s
  probe : Block
  reply : Reply GF128 s n
  close : Block

def Move.scalar (m : Move s n) := Verifier.Recovery.value (f (key m.close 0)).2.1

def Move.next (lane : Lane s O) (m : Move s n) (x : State GF128 s (n+1)) :=
  advance x m.header.packet ((Split.probes s n).read f m.probe) m.reply
    ((lane.mix (n := n)).read f m.close)

def one (pos : 0 < s.workBits) (n : ℕ) (cv : Digest) (w : WireIn) :
    Option (Move s n × WireIn) := do
  let (h,u) ← w.message (Format.header s)
  let (e,v) ← u.message (Format.pairs s n pos)
  let (i,t) ← v.nonce (2^(s.workBits+7))
  let b := Lane.probeBlock f cv h
  return (⟨h,b,e,closing e i f b⟩,t)

variable (lane : Lane s O) {cv : Digest} {w : WireIn} {z : X}

theorem one_ok {go : Lane.Then s n X} (x : State GF128 s (n+1))
    (h : eval f (lane.oneGame x cv w go) = some z) :
    ∃ m v, one f lane.positive n cv w = some (m,v) ∧
      eval f (go (Bridge.resume f m.close) v (m.next f lane x)) = some z := by
  dsimp only [Lane.oneGame] at h
  split at h
  · contradiction
  rename_i a u head
  obtain ⟨i,eq,tail⟩ := game f h
  obtain rfl := Option.some.inj eq
  dsimp only [Lane.endGame] at tail
  split at tail
  · contradiction
  rename_i e v pairs
  split at tail
  · obtain ⟨_,bad,_⟩ := game f tail
    contradiction
  rename_i j t nonce
  obtain ⟨k,matchKey,done⟩ := game f tail
  obtain rfl := Option.some.inj matchKey
  dsimp only at done
  split at done
  · contradiction
  let b := Lane.probeBlock f cv a
  refine ⟨⟨a,b,e,closing e j f b⟩,t,?_,?_⟩
  · simp only [one,head,pairs,nonce,bind,Option.bind_some,Option.pure_def]
    rfl
  · rw [Format.pair_bytes] at done
    exact done

variable {M : ℕ → Type} (step : ∀ {n}, Move s n → M (n+1) → M n)

def stage (pos : 0 < s.workBits) :
    (n : ℕ) → Digest → WireIn → M n → Option (Digest × WireIn × M 0)
  | 0, d, v, acc => some (d,v,acc)
  | j+1, d, v, acc => do
    let (m,t) ← one f pos j d v
    stage pos j (Bridge.resume f m.close) t (step m acc)

theorem stage_ok (get : ∀ {n}, State GF128 s n → M n)
    (update : ∀ {n} (m : Move s n) x, step m (get x) = get (m.next f lane x))
    {go : Lane.Then s 0 X} (x : State GF128 s n)
    (h : eval f (lane.game go n cv w x) = some z) :
    ∃ (d : Digest) (v : WireIn) (y : State GF128 s 0),
      stage f step lane.positive n cv w (get x) = some (d,v,get y) ∧
      eval f (go d v y) = some z := by
  induction n generalizing cv w with
  | zero => exact ⟨cv,w,x,rfl,h⟩
  | succ n ih =>
    rw [Lane.game] at h
    obtain ⟨m,t,read,more⟩ := one_ok f lane x h
    obtain ⟨d,v,y,rest,last⟩ := ih _ more
    refine ⟨d,v,y,?_,last⟩
    simp only [stage,read,bind,Option.bind_some,update]
    exact rest

def push (m : Move s n) (p : Binary.Path GF128 s.depth (n+1)) := p.push (m.scalar f)

theorem path_ok {go : Lane.Then s 0 X} (x : State GF128 s n)
    (h : eval f (lane.game go n cv w x) = some z) :
    ∃ (d : Digest) (v : WireIn) (y : State GF128 s 0),
      stage f (push f) lane.positive n cv w x.path = some (d,v,y.path) ∧
      eval f (go d v y) = some z := by
  refine stage_ok f lane (M := Binary.Path GF128 s.depth) (push f) (fun y => y.path) ?_ x h
  intro j m a
  simp only [push,Move.scalar,Move.next,advance,challenge]

end Ironwood.Boundary.Simulator.Flow.Project
