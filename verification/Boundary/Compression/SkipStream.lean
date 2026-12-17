import Boundary.Compression.SkipBytes

/-! Recover the spine of absorption calls from one ordered log prefix.
Calls need not have appeared there for the first time. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Inner Speculation
open scoped Classical
set_option maxHeartbeats 460000
set_option maxRecDepth 5200

variable (f : Channel.Table)

def absorbPath : (n : ℕ) → Digest → (Fin n → Chunk) → Digest × List Key
  | 0,cv,_ => (cv,[])
  | n+1,cv,ws =>
    let q := absorbKey cv (ws 0)
    let r := absorbPath n (f q).1 (Fin.tail ws)
    (r.1,q :: r.2)

theorem absorb_send {n : ℕ} (cv : Digest) (calls : List Key) (ws : Fin n → Chunk)
    (rest : Channel.Bytes) (more : rest ≠ []) (fit : rest.length ≤ 64) :
    let out := absorbPath f n cv ws
    Channel.absorb f (Channel.empty cv calls) (send ws rest) =
      ⟨out.1,rest,calls ++ out.2⟩ := by
  induction n generalizing cv calls with
  | zero =>
    simp only [send,List.ofFn_zero,List.flatMap_nil,List.nil_append,absorbPath,List.append_nil]
    rw [Channel.chunk _ _ _ (by simpa [Channel.empty] using fit)]
    rfl
  | succ n ih =>
    have cut : send ws rest = piece (ws 0) ++ send (Fin.tail ws) rest := by
      rw [send,List.ofFn_succ,List.flatMap_cons,List.append_assoc]
      rfl
    have still : send (Fin.tail ws) rest ≠ [] := List.append_ne_nil_of_right_ne_nil _ more
    rw [cut,Channel.full f _ _ _ _ (by simp [piece]) still]
    simp only [piece,Entry.full,absorbPath,ih,absorbKey,List.append_assoc,List.singleton_append]

variable {g : Context} {m : RawLog} {n : ℕ} {cv : Digest} {ws : Fin n → Chunk}

theorem recorded_path (ok : Sampling.Consistent g.table m)
    (pre : Channel.log g.table m (absorbPath g.table n cv ws).2 <+: g.raw) :
    through g n cv ws (absorbPath g.table n cv ws).1 := by
  induction n generalizing m cv with
  | zero => rfl
  | succ n ih =>
    rw [through,absorbPath]
    let q := absorbKey cv (ws 0)
    constructor
    · obtain ⟨t,eq⟩ := pre
      rw [← eq,Log.lookup_append,Channel.logged _ ok (show q ∈
        (absorbPath g.table (n+1) cv ws).2 from List.mem_cons_self)]
      rfl
    · exact ih (Sampling.kept g.table ok q) pre

def beforeSkip (f : Channel.Table) (cv : Digest) (m : Skip) := absorbPath f 15 cv (chunks m)

theorem skip_absorb (cv : Digest) (msg : Skip) :
    Channel.absorb f (Channel.empty cv) (Entry.fields (List.ofFn msg)) =
      ⟨(beforeSkip f cv msg).1,trailer msg,(beforeSkip f cv msg).2⟩ := by
  rw [skip_bytes,absorb_send]
  · rfl
  · intro eq
    have h := congrArg List.length eq
    simp [trailer,fields_len] at h
  · simp [trailer,fields_len]

end Ironwood.Boundary.Simulator.Flow
