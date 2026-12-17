import Boundary.Compression.Plan

/-! Recover whole absorbed blocks on the unique CV spine. The last
block stays pending. A tagged squeeze carries at most three full fields
in that block, with its nonce in limb seven. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Composition Ironwood.Inner Ironwood.Privacy
open scoped Classical
set_option maxHeartbeats 670000
set_option maxRecDepth 5000

abbrev Chunk := FiatShamir.Blake3.Block

def absorbKey (cv : Digest) (w : Chunk) : Security.Key := (cv,w,0,64,16)

def collect : (n : ℕ) → ((Fin n → Chunk) → Flow) → Flow
  | 0,k => k Fin.elim0
  | n+1,k => .absorb fun i => collect n (fun ws => k (Fin.cons i.2.1 ws))

def through (g : Context) : (n : ℕ) → Digest → (Fin n → Chunk) → Digest → Prop
  | 0,cv,_,out => out = cv
  | n+1,cv,ws,out =>
    let i := absorbKey cv (ws 0)
    g.raw.lookup i = some (g.table i) ∧ through g n (g.table i).1 (Fin.tail ws) out

theorem Live.collect {g : Context} {n : ℕ} {cv out : Digest}
    {ws : Fin n → Chunk} {k : (Fin n → Chunk) → Flow}
    (pos : Live g cv (collect n k)) (path : through g n cv ws out) : Live g out (k ws) := by
  induction n generalizing cv with
  | zero =>
    change out = cv at path
    subst out
    rw [show ws = Fin.elim0 from funext fun i => Fin.elim0 i]
    exact pos
  | succ n ih =>
    rw [through] at path
    rw [Flow.collect] at pos
    have next := pos.absorb (k := absorbKey cv (ws 0)) path.1
    have last := ih next path.2
    simpa only [absorbKey,Fin.cons_self_tail] using last

def unpack (ws : Fin 15 → Chunk) (b : Block) : Skip := fun i =>
  let a := if h : i.val / 4 < 15 then ws ⟨i.val / 4,h⟩ else b.2
  Verifier.Recovery.value (Commitment.LaneCodec.quad.symm a ⟨i.val % 4,by omega⟩)

def chunks (msg : Skip) (i : Fin 15) : Chunk :=
  Commitment.LaneCodec.quad fun j => Commitment.LaneCodec.bits (msg ⟨4*i.val+j.val,by omega⟩)

theorem unpack_eq (msg : Skip) (b : Block)
    (tail : ∀ j : Fin 3, Commitment.LaneCodec.quad.symm b.2 (Fin.castSucc j) =
      Commitment.LaneCodec.bits (msg ⟨60+j.val,by omega⟩)) : unpack (chunks msg) b = msg := by
  funext i
  unfold unpack
  split
  · simp only [chunks,Verifier.Recovery.value,Equiv.symm_apply_apply]
    exact congrArg msg (Fin.ext (by simp; omega))
  · let j : Fin 3 := ⟨i.val%4,by omega⟩
    dsimp only
    have matchLast := tail j
    rw [show (⟨i.val%4,by omega⟩ : Fin 4) = Fin.castSucc j from rfl,matchLast]
    rw [Verifier.Recovery.value,Equiv.symm_apply_apply]
    exact congrArg msg (Fin.ext (by simp [j]; omega))

end Ironwood.Boundary.Simulator.Flow
