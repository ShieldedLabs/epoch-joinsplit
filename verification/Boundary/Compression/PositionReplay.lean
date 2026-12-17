import Boundary.Compression.PositionOrder

/-! Replay from just the raw counters actually read. The rest of the
batch can still be private when the verifier stops. -/
noncomputable section
namespace Ironwood.Boundary.PositionSwap
open Ironwood.Verifier.Query Ironwood.Verifier.Positions Simulator Outer Outer.Link
open Ironwood.Inner (GF128)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 5000

variable {b k : ℕ} (hb : b ≤ 64) [Nonempty (Fin k ↪ Candidate b)]

def observed (f : Channel.Table) (block : FieldStream.Block) (z : Reservation (Candidate b) k)
    (t : Speculation.Tape) :=
  let r := (Counters.group f).1 block
  let g := applyTable (install (split hb) identity block (sample hb z)) t
  Agree (blocks hb k r) r (FieldStream.stream g block 8)

theorem replay {f : Channel.Table} {block : FieldStream.Block}
    {z : Reservation (Candidate b) k} {t : Speculation.Tape}
    (hit : observed hb f block z t) :
    let r := (Counters.group f).1 block
    let x := candidates hb z.2.2
    let cv := (t (FieldStream.key block 0)).1
    blocks hb k r = (if z.1 = 0 then 1 + (consumed k ∅ (List.ofFn x)+4)/8 else 1) ∧
    draw hb k r = (if (select k x).card = k then Verifier.Query.ideal k cv (reveal z) else none) := by
  intro r x cv
  obtain ⟨count,eq⟩ := locality hb k hit le_rfl
  have clear : Clear identity block 8 := fun _ => rfl
  obtain ⟨first,_,tagEq,used,result⟩ := read hb clear z t
  rw [count,eq,result,first,blocks,tagEq,used]
  exact ⟨rfl,rfl⟩

theorem success {f : Channel.Table} {block : FieldStream.Block}
    {z : Reservation (Candidate b) k} {t : Speculation.Tape}
    (hit : observed hb f block z t) {d : Security.Digest} {pos : Finset (Candidate b)}
    (pass : draw hb k ((Counters.group f).1 block) = some (d,pos)) :
    (reveal z).1 = 0 ∧ d = (t (FieldStream.key block 0)).1 ∧
      pos = Finset.univ.map (reveal z).2 := by
  rw [(replay hb hit).2,Verifier.Query.ideal] at pass
  split_ifs at pass
  rename_i tag
  exact ⟨tag,(Prod.mk.inj (Option.some.inj pass)).1.symm,
    (Prod.mk.inj (Option.some.inj pass)).2.symm⟩

variable {h : Online.Log} {c : Simulator.Codec} (block : FieldStream.Block)
    (a u v : Online.Stamp)

def secondKey (z : Link.Context GF128 First.shape Second.shape) (n : Link.Trial) :
    Simulator.Request := ⟨.second a u,.outside (.positions z n)⟩

def thirdKey (z : Link.Context GF128 Second.shape Third.shape) (n : Link.Trial) :
    Simulator.Request := ⟨.third a u v,.outside (.positions z n)⟩

def finalKey (r : Terminal.Request GF128) : Simulator.Request := ⟨.terminal a u v,.inl r⟩

def firstOffer (z : Link.Context GF128 First.shape Second.shape) (n : Link.Trial)
    (fresh : h.lookup (secondKey a u z n) = none) : Offer h c :=
  letI : Nonempty (Fin First.schedule.queries ↪ Candidate First.logN) := ⟨Fin.castLEEmb (by decide)⟩
  issue (k := First.schedule.queries) (by decide : First.logN ≤ 64)
    _ (by simp [secondKey]) fresh block (Equiv.refl _)

def secondOffer (z : Link.Context GF128 Second.shape Third.shape) (n : Link.Trial)
    (fresh : h.lookup (thirdKey a u v z n) = none) : Offer h c :=
  letI : Nonempty (Fin Second.schedule.queries ↪ Candidate Second.logN) := ⟨Fin.castLEEmb (by decide)⟩
  issue (k := Second.schedule.queries) (by decide : Second.logN ≤ 64)
    _ (by simp [thirdKey]) fresh block (Equiv.refl _)

def terminalOffer (r : Terminal.Request GF128)
    (fresh : h.lookup (finalKey a u v r) = none) : Offer h c :=
  letI : Nonempty (Fin Third.schedule.queries ↪ Candidate Third.logN) := ⟨Fin.castLEEmb (by decide)⟩
  issue (k := Third.schedule.queries) (by decide : Third.logN ≤ 64)
    _ (by simp [finalKey]) fresh block (Equiv.refl _)

end Ironwood.Boundary.PositionSwap
