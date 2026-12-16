import Boundary.ProjectOpening
import Boundary.Parents

/-! At a link the sampled positions determine the length of the sibling
window. Absorb that window and the two field vectors directly, without
hashing the Merkle tree or computing the next running claim. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Project
open DriftLab Folding Security FieldStream Speculation Ironwood.Inner Outer Binary
open scoped Classical
set_option maxHeartbeats 840000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6500

variable (f : Channel.Table) {X K : Type} {s : Outer.Schedule} {b : Shape}
    {cv : Digest} {w : WireIn} {z : X}

theorem opening {fmt : Commitment.Layout (Cube s.shape.depth GF128)} {root : Digest}
    {path : Binary.Path GF128 s.shape.depth 0} {pos : Fin s.queries ↪ s.Position}
    {y : Fin s.queries → GF128} {t : Channel.State} {go : Opening.Continue X}
    (h : eval f (Opening.authenticate fmt root path pos y t w go) = some z) :
    ∃ a v, w.take (s.queries * Opening.stride s) = some (a,v) ∧
      let ss := v.window (Opening.siblings pos)
      ss.length = Opening.siblings pos ∧
      eval f (go (Channel.absorb f t (Entry.fields (List.ofFn a))) ss (v.advance ss)) = some z := by
  dsimp only [Opening.authenticate] at h
  split at h
  · contradiction
  rename_i a v taken
  rw [receive,chain] at h
  refine ⟨a,v,taken,?_⟩
  rw [Opening.check.eq_def] at h
  split at h
  · contradiction
  rename_i d done
  refine ⟨batch_size f done,?_⟩
  split at h
  · exact h
  · contradiction

def disclosure (s : Outer.Schedule) (d : Digest) (w : WireIn)
    (siblings : ℕ) : Option (Digest × WireIn) := do
  let (x,v) ← w.take (Opening.count s siblings)
  let (i,t) ← v.nonce (2^32)
  let k := (Format.forMix _).block f d x (BitVec.ofNat 64 i.val)
  return (Bridge.resume f k,t)

variable {fmt : Commitment.Layout (Cube s.shape.depth GF128)} {old : Digest}
    {L : Link GF128 s.Position K s.shape b s.queries} {x : State GF128 s.shape 0}

theorem disclosure_ok {go : Linkage.Resume b X} {pos : Fin s.queries ↪ s.Position}
    (h : eval f (Linkage.disclose fmt old L x go cv w pos) = some z) :
    ∃ d v, disclosure f s cv w (Opening.siblings pos) = some (d,v) ∧ ∃ claim, eval f (go v d claim) = some z := by
  dsimp only [Linkage.disclose] at h
  split at h
  · contradiction
  rename_i y u read
  rw [receive] at h
  obtain ⟨a,v,taken,len,more⟩ := opening f h
  dsimp only [Linkage.draw] at more
  obtain ⟨i,offered,done⟩ := squeeze f more
  obtain ⟨⟨j,t⟩,nonce,rfl⟩ := Option.map_eq_some_iff.mp offered
  rw [nonce] at done
  obtain ⟨fields,window,bytes⟩ := take_window (past_take taken) len
  have bundle := take_join (take_join read taken) window
  refine ⟨_,t,?_,_,done⟩
  simp only [disclosure,Opening.count,bundle,nonce,bind,Option.bind_some,Option.pure_def]
  unfold Format.block Frame.family block
  rw [← Format.bytes,Format.forMix_bytes,List.ofFn_fin_append,List.ofFn_fin_append,bytes,
    ← Channel.append,← Channel.append,← Opening.digest_bytes]
  simp only [Entry.fields,List.flatMap_append,List.append_assoc]

def sample (width : s.logN ≤ 64) (d : Digest) (w : WireIn)
    (y : Fin b.anchors → GF128) : Option (Digest × WireIn) := do
  let (i,u) ← w.nonce (2^32)
  let k := (Format.vector b.anchors).block f d y (BitVec.ofNat 64 i.val)
  let (e,p) ← Verifier.Query.draw width s.queries ((Counters.group f).1 k)
  if h : p.card = s.queries then
    disclosure f s e u (Opening.siblings (p.orderEmbOfFin h).toEmbedding)
  else none

/-- For extraction the draw reduces to counter zero and the number
of siblings. No sorted positions, authentication hashes or weights
need to be reconstructed. -/
theorem sample_count {width : s.logN ≤ 64} {d e : Digest} {v : WireIn}
    {y : Fin b.anchors → GF128} (ok : sample f (b := b) width d w y = some (e,v)) :
    ∃ i u, w.nonce (2^32) = some (i,u) ∧
      let k := (Format.vector b.anchors).block f d y (BitVec.ofNat 64 i.val)
      let r := (Counters.group f).1 k
      ∃ n, Parents.scan s.queries ∅ (List.ofFn (Verifier.Query.tape width r)) = n+s.queries ∧
        n ≤ s.logN*s.queries ∧ disclosure f s (Bridge.resume f k) u n = some (e,v) := by
  simp only [sample,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨i,u⟩,trial,⟨a,p⟩,draw,rest⟩ := ok
  dsimp only at rest
  split at rest <;> try contradiction
  rename_i count
  obtain ⟨rfl,length⟩ := Parents.draw (s := s) draw count
  exact ⟨i,u,trial,_,length,Opening.short _,rest⟩

theorem sample_ok {r : Linkage s b} {p : Pins GF128 b} {go : Linkage.Stage b X}
    (h : eval f (Linkage.reserve fmt old L r x p go cv w) = some z) :
    ∃ y u d v, w.take b.anchors = some (y,u) ∧ sample f (b := b) r.width cv u y = some (d,v) ∧
      ∃ claim, eval f (go d v (Folding.start claim p y)) = some z := by
  dsimp only [Linkage.reserve] at h
  split at h
  · contradiction
  rename_i y u taken
  rw [Query.game,receive] at h
  cases nonce : u.nonce (2^32) with
  | none => rw [nonce] at h; contradiction
  | some j =>
    obtain ⟨i,t⟩ := j
    simp only [nonce,Option.map_some,Option.getD_some] at h
    have small : (BitVec.ofNat 64 i.val).toNat < 2^32 := by
      have := i.isLt
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact this
    rw [chain,positions f _ _ _ _ small,Query.proceed.eq_def] at h
    split at h
    · contradiction
    rename_i e a sampled
    dsimp only [ordered] at h
    split at h
    · rename_i count
      obtain ⟨d,v,passed,more⟩ := disclosure_ok f h
      refine ⟨y,u,d,v,taken,?_,more⟩
      simp only [sample,nonce,bind,Option.bind_some,Format.block,Frame.family]
      unfold Format.bytes at sampled
      rw [sampled,Option.bind_some,dite_eq_left count]
      exact passed
    · contradiction

structure EntryData (b : Shape) where
  key : Block
  values : Fin b.anchors → GF128

def EntryData.points (a : EntryData b) : Pins GF128 b :=
  (Split.points b.m b.depth b.anchors).read f a.key

def link (s : Outer.Schedule) (b : Shape) (width : s.logN ≤ 64) (d : Digest) (w : WireIn) :
    Option (Digest × WireIn × EntryData b) := do
  let (root,t) ← w.digest
  let k := anchor ⟨d,root⟩
  let (y,u) ← t.take b.anchors
  let (e,v) ← sample f (s := s) (b := b) width (Bridge.resume f k) u y
  return (e,v,⟨k,y⟩)

theorem link_ok {r : Linkage s b} {go : Linkage.After b X}
    (h : eval f (Linkage.game fmt old L r x go cv w) = some z) :
    ∃ d v a, link f s b r.width cv w = some (d,v,a) ∧
      ∃ claim, eval f ((r.lane ⟨cv,a.key.2.1⟩).game (go a.key.2.1) b.depth d v
        (Folding.start claim (a.points f) a.values)) = some z := by
  dsimp only [Linkage.game,Successor.game] at h
  split at h
  · contradiction
  rename_i root t digest
  rw [Successor.root_block] at h
  have reserve := draw f h
  obtain ⟨y,u,d,v,taken,passed,more⟩ := sample_ok f reserve
  refine ⟨d,v,⟨anchor ⟨cv,root⟩,y⟩,?_,more⟩
  simp only [link,digest,taken,passed,bind,Option.bind_some,Option.pure_def]

end Ironwood.Boundary.Simulator.Flow.Project
