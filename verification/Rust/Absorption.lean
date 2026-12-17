import Rust.Framing

/-! The Rust absorption loop and the security model see the same byte
stream, including the unused zero suffix and every raw call in order. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript
open Ironwood.Boundary.Channel Ironwood.Verifier.Rust.CompressionWords
open Ironwood.Security (Key)
set_option maxHeartbeats 1500000

structure Stored (s : State) (c : ChainedChannel) : Prop where
  bound : s.pending.length ≤ 64
  cv : digest c.cv = s.cv
  len : c.buf_len.val = s.pending.length
  data : bytes c.buf.val = s.pending ++ List.replicate (64-s.pending.length) 0

private theorem pad (xs : Bytes) (n i : ℕ) :
    (xs ++ List.replicate n 0)[i]?.getD 0 = xs[i]?.getD 0 := by
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : xs.length ≤ i)]
  simp [List.getElem?_replicate]
  split <;> rfl

theorem Stored.loaded {s : State} {c : ChainedChannel} (h : Stored s c)
    {w : Buffer} (ok : Loaded (bytes c.buf.val) w 16) : Loaded s.pending w 16 := by
  intro j hj len
  rw [ok j hj len,h.data]
  simp only [u32,pad]

theorem read_loaded {xs : Bytes} {w : Buffer} (h : Loaded xs w 16) :
    readBlock w = pack xs := by
  unfold readBlock pack
  congr 1
  funext j
  simp only [limb,pair]
  rw [← h (2*j.val) (by omega) (by scalar_tac),
      ← h (2*j.val+1) (by omega) (by scalar_tac)]
  rfl

theorem read_tagged {xs : Bytes} {w : Buffer} (h : Loaded xs w 16) (n : U64) :
    channel.with_nonce w n ⦃ z => readBlock z = tagged xs n.bv ⦄ := by
  apply WP.spec_mono (nonce w n)
  rintro z ⟨same,last⟩
  unfold readBlock tagged
  congr 1
  funext j
  split
  · rename_i eq
    simp only [eq]
    change Fin.ofNat _ (pair (z.val[14]'_) (z.val[15]'_)) = _
    rw [last]
    exact Fin.ext (Nat.mod_eq_of_lt n.bv.isLt)
  · rename_i ne
    rw [same _ (by omega),same _ (by omega)]
    simp only [limb,pair]
    rw [← h (2*j.val) (by omega) (by scalar_tac),
        ← h (2*j.val+1) (by omega) (by scalar_tac)]
    rfl

theorem init (input : Aeneas.Std.Array U8 32#usize) :
    channel.ChainedChannel.new input ⦃ c => Stored (empty (seed (bytes input.val))) c ⦄ := by
  unfold channel.ChainedChannel.new
  step
  step with unpack 8#usize s (by rw [s_post,Array.val_to_slice]; scalar_tac)
  simp only [s_post,Array.val_to_slice] at a_post
  have lanes (j : Fin 4) : cvLimb a j = limb (bytes input.val) j.val := by
    simp only [cvLimb,limb,pair]
    rw [← a_post (2*j.val) (by scalar_tac) (by scalar_tac),
        ← a_post (2*j.val+1) (by scalar_tac) (by scalar_tac)]
    rfl
  constructor
  · simp [empty]
  · simp only [empty,digest,lanes]; rfl
  · rfl
  · simp [empty,bytes]

theorem reset (c : ChainedChannel) (next : CV) (calls : List Key) :
    channel.ChainedChannel.commit_squeeze c next ⦃ c' => Stored (empty (digest next) calls) c' ⦄ := by
  unfold channel.ChainedChannel.commit_squeeze
  apply (WP.spec_ok _).mpr
  exact ⟨by simp [empty],rfl,rfl,by simp [empty,bytes]⟩

variable (f : Boundary.Channel.Table)

/-- CV and XOF calls share one table and one ordered trace. -/
def keyOracle : epoch_joinsplit.compression.CompressionOracle (List Key) where
  compress_cv cs cv block counter len flags :=
    let q := rawKey (cv,block,counter,len,flags)
    ok (first (f q), cs ++ [q])
  compress_xof cs cv block counter len flags :=
    let q := rawKey (cv,block,counter,len,flags)
    ok (encode (f q), cs ++ [q])

def Tracks (s : State) (p : ChainedChannel × List Key) := Stored s p.1 ∧ p.2 = s.calls

private theorem compress_eq {s : State} {c : ChainedChannel} (h : Stored s c) :
    channel.ChainedChannel.compress_buffer (keyOracle f) c s.calls ⦃ p =>
      Tracks (compressBuffer f s) p ⦄ := by
  unfold channel.ChainedChannel.compress_buffer
  step as ⟨buf,eq⟩
  step with unpack 16#usize buf (by rw [eq,Array.val_to_slice]; scalar_tac)
  simp only [eq,Array.val_to_slice] at block_post
  have k := read_loaded (h.loaded block_post)
  have flags : FLAGS_FS_ABSORB = ok 16#u32 := by
    unfold FLAGS_FS_ABSORB KEYED_HASH
    rfl
  simp only [flags,keyOracle,rawKey,k,h.cv]
  let q : Key := (s.cv,pack s.pending,0,64,16)
  step*
  rw [show U64.bv 0#u64 = 0 by rfl,show U32.bv 64#u32 = 64 by rfl,show U32.bv 16#u32 = 16 by rfl]
  step with reset c (first (f q)) (s.calls ++ [q])
  rw [digest_first] at self1_post
  exact ⟨self1_post,rfl⟩

private theorem space {s : State} {c : ChainedChannel} (h : Stored s c) :
    (if c.buf_len = 64#usize then channel.ChainedChannel.compress_buffer (keyOracle f) c s.calls
     else ok (c,s.calls)) ⦃ p => Tracks (room f s) p ∧ p.1.buf_len.val < 64 ⦄ := by
  have len := h.len
  have le := h.bound
  split
  · rename_i eq
    rw [room,ite_eq_left (show s.pending.length = 64 by scalar_tac)]
    apply WP.spec_mono (compress_eq f h)
    intro p after
    exact ⟨after,by rw [after.1.len]; simp [compressBuffer,resume,empty]⟩
  · rename_i ne
    rw [room,ite_eq_right (show s.pending.length ≠ 64 by scalar_tac)]
    apply (WP.spec_ok _).mpr
    exact ⟨⟨h,rfl⟩,by dsimp; scalar_tac⟩

private theorem copied {s : State} {c : ChainedChannel} (h : Stored s c)
    (xs : List U8) (fit : s.pending.length + xs.length ≤ 64) :
    bytes (c.buf.val.setSlice! c.buf_len.val xs) =
      s.pending ++ bytes xs ++ List.replicate (64-(s.pending.length+xs.length)) 0 := by
  have data := h.data
  unfold bytes at data ⊢
  simp only [List.setSlice!,Std.Array.property,h.len,show (64#usize).val = 64 by rfl,
    min_eq_left (by omega : xs.length ≤ 64-s.pending.length),List.take_length,
    List.map_append,List.map_take,List.map_drop,data]
  simp [Nat.sub_sub]

theorem absorb_eq {s : State} {c : ChainedChannel} (h : Stored s c) (b : Slice U8) :
    channel.ChainedChannel.absorb (keyOracle f) c b s.calls ⦃ p =>
      Tracks (absorb f s (bytes b.val)) p ⦄ := by
  unfold channel.ChainedChannel.absorb channel.ChainedChannel.absorb_loop
  apply loop.spec_decr_nat (fun p => b.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ b.val.length ∧ ∃ r, Stored r p.1 ∧ p.2.1 = r.calls ∧
      absorb f r (bytes (b.val.drop p.2.2.val)) = absorb f s (bytes b.val))
  · rintro ⟨ch,calls,i⟩ ⟨le,r,stored,rfl,rest⟩
    dsimp only at le stored rest
    simp only [channel.ChainedChannel.absorb_loop.body]
    split
    · rename_i lt
      apply WP.spec_bind (space f stored)
      rintro ⟨next,log⟩ ⟨⟨rep,eq⟩,fit⟩
      dsimp only at rep eq fit
      have left : i.val < b.val.length := lt
      step*
      · rw [s_post1,s1_post1]; omega
      have stepLen : take.val = min (64-next.buf_len.val) (b.val.length-i.val) := by
        rw [take_post,core.cmp.impls.OrdUsize.min]
        change i2.val = b.val.length - i.val at i2_post
        split <;> scalar_tac
      have size : s1.val.length = take.val := by change s1.length = _; omega
      have count := rep.len
      have fit' : (room f r).pending.length + s1.val.length ≤ 64 := by omega
      have fit'' : (room f r).pending.length + (bytes s1.val).length ≤ 64 := by
        simpa only [bytes,List.length_map] using fit'
      refine ⟨by omega,⟨{room f r with pending := (room f r).pending ++ bytes s1.val},
        ?_,eq,?_⟩,by omega⟩
      · constructor
        · simpa only [List.length_append] using fit''
        · exact rep.cv
        · simp only [List.length_append,bytes,List.length_map]; omega
        · simp only [s_post2,s2_post,List.length_append]
          simpa only [bytes,List.length_map] using copied rep s1.val fit'
      · have nonempty : bytes (b.val.drop i.val) ≠ [] := by
          simp [bytes,left]
        have cut : bytes (b.val.drop i.val) = bytes s1.val ++ bytes (b.val.drop i4.val) := by
          rw [s1_post,List.slice]
          unfold bytes
          rw [← List.map_append]
          congr 1
          conv => rhs; rhs; rw [show i4.val = i.val + (i4.val-i.val) by omega,← List.drop_drop]
          simp
        rw [← rest,refill f r _ nonempty,cut,Boundary.Channel.append,
          chunk _ _ _ fit'']
    · rename_i ge
      have done : i.val = b.val.length := by scalar_tac
      simp only [spec_ok]
      rw [← rest,done,List.drop_length]
      exact ⟨stored,rfl⟩
  · exact ⟨by simp,s,h,rfl,by simp⟩

/-- A tagged draw with insufficient space consumes the pending block.
Every other draw uses it directly, even a full untagged block. -/
theorem prepare_eq {s : State} {c : ChainedChannel} (h : Stored s c) (bits : U32) :
    channel.ChainedChannel.prepare (keyOracle f) c bits s.calls ⦃ p =>
      let r := prepare f s bits.val
      Tracks r p.2 ∧ digest p.1.1 = r.cv ∧ Loaded r.pending p.1.2 16 ⦄ := by
  by_cases space : bits = 0#u32 ∨ c.buf_len.val ≤ 56
  · apply WP.spec_mono (fits (keyOracle f) _ _ _ space)
    rintro ⟨⟨cv,w⟩,c',calls⟩ ⟨same,e,loaded⟩
    simp only [Prod.mk.injEq] at same
    have len := h.len
    have no : ¬(bits.val > 0 ∧ s.pending.length > 56) := by
      rcases space with hz|le
      · simp [hz]
      · omega
    change cv = c.cv at e
    simp only [prepare,ite_eq_right no,same.1,same.2,e]
    exact ⟨⟨h,rfl⟩,h.cv,h.loaded loaded⟩
  push Not at space
  have len := h.len
  have pos : bits > 0#u32 := by scalar_tac
  have full : c.buf_len > 56#usize := by scalar_tac
  have cond : bits.val > 0 ∧ s.pending.length > 56 := by scalar_tac
  simp only [channel.ChainedChannel.prepare,ite_eq_left pos,ite_eq_left full,prepare,ite_eq_left cond]
  apply WP.spec_bind (compress_eq f h)
  rintro ⟨next,calls⟩ ⟨rep,eq⟩
  dsimp only at rep eq
  step as ⟨buf,same⟩
  step with unpack 16#usize buf (by rw [same,Array.val_to_slice]; scalar_tac)
  simp only [same,Array.val_to_slice] at a_post
  exact ⟨⟨rep,eq⟩,rep.cv,rep.loaded a_post⟩

end Ironwood.Verifier.Rust.Framing
