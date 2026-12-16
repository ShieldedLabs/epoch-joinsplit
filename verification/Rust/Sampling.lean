import Rust.Cursor
import Boundary.Sampling

namespace Ironwood.Verifier.Rust.Positions
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript.positions epoch_joinsplit.transcript.cursor
open Ironwood.Verifier.Query
open Ironwood.Verifier.Positions
set_option maxHeartbeats 900000

private def Bounds (xs : List Usize) (pos : Usize) (lo hi : ℕ) :=
  lo ≤ hi ∧ hi ≤ xs.length ∧
    (∀ j (h : j < xs.length), j < lo → xs[j] < pos) ∧
    (∀ j (h : j < xs.length), hi ≤ j → pos ≤ xs[j])

private theorem search (xs : Slice Usize) (pos : Usize) (order : xs.val.SortedLT) :
    lower_bound xs pos ⦃ i => Bounds xs.val pos i.val i.val ⦄ := by
  unfold lower_bound lower_bound_loop
  apply loop.spec_decr_nat (fun p => p.2.val - p.1.val)
    (fun p => Bounds xs.val pos p.1.val p.2.val)
  · rintro ⟨lo,hi⟩ ⟨h,size,left,right⟩
    dsimp only at *
    simp only [lower_bound_loop.body]
    split
    · rename_i lt
      step*
      · rename_i below
        have lt' : lo.val < hi.val := lt
        refine ⟨⟨by omega,size,?_,right⟩,by omega⟩
        intro j hj hj'
        rw [i2_post] at below
        by_cases eq : j = mid.val
        · subst j; exact below
        exact lt_trans (List.pairwise_iff_getElem.mp order.pairwise j mid.val hj
          (by omega) (by omega)) below
      · rename_i above
        have lt' : lo.val < hi.val := lt
        refine ⟨⟨by omega,by omega,left,?_⟩,by omega⟩
        intro j hj hj'
        rw [i2_post] at above
        by_cases eq : j = mid.val
        · subst j; exact le_of_not_gt above
        exact le_trans (le_of_not_gt above) (List.pairwise_iff_getElem.mp
          order.pairwise mid.val j (by omega) hj (by omega)).le
    · rename_i ge
      have eq : lo.val = hi.val := by scalar_tac
      simp only [spec_ok]
      exact ⟨le_rfl,eq ▸ size,left,eq ▸ right⟩
  · simp [Bounds]; intros; omega

private theorem placed {xs : List Usize} {x : Usize} {i : ℕ}
    (sorted : xs.SortedLT) (bound : Bounds xs x i i)
    (fresh : ∀ h : i < xs.length, xs[i] ≠ x) :
    xs.insertIdx i x = (Insert.insert x xs.toFinset).sort (· ≤ ·) := by
  obtain ⟨_,hi,left,right⟩ := bound
  have order := List.pairwise_iff_getElem.mp sorted.pairwise
  have above (j : ℕ) (h : j < xs.length) (ge : i ≤ j) : x < xs[j] := by
    rcases ge.eq_or_lt with rfl|lt
    · exact lt_of_le_of_ne (right _ h le_rfl) (Ne.symm (fresh h))
    · exact lt_of_le_of_lt (right _ (by omega) le_rfl) (order i j (by omega) h lt)
  have ok : (xs.insertIdx i x).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro j k hj hk jk
    rw [List.getElem_insertIdx,List.getElem_insertIdx]
    split_ifs <;> first | omega | apply order; omega | apply left; omega | apply above; omega
  have mem : (xs.insertIdx i x).toFinset = Insert.insert x xs.toFinset := by
    ext a
    simp [List.mem_insertIdx hi]
  rw [← mem]
  exact ((List.toFinset_sort _ ok.nodup).mpr (ok.imp fun h => h.le)).symm

private theorem add (xs : alloc.vec.Vec Usize) (s : Finset Usize) (x : Usize)
    (repr : xs.val = s.sort (· ≤ ·)) (small : s.card < Usize.max) :
    epoch_joinsplit.transcript.positions.insert xs x ⦃ ys =>
      ys.val = (Insert.insert x s).sort (· ≤ ·) ⦄ := by
  have order : xs.val.SortedLT := repr.symm ▸ s.sortedLT_sort
  have length : xs.val.length = s.card := by simp [repr]
  unfold epoch_joinsplit.transcript.positions.insert
  have eq : xs.deref.val = xs.val := by simp [alloc.vec.Vec.deref]
  step with search xs.deref x (eq ▸ order)
  rename' ys => i, ys_post => hi
  rw [eq] at hi
  have bound := hi.2.1
  have same : xs.val.toFinset = s := by rw [repr,Finset.sort_toFinset]
  step*
  · rename_i last
    have endpos : i.val = xs.val.length := by scalar_tac
    have ok := placed order hi (by omega)
    rw [ys_post,← List.insertIdx_length_self,← endpos,ok,same]
  · rename_i ne
    rw [ys_post,placed order hi,same]
    intro _
    simpa [i2_post] using ne
  · rename_i dup
    have hit : i2 = x := by simpa only [bne_iff_ne,not_not] using dup
    have mem : x ∈ s := by rw [← same,← hit,i2_post]; simp
    simp [mem,repr]


variable {C : Type} (source : Source C) (state : ℕ → C)
variable {b : ℕ}

def wire (small : b < 32) (s : Finset (Fin (2^b))) :=
  (s.map (index small)).sort (· ≤ ·)

private theorem loop_eq (small : b < 32) (z : Replies) (valid : Provides source state z)
    (c : Cursor) (start : Active z 0 c) (k mask : Usize) (hm : mask.val = 2^b-1) :
    let t := tape (by omega : b ≤ 64) z
    Cursor.positions_loop source.raw c k 64#usize source.input (state c.next_counter.val) mask
        (alloc.vec.Vec.with_capacity Usize k) ⦃ r =>
      r.1.map alloc.vec.Vec.val = (outcome k.val t).map (wire small) ∧
      Active z (consumed k.val ∅ (List.ofFn t)) r.2.1 ∧ r.2.2 = state r.2.1.next_counter.val ⦄ := by
  intro t
  let draws := List.ofFn t
  unfold Cursor.positions_loop
  apply loop.spec_decr_nat (fun p => p.2.1.val)
    (fun p => ∃ (s : Finset (Fin (2^b))) (n : ℕ),
      n + p.2.1.val = 64 ∧ Active z n p.1 ∧
      p.2.2.1 = state p.1.next_counter.val ∧ p.2.2.2.val = wire small s ∧ s.card ≤ k.val ∧
      collect k.val s (draws.drop n) = select k.val t ∧
      n + consumed k.val s (draws.drop n) = consumed k.val ∅ draws)
  · rintro ⟨cursor,remaining,src,xs⟩ ⟨s,n,len,aligned,calls,repr,le,same,time⟩
    dsimp only at len aligned calls repr
    subst src
    have size : xs.val.length = s.card := by simp [repr,wire]
    simp only [Cursor.positions_loop.body]
    split
    · rename_i lt
      have few : s.card < k.val := by scalar_tac
      split
      · rename_i empty
        have nil : draws.drop n = [] := List.drop_eq_nil_of_le (by simp [draws]; scalar_tac)
        simp only [nil,collect,consumed,Nat.add_zero] at time same
        simp only [spec_ok]
        exact ⟨by simp [outcome,← same,ne_of_lt few],time ▸ aligned,trivial⟩
      · rename_i nonzero
        have bound : n < 64 := by scalar_tac
        step
        step with position source state small z valid ⟨n,bound⟩ cursor aligned.1 mask hm
        step with add xs (s.map (index small)) i1 repr (by rw [Finset.card_map]; scalar_tac)
        let y := t ⟨n,bound⟩
        have next : draws.drop n = y :: draws.drop (n+1) := by
          rw [List.drop_eq_getElem_cons (l := draws) (i := n) (by simp [draws,bound])]
          simp only [draws,List.getElem_ofFn,y]
        rw [next,collect,ite_eq_left few] at same
        rw [next,consumed,ite_eq_left few] at time
        refine ⟨⟨Insert.insert y s,n+1,by omega,i1_post1,squeeze1_post,?_,
          (Finset.card_insert_le y s).trans (by omega),same,by omega⟩,by omega⟩
        rw [wire,Finset.map_insert,xs1_post,i1_post]
    · rename_i ge
      have eq : s.card = k.val := by scalar_tac
      cases rest : draws.drop n <;> simp [rest,collect,consumed,eq] at same time
      all_goals
        simp only [spec_ok]
        exact ⟨by simp [outcome,← same,eq,repr],time ▸ aligned,trivial⟩
  · refine ⟨∅,0,rfl,start,rfl,?_,by simp,rfl,by simp⟩
    simp [alloc.vec.Vec.with_capacity,wire]

theorem refines (z : Replies) (valid : Provides source state z)
    (c : Cursor) (start : Active z 0 c) (bits k : Usize)
    (small : bits.val < 32) (fits : k.val ≤ 2^bits.val) :
    let t := tape (by omega : bits.val ≤ 64) z
    Cursor.positions source.raw c bits k 64#usize source.input (state c.next_counter.val) ⦃ r =>
      r.1.map alloc.vec.Vec.val = (outcome k.val t).map (wire small) ∧
      r.2.1.next_counter.val = 1 + (consumed k.val ∅ (List.ofFn t)+4)/8 ∧
      r.2.1.next_counter.val ≤ 9 ∧ r.2.2 = state r.2.1.next_counter.val ⦄ := by
  intro t
  unfold Cursor.positions
  have bound : 2^bits.val < Usize.size := by
    rw [Usize.size_scalarTac_eq.2]
    apply Nat.pow_lt_pow_right (by decide)
    rcases System.Platform.numBits_eq with e|e <;> omega
  have width : bits.val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e|e <;> omega
  have pos := Nat.two_pow_pos bits.val
  step
  rw [Nat.one_shiftLeft,Nat.mod_eq_of_lt bound] at i_post
  step
  step
  step
  apply WP.spec_mono (loop_eq source state small z valid c start k mask (by omega))
  exact fun _ h => ⟨h.1,(counters h.2.1).1,(counters h.2.1).2,h.2.2⟩

open DriftLab.FiatShamir.Blake3 (Digest)

/-- Keep the CV in its native word representation for the channel.
A missing start and an exhausted cursor are distinct error paths. -/
def sample (initial : C) (powBits : U32) (bits k : Usize) :
    Result (Option (CV × Option (List Usize)) × C) := do
  let (start,s) ← Cursor.start source.raw powBits source.input initial
  match start with
  | none => ok (none,s)
  | some (cv,c) =>
    let (xs,_,s') ← Cursor.positions source.raw c bits k 64#usize source.input s
    ok (some (cv,xs.map alloc.vec.Vec.val),s')

def selected (x : Option (CV × Option (List Usize))) : Option (Digest × List Usize) := do
  let (cv,some xs) ← x | none
  some (digest cv,xs)

theorem sample_eq (z : Replies) (valid : Provides source state z)
    (bits k : Usize) (small : bits.val < 32) (fits : k.val ≤ 2^bits.val) :
    let h : bits.val ≤ 64 := by omega
    sample source (state 0) 18#u32 bits k ⦃ r =>
      selected r.1 = (draw h k.val z).map (fun p => (p.1,wire small p.2)) ∧
      (r.1 = none ↔ tag z ≠ 0) ∧ r.2 = state (blocks h k.val z) ⦄ := by
  intro h
  unfold sample
  apply WP.spec_bind (beginStream source state z valid)
  rintro ⟨_|⟨cv,c⟩,s⟩ ⟨calls,test⟩
  · change tag z ≠ 0 at test
    simpa [blocks,draw,test,selected] using calls
  · obtain ⟨pass,copy,aligned⟩ := test
    have one : s = state c.next_counter.val := by
      rw [(counters aligned).1]; exact calls
    subst s
    apply WP.spec_bind (refines source state z valid c aligned bits k small fits)
    rintro ⟨xs,stop,final⟩ ⟨repr,time,_,last⟩
    apply (WP.spec_ok _).mpr
    refine ⟨?_,by simp [pass],by simpa only [blocks,ite_eq_left pass,time] using last⟩
    simp only [draw,ite_eq_left pass,repr]
    cases Positions.outcome k.val (tape h z) <;> simp [selected,cv_eq copy]

def run (initial : C) (bits k : Usize) : Result (Option (Digest × List Usize) × C) := do
  let (x,s) ← sample source initial 18#u32 bits k
  ok (selected x,s)

theorem fromStream (z : Replies) (valid : Provides source state z)
    (bits k : Usize) (small : bits.val < 32) (fits : k.val ≤ 2^bits.val) :
    let h : bits.val ≤ 64 := by omega
    run source (state 0) bits k ⦃ r =>
      r.1 = (draw h k.val z).map (fun p => (p.1,wire small p.2)) ∧
      r.2 = state (blocks h k.val z) ⦄ := by
  intro h
  unfold run
  apply WP.spec_bind (sample_eq source state z valid bits k small fits)
  rintro ⟨x,s⟩ ⟨eq,_,calls⟩
  exact (WP.spec_ok _).mpr ⟨eq,calls⟩

open Ironwood.Boundary.Counters
open scoped BigOperators
noncomputable section

abbrev Compression := Security.Key → Security.Answer

open Ironwood.Verifier.Rust.Framing (first rawKey flags digest_first read_encode)

/-- Instrument the raw callback. The extracted Input supplies both
the length and the flags and keeps the CV fixed across refills. -/
def oracle (f : Compression) (block : Block) : Source (List ℕ) :=
  let reply := fun a => encode (f (rawKey a))
  ⟨⟨⟨fun _ a => ok (reply a)⟩,fun calls a => ok (reply a,calls ++ [a.2.2.1.val])⟩,
    ⟨first (block.1,block.1),encode block.2⟩⟩

theorem oracle_eq (f : Compression) (b : Block) (i : U64) (cs : List ℕ) :
    Input.squeeze (oracle f b).raw (oracle f b).input i cs =
      ok (encode (f (b.1,b.2,i.bv,64,24)),cs ++ [i.val]) := by
  simp [Input.squeeze,flags,oracle,rawKey,digest_first,read_encode]

theorem provides (f : Compression) (block : Block) :
    Provides (oracle f block) List.range ((group f).1 block) := by
  intro i hi
  rw [oracle_eq]
  apply (WP.spec_ok _).mpr
  refine ⟨?_,List.range_succ.symm⟩
  change Matches (encode _) _
  have eq := read (group f).1 (group f).2 block ⟨i.val,hi⟩
  rw [Prod.mk.eta,Equiv.symm_apply_apply] at eq
  rw [← eq]
  have same : BitVec.ofNat 64 i.val = i.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i.val < 2^64 from i.bv.isLt)]
    rfl
  simp only [key,same]
  exact encoded _

theorem raw (f : Compression) (block : Block)
    (bits k : Usize) (small : bits.val < 32) (fits : k.val ≤ 2^bits.val) :
    let h : bits.val ≤ 64 := by omega
    let z := (group f).1 block
    run (oracle f block) [] bits k ⦃ r =>
      r.1 = (draw h k.val z).map (fun p => (p.1,wire small p.2)) ∧
      r.2 = List.range (blocks h k.val z) ∧ r.2.length ≤ 9 ⦄ := by
  intro h z
  apply WP.spec_mono (fromStream _ _ _ (provides f block) bits k small fits)
  rintro r ⟨eq,calls⟩
  exact ⟨eq,calls,by rw [calls,List.length_range]; exact (Query.range h k.val z).2⟩

/-- Pointwise agreement on the same table for an arbitrary adaptive
prefix. Only the indicated counter prefix enters the first-answer log. -/
theorem adaptive (f : Compression) (a : Security.Game Block)
    (bits k : Usize) (small : bits.val < 32) (fits : k.val ≤ 2^bits.val) :
    let before := Table.play f (Boundary.Raw.program a) []
    let after := Table.play f (Boundary.Sampling.trial (by omega : bits.val ≤ 64) k.val a) []
    run (oracle f before.2) [] bits k ⦃ r =>
      r.1 = after.2.map (fun p => (p.1,wire small p.2)) ∧
      after.1 = Boundary.Sampling.trace before.2 f before.1 0 r.2.length ∧
      r.2 = List.range r.2.length ∧ r.2.length ≤ 9 ⦄ := by
  dsimp only
  rw [Boundary.Sampling.adaptive]
  apply WP.spec_mono (raw f _ bits k small fits)
  rintro r ⟨eq,calls,cap⟩
  exact ⟨eq,by rw [calls,List.length_range],by rw [calls,List.length_range],cap⟩

/-- Vary just this fresh stream. Keep every other raw compression answer
fixed. The decision and sorted positions are joint with the next CV. -/
theorem observed (s : Streams) (rest : Rest) (block : Block)
    (bits k : Usize) (small : bits.val < 32) [Nonempty (Fin k.val ↪ Fin (2^bits.val))]
    (fits : k.val ≤ 2^bits.val) :
    ∃ out : Replies → Option (Digest × List Usize),
      (∀ z, let f := group.symm (Function.update s block z,rest)
            run (oracle f block) [] bits k ⦃ r => r.1 = out z ∧ r.2 = List.range (blocks (by omega : bits.val ≤ 64) k.val z) ∧
              r.2.length ≤ 9 ⦄) ∧
      ∀ pay : Option (Digest × List Usize) → ℝ,
      let δ := exhaustion (Fin (2^bits.val)) k.val 64
      (𝔼 z, pay (out z)) = δ * pay none + (1 - δ) *
        𝔼 cv : Digest, 𝔼 a : Outer.Link.Sample (Fin (2^bits.val)) k.val,
          pay ((ideal k.val cv a).map fun p => (p.1,wire small p.2)) := by
  have h : bits.val ≤ 64 := by omega
  refine ⟨fun z => (draw h k.val z).map (fun p => (p.1,wire small p.2)),?_,?_⟩
  · intro z f
    have path := raw f block bits k small fits
    have same : (group f).1 block = z := by simp [f]
    simp only [same] at path
    exact path
  · intro pay
    have dist := Query.distribution h k.val (fun o => pay (o.map fun p => (p.1,wire small p.2)))
    simp only [Option.map_none] at dist
    exact dist

end
end Ironwood.Verifier.Rust.Positions
