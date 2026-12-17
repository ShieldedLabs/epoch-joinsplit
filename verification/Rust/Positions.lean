import Rust.Draw
import Boundary.Compression.Sampling

noncomputable section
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


open Ironwood.Boundary
open Cursor (Offset family trace)
open Framing (keyOracle)
open FieldStream (front)
open epoch_joinsplit.transcript
set_option maxRecDepth 6000

abbrev Aligned (z : Replies) (n : ℕ) (c : XofCursor) := Offset true (m := 8) z n c

-- The refill branch has a transient offset of zero. It always reads
-- a limb before returning control to the caller.
def Active (z : Replies) (n : ℕ) (c : XofCursor) := Aligned z n c ∧ 0 < c.pos.val

theorem counters {z : Replies} {n : ℕ} {c : XofCursor} (h : Active z n c) :
    c.next_counter.val = 1 + (n+4)/8 ∧ c.next_counter.val ≤ 9 := by
  obtain ⟨⟨j,_,hc,le,e⟩,pos⟩ := h
  simp [front] at e
  omega

variable {b : ℕ}

private theorem fits (small : b < 32) : b < UScalarTy.Usize.numBits := by
  change b < System.Platform.numBits
  rcases System.Platform.numBits_eq with e|e <;> omega

def index (small : b < 32) : Fin (2^b) ↪ Usize where
  toFun x := Usize.ofNatCore x.val (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (fits small).le))
  inj' := by
    intro x y h
    apply Fin.ext
    exact congrArg (fun x : Usize => x.val) h

def wire (small : b < 32) (s : Finset (Fin (2^b))) :=
  (s.map (index small)).sort (· ≤ ·)


private theorem mask_word (small : b < 32) (z : Replies) (i : Fin 64)
    (x mask : Usize) (v : U64) (hm : mask.val = 2^b-1)
    (hv : v.val = (words z i).val) (hx : x = UScalar.cast .Usize v &&& mask) :
    x = index small (tape (by omega : b ≤ 64) z i) := by
  apply UScalar.eq_of_val_eq
  rw [hx,UScalar.val_and,UScalar.cast_val_eq,hm,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (fits small).le),hv]
  rfl

variable (f : Channel.Table) (q : FieldStream.Block) (l : List Security.Key)

private theorem loop_eq (small : b < 32) (z : Replies) (hz : z = FieldStream.stream f q 8)
    (c : XofCursor) (hq : family c.cv c.block = q)
    (start : Active z 0 c) (k mask : Usize) (hm : mask.val = 2^b-1) :
    let t := tape (by omega : b ≤ 64) z
    XofCursor.positions_loop (keyOracle f) c k (trace l q c.next_counter.val) mask
        (alloc.vec.Vec.with_capacity Usize k) 64#i32 ⦃ r =>
      r.1.map alloc.vec.Vec.val = (outcome k.val t).map (wire small) ∧
      Active z (consumed k.val ∅ (List.ofFn t)) r.2.1 ∧ r.2.1.next_cv = c.next_cv ∧
      r.2.2 = trace l q r.2.1.next_counter.val ⦄ := by
  intro t
  let draws := List.ofFn t
  unfold XofCursor.positions_loop
  apply loop.spec_decr_nat (fun p => p.2.2.2.val.toNat)
    (fun p => ∃ (s : Finset (Fin (2^b))) (n : ℕ),
      n + p.2.2.2.val.toNat = 64 ∧ 0 ≤ p.2.2.2.val ∧ Active z n p.1 ∧
      family p.1.cv p.1.block = q ∧ p.1.next_cv = c.next_cv ∧
      p.2.1 = trace l q p.1.next_counter.val ∧ p.2.2.1.val = wire small s ∧ s.card ≤ k.val ∧
      collect k.val s (draws.drop n) = select k.val t ∧
      n + consumed k.val s (draws.drop n) = consumed k.val ∅ draws)
  · rintro ⟨cursor,src,xs,remaining⟩ ⟨s,n,len,nn,aligned,fam,cv,calls,repr,le,same,time⟩
    dsimp only at len nn aligned fam cv calls repr
    subst src
    have size : xs.val.length = s.card := by simp [repr,wire]
    simp only [XofCursor.positions_loop.body]
    split
    · rename_i lt
      have few : s.card < k.val := by scalar_tac
      split
      · rename_i empty
        have nil : draws.drop n = [] := List.drop_eq_nil_of_le (by simp [draws]; scalar_tac)
        simp only [nil,collect,consumed,Nat.add_zero] at time same
        simp only [spec_ok]
        exact ⟨by simp [outcome,← same,ne_of_lt few],time ▸ aligned,cv,trivial⟩
      · rename_i nonzero
        have bound : n < 64 := by scalar_tac
        step
        have rd := Cursor.read f true (by decide : 8+1 < 2^64)
          ⟨n,by change n < 67; omega⟩ cursor l
        dsimp only at rd
        rw [fam,← hz] at rd
        apply WP.spec_bind (rd aligned.1)
        rintro ⟨v,cur,cs⟩ ⟨val,off,pos,key,kept,logged⟩
        dsimp only at val off pos key kept logged
        step
        step
        have pick := mask_word small z ⟨n,bound⟩ i3 mask v hm val (UScalar.eq_of_val_eq (i3_post.trans (by rw [r_post])))
        step with add xs (s.map (index small)) i3 repr (by rw [Finset.card_map]; scalar_tac)
        let y := t ⟨n,bound⟩
        have next : draws.drop n = y :: draws.drop (n+1) := by
          rw [List.drop_eq_getElem_cons (l := draws) (i := n) (by simp [draws,bound])]
          simp only [draws,List.getElem_ofFn,y]
        rw [next,collect,ite_eq_left few] at same
        rw [next,consumed,ite_eq_left few] at time
        refine ⟨⟨Insert.insert y s,n+1,by omega,by omega,⟨off,pos⟩,key,kept.trans cv,logged,?_,
          (Finset.card_insert_le y s).trans (by omega),same,by omega⟩,by omega⟩
        rw [wire,Finset.map_insert,xs1_post,pick]
    · rename_i ge
      have eq : s.card = k.val := by scalar_tac
      cases rest : draws.drop n <;> simp [rest,collect,consumed,eq] at same time
      all_goals
        simp only [spec_ok]
        exact ⟨by simp [outcome,← same,eq,repr],time ▸ aligned,cv,trivial⟩
  · refine ⟨∅,0,rfl,by dsimp; decide,start,hq,rfl,rfl,?_,by simp,rfl,by simp⟩
    simp [alloc.vec.Vec.with_capacity,wire]

theorem positions (z : Replies) (hz : z = FieldStream.stream f q 8)
    (c : XofCursor) (hq : family c.cv c.block = q)
    (start : Active z 0 c) (bits k : Usize)
    (small : bits.val < 32) (fit : k.val ≤ 2^bits.val) :
    let t := tape (by omega : bits.val ≤ 64) z
    XofCursor.positions (keyOracle f) c bits k (trace l q c.next_counter.val) ⦃ r =>
      r.1.map alloc.vec.Vec.val = (outcome k.val t).map (wire small) ∧
      r.2.1.next_cv = c.next_cv ∧
      r.2.2 = trace l q (1 + (consumed k.val ∅ (List.ofFn t)+4)/8) ⦄ := by
  intro t
  unfold XofCursor.positions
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
  apply WP.spec_mono (loop_eq f q l small z hz c hq start k mask (by omega))
  exact fun _ h => ⟨h.1,h.2.2.1,h.2.2.2.trans (congrArg (trace l q) (counters h.2.1).1)⟩

open Draw (bind_eq_ok post)

theorem verified_positions {s : Channel.State} {c : ChainedChannel} (h : Framing.Stored s c)
    (nonce bound : U64) (bits k : Usize) (small : bits.val < 32) (fit : k.val ≤ 2^bits.val)
    {v : alloc.vec.Vec Usize} {after : OracleChannel (List Security.Key)}
    (run : OracleChannel.verify_positions (keyOracle f) ⟨c,s.calls⟩ nonce 18#u32 bound bits k =
      ok (.Ok v,after)) :
    let q := Draw.request f s nonce 18#u32
    let z : Replies := FieldStream.stream f q 8
    let hb : bits.val ≤ 64 := by omega
    Draw.ValidNonce nonce bound 18#u32 ∧
    (draw hb k.val z).map (fun p => (p.1,wire small p.2)) = some ((z 0).1,v.val) ∧
    Framing.Stored (Channel.empty (z 0).1 after.oracle) after.channel ∧
    after.oracle = trace (Channel.prepare f s 18).calls q (blocks hb k.val z) := by
  intro q z hb
  unfold OracleChannel.verify_positions at run
  obtain ⟨⟨res,mid,src⟩,trial,run⟩ := bind_eq_ok run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok cur =>
    obtain ⟨valid,paid,next,pos,here,off,counter,logEq⟩ :=
      Draw.checked f h nonce bound 18#u32 (by decide) trial 8
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨o,last,calls⟩,vec,run⟩ := bind_eq_ok run
    cases o with
    | none => simp [core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some values =>
      simp [core.option.Option.ok_or] at run
      obtain ⟨ch,commit,run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      let prior := (Channel.prepare f s 18).calls
      have srcEq : src = trace prior q cur.next_counter.val := by rw [counter]; exact logEq
      rw [srcEq] at vec
      obtain ⟨items,stable,history⟩ :=
        post vec (positions f q prior z rfl cur here ⟨off,pos⟩ bits k small fit)
      have stored := post commit (Framing.reset mid last.next_cv calls)
      rw [stable,next] at stored
      have tagOK : tag z = 0 := (work z).mpr paid
      refine ⟨valid,?_,stored,?_⟩
      · simp only [draw,ite_eq_left tagOK,Option.map_map]
        cases out : outcome k.val (tape hb z) <;> simp [out] at items ⊢
        exact items.symm
      · rw [blocks,ite_eq_left tagOK]
        exact history

end Ironwood.Verifier.Rust.Positions
