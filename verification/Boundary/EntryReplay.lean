import Boundary.EntryWire

/-! Recover the prefix from the actual ordered first-answer log. Only the
counter-zero call contributes a chaining value. The other counters can
already be in the history, in any order, at either transition. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab FiatShamir.Blake3 Ironwood.Commitment
open scoped Classical

namespace Channel
variable (f : Table)

theorem log_prefix (l : History) (cs : List Key) : l <+: log f l cs := by
  induction cs generalizing l with
  | nil => exact List.prefix_refl _
  | cons k ks ih =>
    refine List.IsPrefix.trans ?_ (ih (Sampling.record f l k))
    unfold Sampling.record
    split
    · exact ⟨_,rfl⟩
    · exact List.prefix_refl _

theorem logged {l : History} (ok : Sampling.Consistent f l) {cs : List Key} {k : Key}
    (used : k ∈ cs) : (log f l cs).lookup k = some (f k) := by
  induction cs generalizing l with
  | nil => contradiction
  | cons q qs ih =>
    rcases List.mem_cons.mp used with rfl | later
    · obtain ⟨t,eq⟩ := log_prefix f (Sampling.record f l k) qs
      change (log f (Sampling.record f l k) qs).lookup k = _
      rw [← eq,Log.lookup_append]
      cases old : l.lookup k with
      | none =>
        rw [Sampling.record,ite_eq_left old,Log.lookup_append,old]
        simp [Log.lookup]
      | some x => rw [Sampling.record,ite_eq_right (by simp [old]),old,ok _ _ old]; rfl
    · exact ih (Sampling.kept _ ok _) later

end Channel

namespace Entry
open Channel (Bytes Table)
open FieldStream (key stream)
set_option maxHeartbeats 300000
set_option maxRecDepth 1200

def answerTail (v : Values) := wire (lastBlock v 0) 4

theorem answer_tail (v : Values) (nonce : BitVec 64) :
    Channel.tagged (answerTail v) nonce = lastBlock v nonce := by
  apply Ironwood.Verifier.Query.eight.symm_apply_eq.mpr
  funext i
  by_cases lt : i.val < 4
  · rw [ite_eq_right (by omega),answerTail,lane _ _ _ lt]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl|rfl|rfl|rfl <;> simp [Ironwood.Verifier.Query.eight,lastBlock]
  rw [answerTail,pad _ _ _ (by omega)]
  have hi : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · rfl
  · change (0 : Ironwood.Verifier.Query.Limb) = (Ironwood.Verifier.Query.halves 0).2
    apply Fin.ext
    rw [Ironwood.Verifier.Query.high]
    simp
  · change (0 : Ironwood.Verifier.Query.Limb) =
      (Ironwood.Verifier.Query.halves (nonce ++ (0 : BitVec 64))).1
    apply Fin.ext
    rw [Ironwood.Verifier.Query.low]
    change 0 = _
    rw [BitVec.toNat_append_eq_mul_add]
    simp
  · change nonce.toFin = (Ironwood.Verifier.Query.halves (nonce ++ (0 : BitVec 64))).2
    apply Fin.ext
    rw [Ironwood.Verifier.Query.high,BitVec.toNat_append_eq_mul_add]
    simp

def frame (b : Fin 3 → Block) (tail : Bytes) :=
  wire (b 0) 8 ++ wire (b 1) 8 ++ wire (b 2) 8 ++ tail

def headerBytes (x : Security.Public) (r : Digest) :=
  frame (Fin.init (Header.blocks x r)) (wire (Header.blocks x r (Fin.last 3)) 6)

def answerBytes (v : Values) := answerTail v

@[simp] theorem header_len (x : Security.Public) (r : Digest) :
    (headerBytes x r).length = 240 := by simp [headerBytes,frame]

@[simp] theorem answer_len (v : Values) : (answerBytes v).length = 32 := by
  simp [answerBytes,answerTail]

variable (f : Table)

def three (d : Digest) (bs : Fin 3 → Block) : Digest × List Key :=
  let a : Key := (d,bs 0,0,64,16)
  let b : Key := ((f a).1,bs 1,0,64,16)
  let c : Key := ((f b).1,bs 2,0,64,16)
  ((f c).1,[a,b,c])

theorem absorb_frame (d : Digest) (bs : Fin 3 → Block) (tail : Bytes)
    (more : tail ≠ []) (fit : tail.length ≤ 56) :
    Channel.absorb f (Channel.empty d) (frame bs tail) =
      ⟨(three f d bs).1,tail,(three f d bs).2⟩ := by
  have h := Channel.three_blocks f d [] (wire (bs 0) 8) (wire (bs 1) 8)
    (wire (bs 2) 8) tail (by simp) (by simp) (by simp) more fit 0
  simpa only [Channel.prepare,lt_self_iff_false,false_and,ite_false,full,
    List.nil_append,three,frame] using h

variable (d : Digest) (x : Security.Public) (r : Digest) (v : Values) (n : BitVec 64)

def headPath := three f d (Fin.init (Header.blocks x r))
def parent := ((headPath f d x r).1,Header.blocks x r (Fin.last 3))
def childPath (_ : Values) : Digest × List Key := ((f (key (parent f d x r) 0)).1,[])
def child := ((childPath f d x r v).1,lastBlock v n)

def prelude := (headPath f d x r).2 ++ Channel.squeezeKeys (parent f d x r) (List.range 11)
  ++ (childPath f d x r v).2

theorem frames :
    let p := parent f d x r
    let b := child f d x r v n
    let points := (entrySplit (stream f p 10)).2.1
    let z := stream f b 4
    run n f d (headerBytes x r) (answerBytes v) =
      if n.toNat ≥ 2^64-1 then (prelude f d x r v,none)
      else if (Ironwood.Verifier.Query.eight (z 0) 7).val < 2^59 then
        (prelude f d x r v ++ Channel.squeezeKeys b (List.range 5),
          some ((z 0).1,points,(innerSplit z).2.2.1))
      else (prelude f d x r v ++ [key b 0],none) := by
  intro p b points z
  have first := absorb_frame f d (Fin.init (Header.blocks x r))
    (wire (Header.blocks x r (Fin.last 3)) 6) (by intro h; have := congrArg List.length h; simp at this)
    (by simp)
  have second := Channel.chunk f (Channel.empty (f (key p 0)).1) (answerTail v)
    (by simp [Channel.empty,answerTail])
  rw [run,headerBytes,first]
  have hp : Channel.block ⟨(headPath f d x r).1,wire (Header.blocks x r (Fin.last 3)) 6,
      (headPath f d x r).2⟩ 0 0 = p := by
    simp only [Channel.block,lt_self_iff_false,ite_false,header_tail]; rfl
  unfold headPath at hp
  simp only [hp,answerBytes,show (stream f p 10 0).1 = (f (key p 0)).1 from rfl,second]
  have hc : Channel.block ⟨(childPath f d x r v).1,answerTail v,(childPath f d x r v).2⟩ 5 n =
      b := by simp only [Channel.block,ite_eq_left (by decide : 5 > 0),answer_tail]; rfl
  unfold childPath at hc
  dsimp only [p]
  simp only [result,prelude,childPath,headPath,Channel.empty,List.nil_append,List.append_assoc]
  simp only [hc]
  split_ifs <;> rfl

/-- Read the counter-zero spine from any log containing the required keys. -/
private theorem extend {h : History} {tag : ℕ → Bool → BitVec 32} {m : ℕ}
    {bs : Fin (m+1) → Block} {last : Bool} {k : Key}
    (prev : (Blocks.hash tag d 0 m false (Fin.init bs)).replay h = some k.1)
    (eq : (k.1,bs (Fin.last m),0,64,tag m last) = k)
    (seen : h.lookup k = some (f k)) :
    (Blocks.hash tag d 0 (m+1) last bs).replay h = some (f k).1 := by
  rw [Blocks.hash,Algo.replay_bind,prev,Option.bind_some,eq,compress,Algo.replay,seen]
  rfl

theorem spine {h : History}
    (seen : ∀ k ∈ prelude f d x r v, h.lookup k = some (f k)) :
    (Header.prefixHash d x r).replay h = some (parent f d x r).1 ∧
    (prefixRun d x r v).replay h = some (childPath f d x r v).1 := by
  let a : Key := (d,Header.blocks x r 0,0,64,16)
  let b : Key := ((f a).1,Header.blocks x r 1,0,64,16)
  let c : Key := ((f b).1,Header.blocks x r 2,0,64,16)
  let p := key (parent f d x r) 0
  have head : ∀ k ∈ [a,b,c], h.lookup k = some (f k) :=
    fun k hk => seen k (List.mem_append_left _ (List.mem_append_left _ hk))
  have ha := head a (by simp)
  have hb := head b (by simp)
  have hc := head c (by simp)
  have hp := seen p (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)))
  constructor
  · unfold Header.prefixHash
    change _ = some (f c).1
    refine extend f d ?_ ?_ hc
    · refine extend f d ?_ ?_ hb
      · exact extend f d rfl rfl ha
      · rfl
    · rfl
  · unfold prefixRun
    change _ = some (f p).1
    refine extend f d ?_ ?_ hp
    · refine extend f d ?_ ?_ hc
      · refine extend f d ?_ ?_ hb
        · exact extend f d rfl rfl ha
        · rfl
      · rfl
    · rfl

def calls := (run n f d (headerBytes x r) (answerBytes v)).1

theorem includes : prelude f d x r v <+: calls f d x r v n := by
  rw [calls,frames]
  split_ifs <;> first | exact List.prefix_refl _ | exact List.prefix_append _ _

/-- The earlier log need not contain a single counter of this family.
Conversely it can already contain every one, in any order. -/
structure Bound (h : History) : Prop where
  points : ∀ i : Fin 11, h.lookup (key (parent f d x r) i.val) =
    some (stream f (parent f d x r) 10 i)
  entry : ∀ (l t : History) (e : DriftLab.Entry Answer), h = l ++ [e] ++ t →
    Counters.blockOf e.input = parent f d x r →
    Header.atKey d l e.input = some (x,r) ∧ Fixed l h r
  inner : ∀ (l t : History) (e : DriftLab.Entry Answer), h = l ++ [e] ++ t →
    Counters.blockOf e.input = child f d x r v n →
    atInner d l e.input = some (x,r,v,n)

theorem binding {l h : History} (ok : Sampling.Consistent f l)
    (cut : Channel.log f l (calls f d x r v n) <+: h) (good : ¬ Bad d h) :
    Bound f d x r v n h := by
  have seen (k) (hk : k ∈ prelude f d x r v) : h.lookup k = some (f k) := by
    obtain ⟨t,rfl⟩ := cut
    rw [Log.lookup_append,Channel.logged f ok ((includes f d x r v n).subset hk)]
    rfl
  obtain ⟨first,second⟩ := spine f d x r v seen
  constructor
  · intro i
    exact seen _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)))
  · intro a t e eq same
    subst h
    obtain ⟨cv,msg⟩ := Prod.mk.inj same
    exact before_entry d good (first.trans (congrArg some cv.symm)) msg
  · intro a t e eq same
    subst h
    obtain ⟨cv,msg⟩ := Prod.mk.inj same
    exact before_inner d good (second.trans (congrArg some cv.symm)) msg

/-- The replay table is a deterministic completion of the public log.
Every coordinate used below is present, so the default is immaterial. -/
def table (h : Security.History) : Table := fun k =>
  (Security.lookup h k).getD ((0,0),(0,0))

theorem read_points {l h : History} (ok : Sampling.Consistent f l)
    (cut : Channel.log f l (calls f d x r v n) <+: h) :
    let g := table (Raw.history h)
    parent g d x r = parent f d x r ∧
      stream g (parent g d x r) 10 = stream f (parent f d x r) 10 := by
  intro g
  have seen (k) (hk : k ∈ prelude f d x r v) : g k = f k := by
    unfold g table
    rw [← Raw.same]
    obtain ⟨t,rfl⟩ := cut
    rw [Log.lookup_append,Channel.logged f ok ((includes f d x r v n).subset hk)]
    rfl
  have head : ∀ k ∈ (headPath f d x r).2, g k = f k :=
    fun k hk => seen k (List.mem_append_left _ (List.mem_append_left _ hk))
  have hp : parent g d x r = parent f d x r := by
    let bs := Fin.init (Header.blocks x r)
    let a : Key := (d,bs 0,0,64,16)
    let b : Key := ((f a).1,bs 1,0,64,16)
    let c : Key := ((f b).1,bs 2,0,64,16)
    change ∀ k ∈ [a,b,c], g k = f k at head
    change ((g ((g ((g a).1,bs 1,0,64,16)).1,bs 2,0,64,16)).1,_) = _
    rw [head a (by simp),head b (by simp),head c (by simp)]
    rfl
  refine ⟨hp,?_⟩
  rw [hp]
  funext i
  exact seen _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)))

end Entry
end Ironwood.Boundary
