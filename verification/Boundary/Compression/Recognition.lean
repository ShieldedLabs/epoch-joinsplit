import Boundary.Compression.EntryOffer

/-! Identify an entry family by its first occurrence, even if that was
a speculative continuation. The index fits in one half of a stamp. The
other half is reserved. This is an ideal identity, never a wire label. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment
open FieldStream (key)
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

def family (k : Key) : Option Counters.Block :=
  if k.2.2.2 = (64,24) then some (Counters.blockOf k) else none

@[simp] theorem family_key (b : Counters.Block) (i : ℕ) : family (key b i) = some b := by
  simp [family,key,Counters.blockOf]

@[simp] theorem family_absorb (s : Channel.State) : family (Channel.input s) = none := by
  simp [family,Channel.input]

theorem family_merkle (k : Key) (tree : k.2.2.2.2.toNat ≤ 4) : family k = none := by
  have ne : k.2.2.2 ≠ (64,24) := by
    intro eq
    rw [eq] at tree
    contradiction
  rw [family,ite_eq_right ne]

def index (l : History) (b : Counters.Block) :=
  l.findIdx fun e => decide (family e.input = some b)

def stamp (r : Verifier.Recovery.FirstCommitment) (i : ℕ) : Online.Stamp :=
  Verifier.Recovery.familyStamp (BitVec.ofNat 128 i,r.basis) r.digest

theorem stamp_iff {r s : Verifier.Recovery.FirstCommitment} {i j : ℕ} (hi : i < 2^128) (hj : j < 2^128) :
    stamp r i = stamp s j ↔ i = j ∧ r = s := by
  constructor
  · intro eq
    have pos := congrArg (fun a : Online.Stamp => a.state.1.toNat) eq
    simp only [stamp,Verifier.Recovery.familyStamp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at pos
    refine ⟨pos,?_⟩
    have basis := congrArg (fun a : Online.Stamp => a.state.2) eq
    have digest := congrArg Online.Stamp.root eq
    cases r; cases s
    exact congrArg₂ Verifier.Recovery.FirstCommitment.mk basis digest
  · rintro ⟨rfl,rfl⟩; rfl

theorem index_first {l t : History} {e : Drift.Entry Answer} {b : Counters.Block}
    (first : index l b = l.length) (current : family e.input = some b) :
    index (l ++ [e] ++ t) b = l.length := by
  unfold index at *
  rw [List.append_assoc,List.findIdx_append]
  simp [first,List.findIdx_cons,current]

/-- The child immediately follows the counter-zero header squeeze. -/
inductive Source
  | header
  | reply (parent : Counters.Block)

def source (_ : Digest) (l : History) (b : Counters.Block) : Option Source := do
  let k ← producer l b.1
  if k.2.2.2.2 = 16 then return .header
  return .reply (Counters.blockOf k)

theorem avoids {d : Digest} {h : History} (good : ¬Entry.Bad d h)
    {e : Drift.Entry Answer} (mem : e ∈ h) : e.output.1 ≠ d := by
  intro eq
  obtain ⟨l,t,rfl⟩ := List.append_of_mem mem
  exact good (.inr ⟨l,t,e,by simp,by simp [Entry.watch,eq]⟩)

variable (f : Channel.Table) (d : Digest) (x : Security.Public) (r : Verifier.Recovery.FirstCommitment)
    (v : Entry.Values) (n : BitVec 64) {l t : History} {e : Drift.Entry Answer}

theorem header_source (good : ¬Entry.Bad d (l ++ [e] ++ t))
    (seen : ∀ k ∈ Entry.prelude f d x r v, Log.lookup (l ++ [e] ++ t) k = some (f k))
    (current : Counters.blockOf e.input = Entry.parent f d x r) :
    source d l (Entry.parent f d x r) = some .header := by
  have ok := not_not.mp (not_or.mp good).1
  have fixed := ok.pin (d := e.input.1) (.inl rfl)
  rw [(Prod.mk.inj current).1] at fixed
  let bs := Fin.init (Header.blocks x r)
  let a : Key := (d,bs 0,0,64,16)
  let b : Key := ((f a).1,bs 1,0,64,16)
  let c : Key := ((f b).1,bs 2,0,64,16)
  have head : ∀ k ∈ [a,b,c], (l ++ [e] ++ t).lookup k = some (f k) :=
    fun k hk => seen k (List.mem_append_left _ (List.mem_append_left _ hk))
  have hit := fixed _ (Log.mem_of_lookup (head c (by simp))) rfl
  change producer l (Entry.parent f d x r).1 = some c at hit
  rw [source,hit]
  rfl

theorem child_source (good : ¬Entry.Bad d (l ++ [e] ++ t))
    (seen : ∀ k ∈ Entry.prelude f d x r v, Log.lookup (l ++ [e] ++ t) k = some (f k))
    (current : Counters.blockOf e.input = Entry.child f d x r v n) :
    source d l (Entry.child f d x r v n) = some (.reply (Entry.parent f d x r)) ∧
      ∃ a ∈ l, a.input = key (Entry.parent f d x r) 0 := by
  have ok := not_not.mp (not_or.mp good).1
  have fixed := ok.pin (d := e.input.1) (.inl rfl)
  rw [(Prod.mk.inj current).1] at fixed
  let p := key (Entry.parent f d x r) 0
  have mem := Log.mem_of_lookup (seen p (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩))))
  have prev : producer l (f p).1 = some p := fixed _ mem rfl
  obtain ⟨a,ha,eq,_⟩ := producer_mem prev
  refine ⟨?_,a,ha,eq⟩
  change producer l (Entry.child f d x r v n).1 = some p at prev
  rw [source,prev]
  rfl

end Ironwood.Boundary.Simulator
