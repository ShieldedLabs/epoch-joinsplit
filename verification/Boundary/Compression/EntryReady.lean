import Boundary.Compression.FirstTouch

/-! A child can be allocated after only counter zero of its parent.
The private pin already exists then. Its value is checked against all
11 public counters only in the completed entry trace. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment FieldStream
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {d : Digest} {l : History} {h : Online.Log} {c : Codec}
  {b : Counters.Block}

theorem mapped (c : Codec) (l : History) (k : Key) :
    Log.lookup (l.map (decode c)) k = (l.lookup k).map (c k) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨i,y⟩ := e
    by_cases eq : i = k
    · subst i; simp [decode,Log.lookup]
    · simpa [decode,Log.lookup,eq] using ih

variable {plan : Schedule d}

theorem Walk.stream_eq (walk : Walk plan.rule l h c)
    {n : ℕ} {f : Channel.Table} {z : Codec}
    (same : ∀ k, family k = some b → c k = z k)
    (seen : ∀ i : Fin (n+1), l.lookup (key b i.val) = some (f (key b i.val))) :
    stream f b n = stream (applyTable z (Entry.table (Raw.history (Online.raw h)))) b n := by
  funext i
  have hit := seen i
  rw [← walk.projection,mapped] at hit
  simp only [stream,applyTable,Entry.table,← Raw.same]
  rw [← same _ (family_key ..)]
  cases read : Log.lookup (Online.raw h) (key b i.val) <;> simp [read] at hit ⊢
  exact hit.symm

theorem block_of {k : Key} (hit : family k = some b) : Counters.blockOf k = b := by
  unfold family at hit
  split at hit <;> simp_all only [Option.some.injEq,reduceCtorEq]

variable (f : Channel.Table) (x : Security.Public) (r : Verifier.Recovery.FirstCommitment) (v : Entry.Values) (n : BitVec 64)

def Observed (d : Digest) (l : History) :=
  ∀ k ∈ Entry.prelude f d x r v, l.lookup k = some (f k)

theorem Walk.reserved {t : History} (walk : Walk plan.rule l h c)
    (fits : l.length < 2^128) (good : ¬Entry.Bad d (l ++ t))
    (seen : Observed f x r v d (l ++ t))
    (used : index l (Entry.parent f d x r) < l.length) :
    let b := Entry.parent f d x r
    let s := stamp r (index l b)
    ∃ p : Entry.Pins, h.lookup (pinRequest s) = some p ∧
      ∀ k, family k = some b → c k = install pinSplit identity b p k := by
  obtain ⟨m,e,w,u,a,eq,prev,hit,first,_,stored⟩ := walk.first used
  subst l
  rw [List.append_assoc (m ++ [e])] at good seen
  have small : m.length < 2^128 := by simp only [List.length_append] at fits; omega
  have fresh := prev.free_pin r le_rfl small
  have picked := entry_rule (h := u) (c := a) f d x r v good seen hit first fresh
  have depth := (entry_paths seen).1.depth (Prod.mk.inj (block_of hit)).1 good
  have short : (ancestry m e.input.1).2.length ≤ 4 := depth.trans_le (show 3 ≤ 4 by decide)
  obtain ⟨p,read,update⟩ := stored _ (plan.entry short picked)
  dsimp only
  rw [index_first first hit]
  refine ⟨p,read,?_⟩
  intro k hk
  have clear := prev.clear (k := k) fun j mem _ => by rw [hk]; exact absent.mp first j mem
  rw [update k hk]
  change install pinSplit a _ _ k = _
  funext z
  exact congrFun clear _

def points (f : Channel.Table) (d : Digest) (x : Security.Public) (r : Verifier.Recovery.FirstCommitment) :=
  (Entry.entrySplit (stream f (Entry.parent f d x r) 10)).2.1

def branch (f : Channel.Table) (d : Digest) (x : Security.Public) (r : Verifier.Recovery.FirstCommitment) (l : History) :=
  stamp r (index l (Entry.parent f d x r))

theorem Walk.pins (walk : Walk plan.rule l h c)
    (fits : l.length < 2^128) (good : ¬Entry.Bad d l)
    (seen : Observed f x r v d l) :
    h.lookup (pinRequest (branch f d x r l)) = some (points f d x r) := by
  have all (i : Fin (10+1)) : l.lookup (key (Entry.parent f d x r) i.val) =
      some (f (key (Entry.parent f d x r) i.val)) :=
    seen _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)))
  have used := present.mpr ⟨_,Log.mem_of_lookup (all 0),family_key ..⟩
  obtain ⟨p,read,update⟩ := walk.reserved f x r v (t := []) fits (by simpa) (by simpa) used
  have eq := walk.stream_eq update all
  unfold points
  rw [eq,(read_pin (fun _ => rfl) p _).1]
  exact read

theorem Walk.attempt (walk : Walk plan.rule l h c)
    (fits : l.length < 2^128) (good : ¬Entry.Bad d l)
    (seen : Observed f x r v d l)
    (zero : l.lookup (key (Entry.child f d x r v n) 0) =
      some (f (key (Entry.child f d x r v n) 0))) :
    let b := Entry.child f d x r v n
    ∃ z : Batch 4, h.lookup (initialRequest (branch f d x r l) (pin (points f d x r) v) b) =
      some (Entry.trial z (label b)) ∧
      ∀ i : Fin 5, l.lookup (key b i.val) = some (f (key b i.val)) → z i = f (key b i.val) := by
  have pins := walk.pins f x r v fits good seen
  have used := present.mpr ⟨_,Log.mem_of_lookup zero,family_key ..⟩
  obtain ⟨m,e,w,u,a,eq,prev,hit,first,pre,stored⟩ := walk.first used
  subst l
  obtain ⟨_,j,mem,earlier⟩ := child_source f d x r v n good seen (block_of hit)
  have old : index m (Entry.parent f d x r) < m.length :=
    present.mpr ⟨j,mem,by rw [earlier,family_key]⟩
  have small : m.length < 2^128 := by simp only [List.length_append] at fits; omega
  have last : (m ++ [e] ++ w) = m ++ ([e] ++ w) := List.append_assoc ..
  obtain ⟨p,prior,_⟩ := prev.reserved f x r v (t := [e] ++ w) small
    (last ▸ good) (last ▸ seen) old
  have pos : branch f d x r (m ++ [e] ++ w) = stamp r (index m (Entry.parent f d x r)) := by
    rw [last,branch,stable_index old]
  rw [pos] at pins
  obtain ⟨t,rfl⟩ := pre
  rw [Log.lookup_append,prior] at pins
  have same : p = points f d x r := Option.some.inj pins
  subst p
  have fresh := prev.free_trial (stamp r (index m (Entry.parent f d x r)))
    (pin (points f d x r) v) first
  have depth := (entry_paths seen).2.depth (Prod.mk.inj (block_of hit)).1 good
  obtain ⟨y,read,update⟩ := stored _ (plan.entry depth.le
    (trial_rule (c := a) f d x r v n good seen hit first prior fresh))
  let tape := Entry.table (Raw.history (Online.raw (u ++ t)))
  dsimp only
  rw [pos]
  refine ⟨_,read.trans (congrArg some (read_trial (prev.group first 4) y tape).1.symm),?_⟩
  intro i recorded
  let k := key (Entry.child f d x r v n) i.val
  change Log.lookup (m ++ [e] ++ w) k = some (f k) at recorded
  rw [← walk.projection,mapped] at recorded
  change _ = f k
  have same := update k (family_key ..)
  change c k = install (tagEquiv _) a _ y k at same
  change install (tagEquiv _) a _ y k (tape k) = _
  rw [← same]
  unfold tape Entry.table
  rw [← Raw.same]
  cases hit : Log.lookup (Online.raw (u ++ t)) k <;> simp [hit] at recorded ⊢
  exact recorded

end Ironwood.Boundary.Simulator
