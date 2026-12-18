import Boundary.Compression.Prior

/-! Read the statement using the first key's input and only flag-16
answers strictly before that key. Even changes to other compression
answers cannot affect this policy. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift FiatShamir.Blake3 Ironwood.Commitment Composition.Adaptive
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

def keep (k : Key) : Bool := decide (k.2.2.2.2 = 16)
def absorbed (l : History) := l.filter fun e => keep e.input

variable {d : Digest} {l : History} {h : Online.Log} {c : Codec}

theorem safe_cut {t : History} (ok : Safe LaneCodec.iv (l ++ t)) : Safe LaneCodec.iv l := by
  induction t using List.reverseRecOn with
  | nil => simpa using ok
  | append_singleton t e ih =>
    rw [← List.append_assoc] at ok
    exact ih ok.split.1

theorem read_absorbed (ok : Safe LaneCodec.iv l) (n : ℕ) (cv : Digest) :
    Blocks.read Header.flags d 0 (absorbed l) n false cv =
      Blocks.read Header.flags d 0 l n false cv := by
  induction n generalizing cv with
  | zero => rfl
  | succ n ih =>
    rw [Blocks.read,Blocks.read,absorbed,ok.producer_filter]
    cases hit : producer l cv with
    | none => rfl
    | some k =>
      obtain ⟨a,b,ctr,len,tag⟩ := k
      by_cases flag : tag = 16
      · unfold absorbed keep at ih
        simp [Option.filter,keep,flag]
        simp at ih
        rw [ih]
      · change tag ≠ 16#32 at flag
        simp [Option.filter,keep,flag,guard,Header.flags]

def identify (d : Digest) (l : History) (i : ℕ) := do
  let e ← l[i]?
  Header.atKey d (absorbed (l.take i)) e.input

theorem identify_cut {m t : History} {e : Drift.Entry Answer} (ok : Safe LaneCodec.iv m) :
    identify d (m ++ [e] ++ t) m.length = Header.atKey d m e.input := by
  rw [identify,List.append_assoc,List.getElem?_append_right le_rfl,
      List.take_append_of_le_length le_rfl]
  simp [Header.atKey]
  exact congrArg (Option.map _) (read_absorbed (d := d) ok 3 e.input.1)

variable {plan : Schedule d}

theorem Walk.identify_eq (walk : Walk plan.rule l h c) (i : ℕ) :
    identify d (Online.raw h) i = identify d l i := by
  have eq : absorbed (((Online.raw h).take i).map (decode c)) =
      absorbed ((Online.raw h).take i) := by
    unfold absorbed
    rw [List.filter_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro e mem
    have flag : e.input.2.2.2.2 = 16 := of_decide_eq_true (List.mem_filter.mp mem).2
    have ne : family e.input = none := by simp [family,Prod.ext_iff,flag]
    have clear := walk.clear (k := e.input) (by simp [ne])
    simp [decode,clear]
  rw [← walk.projection,identify,identify,List.getElem?_map,← List.map_take,eq]
  cases (Online.raw h)[i]? <;> rfl

def choose (d : Digest) (layout : Security.Public → Composition.Layout) : Choose :=
  fun h s _ =>
    let x := ((identify d (Online.raw h) s.state.1.toNat).map Prod.fst).getD default
    (x,layout x)

theorem Walk.statement (walk : Walk plan.rule l h c)
    (f : Channel.Table) (x : Security.Public) (r : Verifier.Recovery.FirstCommitment) (v : Entry.Values)
    (fits : l.length < 2^128) (good : ¬Entry.Bad d l)
    (seen : Observed f x r v d l)
    (p : Online.EntryPin) (layout : Security.Public → Composition.Layout) :
    let s := branch f d x r l
    choose d layout (prior h s p) s p = (x,layout x) := by
  have all := seen (FieldStream.key (Entry.parent f d x r) 0) (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)))
  have used := present.mpr ⟨_,Log.mem_of_lookup all,family_key ..⟩
  obtain ⟨m,e,w,u,a,eq,_,hit,first,_,_⟩ := walk.first used
  subst l
  have pos := index_first (t := w) first hit
  rw [pos] at used
  have small := used.trans fits
  obtain ⟨t,cut,early⟩ := walk.early r p small used
  have ok := not_not.mp (not_or.mp good).1
  have pre := safe_cut (safe_cut ok)
  obtain ⟨cv,msg⟩ := Prod.mk.inj (block_of hit)
  have run := (Entry.spine f d x r v seen).1
  have found := (Entry.before_entry d good (run.trans (congrArg some cv.symm)) msg).1
  have id := walk.identify_eq m.length
  rw [identify_cut pre,found,cut] at id
  unfold identify at id
  rw [List.getElem?_append_left early,List.take_append_of_le_length early.le] at id
  dsimp only [branch,choose]
  rw [pos]
  simp only [stamp,Verifier.Recovery.familyStamp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  unfold identify
  unfold stamp Verifier.Recovery.familyStamp at id
  rw [id]
  rfl

end Ironwood.Boundary.Simulator
