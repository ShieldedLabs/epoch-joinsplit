import Privacy.Direct

/-! At a stage boundary the sender discards readings already determined
by the new openings. A pair differing only in the low bit gives one
constraint now and one after folding. Removing that bit renumbers
addresses for the next step. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete Fold Finset
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Carry

def side (xs : Finset ℕ) (b : ℕ) :=
  xs.preimage (fun x => 2*x+b) (by intro a _ c _ e; dsimp at e; omega)

def reps (xs : Finset ℕ) := side xs 0 ∪ side xs 1
def pairs (xs : Finset ℕ) := side xs 0 ∩ side xs 1

theorem step (xs : Finset ℕ) : (reps xs).card + (pairs xs).card = xs.card := by
  rw [reps,pairs,card_union_add_card_inter]
  unfold side
  erw [Finset.card_preimage,Finset.card_preimage]
  have ev (x : ℕ) : x ∈ Set.range (fun x : ℕ => 2*x+0) ↔ x%2 = 0 := by
    simp only [Set.mem_range]; constructor
    · rintro ⟨a,rfl⟩; omega
    · intro h; exact ⟨x/2,by omega⟩
  have od (x : ℕ) : x ∈ Set.range (fun x : ℕ => 2*x+1) ↔ ¬ x%2 = 0 := by
    simp only [Set.mem_range]; constructor
    · rintro ⟨a,rfl⟩; omega
    · intro h; exact ⟨x/2,by omega⟩
  simp only [ev,od]
  exact card_filter_add_card_filter_not _

def live (xs : Finset ℕ) : ℕ → Finset ℕ
  | 0 => xs
  | k+1 => pairs (live xs k)

theorem total (xs : Finset ℕ) (k : ℕ) :
    (∑ i ∈ range k, (reps (live xs i)).card) + (live xs k).card = xs.card := by
  induction k with
  | zero => simp [live]
  | succ k ih => rw [sum_range_succ,add_assoc,live,step,ih]

end Carry

structure Incoming (s : Outer.Schedule) where
  sample : Fin s.queries ↪ s.Position
  omitted : Finset (Fin s.queries)

def Incoming.active {s : Outer.Schedule} (a : Incoming s) :=
  a.omittedᶜ.map (a.sample.trans ⟨Fin.val,Fin.val_injective⟩)

structure Pattern where
  first : Incoming S₁
  second : Incoming S₂

namespace Pattern
variable (a : Pattern)

def old₁ : Fin S₁.queries ↪ Index :=
  ⟨fun q => .inl (.inl (q,0)),by intro x y; simp⟩

def old₂ : Fin S₂.queries ↪ Index :=
  ⟨fun q => .inr (.inl (.inl (q,0))),by intro x y; simp⟩

def keep := (a.first.omitted.map old₁ ∪ a.second.omitted.map old₂)ᶜ

private theorem left (q) : old₁ q = .inl (.inl (q,0)) := rfl
private theorem right (q) : old₂ q = .inr (.inl (.inl (q,0))) := rfl

open Offline

def CoveredLinks (p : Plan) : Prop :=
    (∀ q ∈ a.first.omitted,
      Covered p.first p.second (Ironwood.Outer.Link.splitColumn F 4 12) q) ∧
    (∀ q ∈ a.second.omitted,
      Covered p.second p.third (Ironwood.Outer.Link.splitColumn F 5 7) q)

theorem links {p : Plan} (h : a.CoveredLinks p) : Links p a.keep := by
  obtain ⟨one,two⟩ := h
  constructor
  · intro j h
    simp [keep,left,right] at h
    obtain ⟨q,hq,rfl⟩ := h
    exact ⟨q,rfl,one q hq⟩
  · intro j h
    simp [keep,left,right] at h
    obtain ⟨q,hq,rfl⟩ := h
    exact ⟨q,rfl,two q hq⟩
  · intro j; simp [keep,left,right]

theorem kept : Fintype.card ↥a.keep = 2153 + a.first.active.card + a.second.active.card := by
  have dis : Disjoint (a.first.omitted.map old₁) (a.second.omitted.map old₂) := by
    simp [Finset.disjoint_left,old₁,old₂]
  have f : a.first.omitted.card ≤ 56 := card_le_univ _
  have s : a.second.omitted.card ≤ 38 := card_le_univ _
  erw [Fintype.card_coe]
  simp only [keep,card_compl,wire_size,card_union_of_disjoint dis,
    card_map,Incoming.active,Fintype.card_fin]
  change 2247 - _ = 2153 + (56 - _) + (38 - _)
  omega

def remaining (i : Fin 13) : Finset ℕ :=
  if i.val < 4 then ∅
  else if i.val < 8 then Carry.reps (Carry.live a.first.active (i.val-4))
  else Carry.reps (Carry.live a.second.active (i.val-8))

def carried (i : Fin 13) := (a.remaining i).card

def Closed : Prop :=
  Carry.live a.first.active 4 = ∅ ∧ Carry.live a.second.active 5 = ∅

theorem total (h : a.Closed) : ∑ i, a.carried i = a.first.active.card + a.second.active.card := by
  have x := Carry.total a.first.active 4
  have y := Carry.total a.second.active 5
  rw [h.1,card_empty,add_zero] at x
  rw [h.2,card_empty,add_zero] at y
  rw [← x,← y]
  simp [Fin.sum_univ_succ,carried,remaining,sum_range_succ,add_assoc]

private def fixed (i : Fin 13) :=
  (recovery i).width * (stage i).queries +
    Fintype.card (Block.Reserved i) * extra i + (recovery i).forms

private theorem fixed_count : ∑ i, fixed i = 2151 := by
  decide +kernel

theorem count {n} (blocks : ∀ i, Block n i) (h : a.Closed)
    (shape : ∀ i, (blocks i).positions.carried = a.carried i) :
    128 + ∑ i, (Fintype.card (blocks i).Index + (recovery i).forms) =
      Fintype.card ↥a.keep + 126 := by
  have each (i) : Fintype.card (blocks i).Index + (recovery i).forms = fixed i + a.carried i := by
    simp only [Block.Index,Lanes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,shape,fixed]
    omega
  simp_rw [each]
  rw [sum_add_distrib,fixed_count,a.total h,a.kept]
  omega

end Pattern
end Ironwood.Privacy.RS.Query
