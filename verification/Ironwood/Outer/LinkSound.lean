module
public import Ironwood.Outer.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge ambiguity at pinning, failure to recover at sampling, and a
false linear combination at mixing. All three use the same final log. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Link
open DriftLab Binary Folding EntryPoint Finset
open scoped Classical BigOperators

variable {F I K D : Type} {a b : Shape} {j : ℕ} (O : D → Type)
    [Field F] [Fintype F] [Fintype I] [Fintype K] (L : Link F I K a b j)

structure Valid : Prop where
  entry : Coding.chance L.bad ≤ 1 / q F
  unique : ∀ p, ¬L.bad p → L.next.ambiguity b.depth p = 0
  correct : Corrects L.old L.decode (L.old.cutoff + 1)
  price : Disclosure.Price (Fintype.card I) L.old.cutoff L.old.width j (q F)

/-- The old column in the sampling proof is fixed by the next pin alone.
In particular the choice function cannot inspect any sampled positions. -/
def sampleLoss (z : Context F a b) (c : Sample I j) :=
  if c.1 = 0 then Disclosure.loss L.old L.decode z.1
    ((z.2.candidate L.next).map L.layout.symm) c.2 else 0

def mixLoss (y : Opened F I a b j) (c : Mix y) : ℝ :=
  match y.prior.2.candidate L.next with
  | none => 0
  | some t => if ¬(L.batch y).exact t ∧ ((L.batch y).mix c.2).claim.holds t then 1 else 0

theorem sample_nn (z : Context F a b) (c : Sample I j) : 0 ≤ L.sampleLoss z c := by
  unfold sampleLoss
  split
  · exact Disclosure.nonneg ..
  · exact le_rfl

omit [Fintype I] in
theorem mix_nn (y : Opened F I a b j) (c : Mix y) : 0 ≤ L.mixLoss y c := by
  unfold mixLoss
  split
  · exact le_rfl
  · split <;> simp

omit [Fintype I] in
/-- The tag can only reduce the probability of a bad mix. -/
theorem mix_avg (y : Opened F I a b j) : (𝔼 c : Mix y, L.mixLoss y c) ≤ 1 / q F := by
  cases h : y.prior.2.candidate L.next with
  | none => simp [mixLoss,h]
  | some t =>
    by_cases ok : (L.batch y).exact t
    · simp [mixLoss,h,ok]
    rw [← univ_product_univ,expect_product]
    simp only [mixLoss,h,ok,not_false_eq_true,true_and,expect_const univ_nonempty]
    exact (L.batch y).false_mix t ok

abbrev Keys (F I D : Type) (a b : Shape) (j : ℕ) := Key F b (Query F I D a b j)

def sampleRate : Keys F I D a b j → ℝ
  | .outside (.positions ..) => 1 / q F
  | _ => 0

def mixRate : Keys F I D a b j → ℝ
  | .outside (.weights ..) => 1 / q F
  | _ => 0

def sampling : Entry (Oracle O F I a b j) → ℝ
  | ⟨.outside (.positions z _),c⟩ => L.sampleLoss z (reveal c)
  | _ => 0

def mixing : Entry (Oracle O F I a b j) → ℝ
  | ⟨.outside (.weights y _),c⟩ => L.mixLoss y c
  | _ => 0

variable [Nonempty (Fin j ↪ I)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
  (cert : L.Valid)
include cert

theorem pinNext_sound : Accounted (L.pinNext O) (Log.weightedCount entryFee) := by
  refine pin_sound (Result O) L.bad (L.source O) L.priorCredit L.layout (fun _ _ _ => some) cert.entry ?_ ?_
  · intro l x w
    simp only [source,pinnedBoundary]
    split
    · exact zero_le_one
    · exact best_nonneg ..
  · intro _ _ _ w _ _
    cases w <;> exact le_rfl

theorem sample_sound : Accounted (L.sample O) (Log.weightedCount sampleRate) := by
  apply Accounted.ofQuery (L.sampling O)
  · rintro ⟨k,c⟩
    cases k with
    | outside d => cases d <;> first | exact le_rfl | exact L.sample_nn _ _
    | _ => exact le_rfl
  · intro k
    cases k with
    | outside d =>
      cases d with
      | positions z i =>
        exact reveal_bound (L.sampleLoss z) (Disclosure.average L.old L.decode z.1 ((z.2.candidate L.next).map L.layout.symm)
          cert.correct le_rfl cert.price)
      | _ => simp [sampling,sampleRate]
    | _ => simp [sampling,sampleRate]
  intro l z i y run w
  change Context F a b at z
  simp only [sample,Algo.replay] at run
  obtain ⟨c,hc,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  refine ⟨_,Log.mem_of_lookup hc,?_⟩
  change Reservation I j at c
  have nn := L.sample_nn z (reveal c)
  simp only [opened,marked,sampling]
  by_cases bad : L.bad z.2.points
  · simpa only [ite_eq_left bad,sub_self] using nn
  simp only [ite_eq_right bad]
  split
  · rename_i hit
    obtain ⟨t,rfl,agrees,valid,pass⟩ := hit
    have fixed := z.2.fixed L.next (cert.unique _ bad) agrees
    have tag : c.1 = 0 := valid.2.2.1
    simp only [sampleLoss,reveal,tag,ite_true,fixed,Option.map_some]
    exact Disclosure.covers L.old L.decode z.1 _ c.2.1 pass
  · have base := best_nonneg L.old z.1
    unfold priorCredit
    split <;> linarith

theorem mix_sound : Accounted (L.mix O) (Log.weightedCount mixRate) := by
  apply Accounted.ofQuery (L.mixing O)
  · rintro ⟨k,c⟩
    cases k with
    | outside d => cases d <;> first | exact le_rfl | exact L.mix_nn _ _
    | _ => exact le_rfl
  · intro k
    cases k with
    | outside d =>
      cases d with
      | weights y i => exact L.mix_avg y
      | _ => simp [mixing,mixRate]
    | _ => simp [mixing,mixRate]
  intro l y i z run w
  change Opened F I a b j at y
  simp only [mix,Algo.replay] at run
  obtain ⟨c,hc,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  refine ⟨_,Log.mem_of_lookup hc,?_⟩
  change Mix y at c
  have nn := L.mix_nn y c
  have back : w.bind ((L.mix O).extract l y i) = w := by cases w <;> rfl
  rw [back]
  simp only [ready,marked,opened,mixing,creditAt]
  by_cases bad : L.bad y.prior.2.points
  · simpa only [ite_eq_left bad,sub_self] using nn
  simp only [ite_eq_right bad]
  split
  · rename_i hit
    obtain ⟨t,rfl,⟨holds,support⟩,answers⟩ := hit
    have agrees : y.prior.2.agrees L.next t := ⟨support,answers⟩
    have fixed := y.prior.2.fixed L.next (cert.unique _ bad) agrees
    change (L.claim y c).holds t at holds
    unfold claim at holds
    split at holds
    · rename_i ok
      by_cases exact : (L.batch y).exact t
      · have pass : L.passes y t := ⟨agrees,ok.1,(L.batch_iff y t ok.1).mp exact⟩
        simpa [pass] using nn
      · simp only [mixLoss,fixed,exact,holds,not_false_eq_true,and_self,ite_true]
        split <;> simp
    · simp [Binary.Sum.holds,Binary.Sum.value] at holds
  · split <;> linarith

theorem sound : Accounted (L.reduce O)
    (Log.weightedCount (fun k => entryFee k + (sampleRate k + mixRate k))) := by
  have last := (L.mix_sound O cert).compose (attach_sound L.next (Result O) L.bad)
  simp only [add_zero] at last
  exact (L.pinNext_sound O cert).composeRates ((L.sample_sound O cert).composeRates last)

end Ironwood.Outer.Link
