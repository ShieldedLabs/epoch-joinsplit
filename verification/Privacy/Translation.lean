import Privacy.Crossing

/-! Preserve some independent coordinates and translate the rest by
any function of the untouched coins. The shift can depend on every
preserved coordinate. There is no conditioning on successful release. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Drift.Probability Crossing
open scoped Classical

variable {n p q : ℕ} (labels : Fin (p+q) ↪ Fin n)

/-- Zero exactly the q selected weights. -/
def eraseWeights (x : Input n) : Input n :=
  fun j => if ∃ i : Fin q, labels (Fin.natAdd p i) = j then 0 else x j

def translate (offset : Input n → Input q) (x : Input n) : Input (p+q) :=
  fun j => x (labels j) + Sum.elim (fun _ : Fin p => 0)
    (offset (eraseWeights labels x)) (finSumFinEquiv.symm j)

theorem uniform (offset : Input n → Input q) (P : Input (p+q) → Prop) :
    (Draw.uniform (Input n)).prob (fun x => P (translate labels offset x)) =
    (Draw.uniform (Input (p+q))).prob P := by
  let swap := fun z : Input n × Input (p+q) =>
    (Function.extend labels z.2 z.1, translate labels offset z.1)
  have inj : Function.Injective swap := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨left,right⟩ := Prod.mk.inj h
    have other (t) (ht : t ∉ Set.range labels) : x t = y t := by
      simpa only [Function.extend_apply' _ _ _ ht] using congrFun left t
    have erased : eraseWeights labels x = eraseWeights labels y := by
      funext t
      by_cases gone : ∃ i : Fin q, labels (Fin.natAdd p i) = t
      · simp only [eraseWeights,gone,ite_true]
      simp only [eraseWeights,gone,ite_false]
      by_cases ht : t ∈ Set.range labels
      · obtain ⟨i,rfl⟩ := ht
        obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
        cases i with
        | inl j => simpa [translate] using congrFun right (Fin.castAdd q j)
        | inr j => exact (gone ⟨j,rfl⟩).elim
      exact other t ht
    apply Prod.ext
    · funext t
      by_cases ht : t ∈ Set.range labels
      · obtain ⟨i,rfl⟩ := ht
        simpa only [translate,erased,add_left_inj] using congrFun right i
      exact other t ht
    · funext i
      simpa only [labels.injective.extend_apply] using congrFun left (labels i)
  let e := Equiv.ofBijective swap ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj,rfl⟩)
  let d := Draw.uniform (Input n × Input (p+q))
  calc
    _ = d.prob (fun z => P (translate labels offset z.1)) :=
      (Draw.mean_uniform_fst (fun x => if P (translate labels offset x) then 1 else 0)).symm
    _ = d.prob (fun z => P z.2) :=
      (Tape.permutation e (fun z => if P z.2 then 1 else 0)).symm
    _ = _ := Draw.prob_uniform_snd P

end Ironwood.Privacy.RS.Query
