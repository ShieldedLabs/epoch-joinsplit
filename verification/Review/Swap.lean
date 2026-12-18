import Review.Raw

/-! Simultaneously replace selected compression answers by fresh coins.
The selected addresses may depend on the table, provided rewriting the
answers there preserves the addresses. Charge only calls made in the
experiment with independent coins. -/
noncomputable section
namespace Review.Raw
open DriftLab FiatShamir.Blake3 Ironwood Commitment Finset
open scoped Classical BigOperators
set_option maxRecDepth 5000

structure Slots (I : Type) where
  key : Oracle → I → Key
  distinct : ∀ t, Function.Injective (key t)
  stable : ∀ t u, (∀ k, k ∉ Set.range (key t) → u k = t k) → key u = key t

namespace Slots
variable {I : Type} (s : Slots I)

def read (t : Oracle) : I → Block := fun i => t (s.key t i)

def write (t : Oracle) (z : I → Block) : Oracle :=
  fun k => if h : k ∈ Set.range (s.key t) then z h.choose else t k

theorem outside (t : Oracle) (z : I → Block) (k : Key) (h : k ∉ Set.range (s.key t)) :
    s.write t z k = t k := dite_eq_right h

theorem keys (t : Oracle) (z : I → Block) : s.key (s.write t z) = s.key t :=
  s.stable _ _ (s.outside t z)

theorem inside (t : Oracle) (z : I → Block) (i : I) : s.write t z (s.key t i) = z i := by
  have mem : s.key t i ∈ Set.range (s.key t) := ⟨i,rfl⟩
  rw [write,dite_eq_left mem,s.distinct t mem.choose_spec]

theorem written (t : Oracle) (z : I → Block) : s.read (s.write t z) = z := by
  funext i
  rw [read,keys,inside]

private theorem restore (t : Oracle) (z : I → Block) :
    s.write (s.write t z) (s.read t) = t := by
  funext k
  by_cases mem : k ∈ Set.range (s.key t)
  · obtain ⟨i,rfl⟩ := mem
    exact (congrArg (s.write (s.write t z) (s.read t)) (congrFun (s.keys t z) i).symm).trans
      (s.inside _ _ _)
  rw [outside,outside _ t z _ mem]
  rwa [keys]

private def swap : Equiv.Perm (Oracle × (I → Block)) :=
  let f := fun p : Oracle × (I → Block) => (s.write p.1 p.2,s.read p.1)
  have inv : Function.Involutive f := fun _ => Prod.ext (s.restore _ _) (s.written _ _)
  ⟨f,f,inv,inv⟩

variable [Fintype I] [DecidableEq I]

theorem exchange (f : Oracle → (I → Block) → ℝ) :
    (𝔼 t, f t (s.read t)) = 𝔼 z, 𝔼 t, f (s.write t z) z := by
  have eq := Fintype.expect_equiv s.swap
    (fun p => f (s.write p.1 p.2) p.2) (fun p => f p.1 (s.read p.1))
    (fun p => by change _ = f (s.write p.1 p.2) (s.read (s.write p.1 p.2)); rw [written])
  rw [← univ_product_univ,expect_product,expect_product,expect_comm] at eq
  dsimp only at eq
  simp only [Fintype.expect_const] at eq
  exact eq.symm

def hit (t : Oracle) (l : History) := ∃ e ∈ l, e.input ∈ Set.range (s.key t)

theorem hide (run : (I → Block) → Algo Answer Bool) :
    |(𝔼 t, if eval t (run (s.read t)) then (1:ℝ) else 0) -
     (𝔼 z, (run z).expect [] fun _ b => if b then 1 else 0)| ≤
      𝔼 z, 𝔼 t, if s.hit t (trace t (run z)) then (1:ℝ) else 0 := by
  rw [s.exchange (fun t z => if eval t (run z) then (1:ℝ) else 0)]
  simp_rw [law]
  rw [← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le_expect ?_)
  intro z _
  rw [← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le_expect ?_)
  intro t _
  by_cases h : s.hit t (trace t (run z))
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  have eq := same t (s.write t z) (run z)
    (fun e mem => s.outside t z _ (fun inside => h ⟨e,mem,inside⟩))
  rw [eq,sub_self,abs_zero,ite_eq_right h]

end Slots
end Review.Raw
