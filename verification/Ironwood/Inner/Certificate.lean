module
public import Ironwood.Inner.Reduction
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! Recover per-request exceptional events from DriftLab's existing one-query
soundness proofs. Such events compose and can be transported to nonce-indexed
attempts even if the adversary explores many versions of one logical query. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner
open DriftLab Finset Coding
open scoped Classical BigOperators

variable {Q X Y Z M N U V W : Type} {O : Q → Type}

/-- A path using only replies outside the indicated exceptional event.
Different occurrences may even use different answers to the same logical key. -/
def PathOK (bad : ∀ q, O q → Prop) : Algo O X → X → Prop
  | .done x,y => x = y
  | .query q next,y => ∃ a, ¬ bad q a ∧ PathOK bad (next a) y

theorem path_bind {a : Algo O X} {b : X → Algo O Y} {y : Y}
    {p r : ∀ q, O q → Prop} (h : PathOK (fun q u => p q u ∨ r q u) (a.bind b) y) :
    ∃ x, PathOK p a x ∧ PathOK r (b x) y := by
  have mono {u : Algo O Y} (g : PathOK (fun q v => p q v ∨ r q v) u y) :
      PathOK r u y := by
    induction u with
    | done => exact g
    | query q f ih =>
      obtain ⟨v,hv,ok⟩ := g
      exact ⟨v,fun e => hv (.inr e),ih v ok⟩
  induction a with
  | done x => exact ⟨x,rfl,mono h⟩
  | query q f ih =>
    obtain ⟨v,hv,ok⟩ := h
    obtain ⟨x,hx,k⟩ := ih v ok
    exact ⟨x,⟨v,fun e => hv (.inl e),hx⟩,k⟩

variable [∀ q, Fintype (O q)] {P : X → U → Prop} {T : Y → V → Prop} {R : Z → W → Prop}

def Certified (a : Reduction (O := O) (.input P U) (.input T V) M)
    (back : V → U) (rate : Q → ℝ) :=
  ∃ bad : ∀ q, O q → Prop, (∀ q, chance (bad q) ≤ rate q) ∧
    ∀ x m y, PathOK bad (a.reduce x m) y → ∀ v, T y v → P x (back v)

theorem Certified.compose {a : Reduction (O := O) (.input P U) (.input T V) M}
    {b : Reduction (O := O) (.input T V) (.input R W) N}
    {f : V → U} {g : W → V} {r s : Q → ℝ}
    (ha : Certified a f r) (hb : Certified b g s) :
    Certified (a.compose b) (f ∘ g) (fun q => r q + s q) := by
  obtain ⟨p,hp,ap⟩ := ha
  obtain ⟨t,ht,bt⟩ := hb
  refine ⟨fun q u => p q u ∨ t q u,fun q => ?_,?_⟩
  · refine le_trans ?_ (add_le_add (hp q) (ht q))
    unfold chance
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro u _
    split_ifs <;> grind
  · intro x m z h w ok
    obtain ⟨y,h₁,h₂⟩ := path_bind h
    exact ap x m.1 y h₁ _ (bt y m.2 z h₂ w ok)

theorem deterministic {a : Reduction (O := O) (.input P U) (.input T V) M} {f : V → U}
    (out : X → M → Y) (step : ∀ x m, a.reduce x m = .done (out x m))
    (ok : ∀ x m v, T (out x m) v → P x (f v)) :
    Certified a f (fun _ => 0) := by
  refine ⟨fun _ _ => False,by simp [chance],?_⟩
  intro x m y h
  rw [step,PathOK] at h
  subst y
  exact ok x m

variable [∀ q, Nonempty (O q)]

/-- A deterministic adversary submits just this request. On the reply, choose
a witness witnessing a false-to-true transition if one exists, otherwise none.
The original Sound theorem bounds precisely the probability of that event. -/
theorem oneQuery {a : Reduction (O := O) (.input P U) (.input T V) M}
    {f : V → U} {r : Q → ℝ}
    (sound : Sound a (Log.weightedCount r)) (nn : ∀ q, 0 ≤ r q)
    (key : X × M ↪ Q) (out : ∀ k, O (key k) → Y)
    (step : ∀ k : X × M, a.reduce k.1 k.2 = .query (key k) (fun u => .done (out k u)))
    (ext : ∀ l x m v, a.extract l x m v = some (f v)) : Certified a f r := by
  let gain (x : X) (y : Y) (v : V) := T y v ∧ ¬ P x (f v)
  let select (x : X) (y : Y) : Option V :=
    if h : ∃ v, gain x y v then some h.choose else none
  have val (l : Log O) (x : X) (m : M) (y : Y) :
      (Boundary.input (O := O) T V).potential l y (select x y) -
        (Boundary.input (O := O) P U).potential l x ((select x y).bind (a.extract l x m)) =
        if ∃ v, gain x y v then 1 else 0 := by
    by_cases h : ∃ v, gain x y v
    · have e := h.choose_spec
      simp [Boundary.input,select,h,ext,e.1,e.2]
    · simp [Boundary.input,select,h]
  let event (k : X × M) (u : O (key k)) := ∃ v, gain k.1 (out k u) v
  let bad (q : Q) (u : O q) := ∃ (k : X × M) (e : key k = q), event k (e.symm ▸ u)
  have atKey (k : X × M) : bad (key k) = event k := by
    funext u
    apply propext
    constructor
    · rintro ⟨j,e,h⟩
      obtain rfl := key.injective e
      exact h
    · exact fun h => ⟨k,rfl,h⟩
  refine ⟨bad,?_,?_⟩
  · intro q
    by_cases hit : ∃ k, key k = q
    · obtain ⟨k,rfl⟩ := hit
      rw [atKey]
      have h := sound (.done k) (fun _ x _ y => select x y)
      simp only [Reduction.drift,Reduction.run,Algo.bind,step,Algo.expect,Log.lookup,
        List.findSome?_nil,List.nil_append,val,Log.weightedCount,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,expect_const univ_nonempty] at h
      exact h
    · have e (u) : ¬ bad q u := fun ⟨j,h,_⟩ => hit ⟨j,h⟩
      simpa [chance,e] using nn q
  · intro x m y h v ok
    rw [step (x,m),PathOK,atKey] at h
    obtain ⟨u,no,eq⟩ := h
    rw [PathOK] at eq
    subst y
    exact of_not_not fun e => no ⟨v,ok,e⟩

end Ironwood.Inner
