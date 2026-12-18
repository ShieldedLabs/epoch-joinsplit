module
public import Ironwood.Inner.Certificate
public import Drift.Oracle.Proofs.Allowance
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ideal nonce trials. A label can distinguish histories, masked encodings
and nonces even when their logical query is identical. The history component
is opaque and unrestricted. The answer is an independent work tag and either
an admissible draw or one of the excluded points. -/
@[expose] public section
noncomputable section
namespace Ironwood.Inner.Attempts
open Drift Coding Finset
open scoped Classical BigOperators

abbrev Label := List UInt64 × UInt64

structure Schedule (Q : Type) where
  bits : Q → ℕ
  excluded : Q → ℕ

variable {Q X Y M U V : Type} {O : Q → Type} (s : Schedule Q)

abbrev Trial (A : Type) (b d : ℕ) := Fin (2^b) × (A ⊕ Fin d)
abbrev Answer (O : Q → Type) (k : Q × Label) := Trial (O k.1) (s.bits k.1) (s.excluded k.1)

instance {A : Type} [Nonempty A] {b d : ℕ} : Nonempty (Trial A b d) :=
  ⟨⟨0,by positivity⟩,.inl (Classical.arbitrary A)⟩

def decode {A : Type} {b d : ℕ} (a : Trial A b d) : Option A :=
  if a.1.val = 0 then a.2.elim some (fun _ => none) else none

def legal (q : Q) (l : Label) : Bool :=
  if s.bits q = 0 then l.2 == 0 else l.2 != 0xffffffffffffffff

/-- The verifier consumes exactly one label for each logical query. -/
def check : Algo O X → List Label → Algo (Answer s O) (Option X)
  | .done x,[] => .done (some x)
  | .done _,_::_ => .done none
  | .query ..,[] => .done none
  | .query q next,l::ls =>
    if legal s q l then
      .query (q,l) fun a => match decode a with
        | none => .done none
        | some u => check (next u) ls
    else .done none

def search (O : Q → Type) (q : Q) : List Label → Algo (Answer s O) (Option (Label × O q))
  | [] => .done none
  | l::ls =>
    if legal s q l then
      .query (q,l) fun a => match decode a with
        | none => search O q ls
        | some u => .done (some (l,u))
    else search O q ls

/-- A bounded prover can report exhaustion. Revisiting a query with the same
ordered candidates reads the same first successful nonce. -/
def grind (tries : Q → List Label) : Algo O X → Algo (Answer s O) (Option (List Label × X))
  | .done x => .done (some ([],x))
  | .query q next => (search s O q (tries q)).bind fun
    | none => .done none
    | some (l,u) => (grind tries (next u)).bind fun r =>
      .done (r.map fun (ls,x) => (l::ls,x))

def lifted (T : Y → V → Prop) (y : Option Y) (v : V) := ∃ z, y = some z ∧ T z v

variable {P : X → U → Prop} {T : Y → V → Prop}
  (a : Reduction (O := O) (.input P U) (.input T V) M) (back : V → U)

def protocol (tries : Q → List Label) :
    Reduction (O := Answer s O) (.input P U) (.input (lifted T) (Option V))
      (Option (M × List Label)) where
  reduce x proof := match proof with
    | none => .done none
    | some (m,ls) => check s (a.reduce x m) ls
  prove x u := (grind s tries (a.prove x u)).bind fun
    | none => .done (none,none)
    | some (_,(m,v)) => (grind s tries (a.reduce x m)).bind fun
      | none => .done (none,none)
      | some (ls,_) => .done (some (m,ls),some v)
  extract _ _ _ v := some (back v)

def exceptional {A : Type} {b d : ℕ} (p : A → Prop) (t : Trial A b d) :=
  ∃ u, decode t = some u ∧ p u

def fraction (n b d : ℕ) : ℝ := n / ((2:ℝ)^b * (n+d))

theorem trial_mean {A : Type} [Fintype A] [Nonempty A] (b d : ℕ) (p : A → Prop) :
    chance (exceptional (b := b) (d := d) p) =
      chance p * fraction (Fintype.card A) b d := by
  let z : Fin (2^b) := ⟨0,by positivity⟩
  have card : #{t : Trial A b d | exceptional p t} = #{u | p u} := by
    symm
    refine card_bij (fun u _ => (z,Sum.inl u)) ?_ ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _,u,by simp [decode,z],(mem_filter.mp hu).2⟩
    · intro i _ j _ e
      exact Sum.inl.inj (congrArg Prod.snd e)
    · rintro ⟨t,h⟩ ht
      obtain ⟨u,e,good⟩ := (mem_filter.mp ht).2
      by_cases g : t.val = 0
      · have eq : t = z := Fin.ext g
        subst t
        cases h <;> simp [decode,z] at e
        subst u
        exact ⟨_,mem_filter.mpr ⟨mem_univ _,good⟩,rfl⟩
      · simp [decode,g] at e
  rw [chance_eq,chance_eq,card]
  simp only [Trial,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,fraction]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

theorem exhausted {A : Type} [Fintype A] [Nonempty A] (b d k : ℕ) :
    chance (fun f : Fin k → Trial A b d => ∀ i, decode (f i) = none) =
      (1 - fraction (Fintype.card A) b d)^k := by
  rw [independent (fun t : Trial A b d => decode t = none)]
  congr 1
  have h := trial_mean (A := A) b d (fun _ => True)
  have e : chance (fun t : Trial A b d => decode t = none) +
      chance (exceptional (A := A) (b := b) (d := d) (fun _ => True)) = 1 := by
    unfold chance
    rw [← expect_add_distrib]
    refine (expect_congr rfl (g := fun _ => (1 : ℝ)) ?_).trans (expect_const univ_nonempty _)
    intro i _
    cases hi : decode i <;> simp [exceptional,hi]
  rw [h,show chance (fun _ : A => True) = 1 by simp [chance],one_mul] at e
  exact eq_sub_of_add_eq e

variable [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)]

def rate (O : Q → Type) [∀ q, Fintype (O q)] (price : Q → ℝ) (k : Q × Label) :=
  price k.1 * fraction (Fintype.card (O k.1)) (s.bits k.1) (s.excluded k.1)

omit [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)] in
private theorem safe (bad : ∀ q, O q → Prop) (l : Log (Answer s O))
    (ok : ∀ e ∈ l, ¬ exceptional (bad e.input.1) e.output) (p : Algo O X)
    (ls : List Label) (y : X) (run : (check s p ls).replay l = some (some y)) :
    PathOK bad p y := by
  induction p generalizing ls with
  | done x => cases ls <;> simp_all [check,Algo.replay,PathOK]
  | query q next ih =>
    cases ls with
    | nil => simp [check,Algo.replay] at run
    | cons j js =>
      simp only [check] at run
      split at run
      · rw [Algo.replay,Option.bind_eq_some_iff] at run
        obtain ⟨t,hit,h⟩ := run
        cases he : decode t with
        | none => simp [he,Algo.replay] at h
        | some u =>
          simp only [he] at h
          exact ⟨u,fun b => ok _ (Log.mem_of_lookup hit) ⟨u,he,b⟩,ih u js h⟩
      · simp [Algo.replay] at run

theorem losses (tries : Q → List Label) (price : Q → ℝ) (cert : Certified a back price) :
    ∃ d : Loss (Answer s O) (rate s O price),
      ∀ l, Covers (protocol s a back tries) l (d.account.value l) := by
  obtain ⟨bad,avg,preserve⟩ := cert
  let loss (e : Entry (Answer s O)) : ℝ :=
    if exceptional (bad e.input.1) e.output then 1 else 0
  let phi := fun l : Log (Answer s O) => (l.map loss).sum
  have pos (e) : 0 ≤ loss e := by unfold loss; split <;> simp
  have avgLoss (k) : (𝔼 t : Answer s O k, loss ⟨k,t⟩) ≤ rate s O price k := by
    change chance (exceptional (b := s.bits k.1) (d := s.excluded k.1) (bad k.1)) ≤ _
    rw [trial_mean]
    exact mul_le_mul_of_nonneg_right (avg k.1) (by unfold fraction; positivity)
  let d : Loss (Answer s O) (rate s O price) := ⟨loss,pos,avgLoss⟩
  refine ⟨d,?_⟩
  · intro l x m y h w
    have nn : 0 ≤ phi l := d.account.nonneg l
    change _ - _ ≤ phi l
    have gain (v) (yes : lifted T y v) (no : ¬ P x (back v)) : 1 ≤ phi l := by
      obtain ⟨z,rfl,hz⟩ := yes
      by_cases ok : ∀ e ∈ l, ¬ exceptional (bad e.input.1) e.output
      · cases m with
        | none => simp [protocol,Algo.replay] at h
        | some pair =>
          exact (no (preserve x pair.1 z (safe s bad l ok (a.reduce x pair.1) pair.2 z h) v hz)).elim
      push Not at ok
      obtain ⟨e,mem,ev⟩ := ok
      have le : loss e ≤ phi l := d.single mem
      simpa [loss,ev] using le
    cases w with
    | none => simpa [Boundary.input] using nn
    | some v => simp [Boundary.input,protocol]; split_ifs <;> grind

theorem accounted (tries : Q → List Label) (price : Q → ℝ) (cert : Certified a back price) :
    Accounted (protocol s a back tries) (Log.weightedCount (rate s O price)) := by
  obtain ⟨d,h⟩ := losses s a back tries price cert
  exact ⟨d.account,h⟩

theorem sound (tries : Q → List Label) (price : Q → ℝ) (cert : Certified a back price) :
    Sound (protocol s a back tries) (Log.weightedCount (rate s O price)) :=
  (accounted s a back tries price cert).weighted

end Ironwood.Inner.Attempts
