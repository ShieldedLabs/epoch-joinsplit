import Proofs.Curve.Group
import Mathlib.Tactic.Eval

/-! Verify a scalar multiple on the Pallas curve using supplied inverses and
affine checkpoints. Advice is reduced to literal naturals before checking. -/
namespace RecoveryJoinSplit.PallasGroup.OrderTrace
open PallasGroup
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩

private def numerator (x y u v : Base) : Base := if x = u then baseFromNat 3*x*x else v-y
private def denominator (x y u : Base) : Base := if x = u then baseFromNat 2*y else u-x

private def inverse (d : Base) : Base := baseFromNat (Nat.powMod d.val (baseModulus-2) baseModulus)

private def checkedAdd (a b : Point) (inv : Base) : Option Point :=
  match a,b with
  | .identity,q | q,.identity => some q
  | .affine x y,.affine u v =>
    if x = u && y+v = baseFromNat 0 then some .identity else
    let d := denominator x y u
    if d*inv = baseFromNat 1 then
      let s := numerator x y u v * inv
      let xx := s*s-x-u
      some (.affine xx (s*(x-xx)-y))
    else none

private theorem checkedAdd_sound {a b c : Point} {inv : Base}
    (h : checkedAdd a b inv = some c) : a.add b = c := by
  cases a with
  | identity => exact Option.some.inj h
  | affine x y =>
    cases b with
    | identity => exact Option.some.inj h
    | affine u v =>
      let out := fun (s : Base) =>
        let xx := s*s-x-u
        Point.affine xx (s*(x-xx)-y)
      let vertical := decide (x = u) && decide (y+v = baseFromNat 0)
      let d := denominator x y u
      let num := numerator x y u v
      change (if vertical then some .identity else if d*inv = baseFromNat 1 then
        some (out (num*inv)) else none) = some c at h
      change (if vertical then Point.identity else out (if x = u then
        baseFromNat 3*x*x*inverse (baseFromNat 2*y) else (v-y)*inverse (u-x))) = c
      by_cases hv : vertical = true
      · simpa [hv] using Option.some.inj (by simpa only [hv,ite_true] using h)
      rw [ite_eq_right hv] at h ⊢
      split at h
      · rename_i hi
        have hi' : (d : F)*(inv : F) = 1 := hi
        have unique : inv = inverse d := by
          change (inv : F) = powInv (d : F)
          exact (@eq_inv_of_mul_eq_one_right F _ (d : F) (inv : F) hi').trans (powInv_eq _).symm
        have hs : (if x = u then baseFromNat 3*x*x*inverse (baseFromNat 2*y)
                     else (v-y)*inverse (u-x)) = num * inv := by
          rw [unique]
          by_cases hx : x = u <;> simp [num,numerator,d,denominator,hx]
        rw [hs]
        exact Option.some.inj h
      · contradiction

def base : Point := .affine (baseFromNat (baseModulus-1)) (baseFromNat 2)
private def coordinate : Point → Nat × Nat
  | .identity => (0,0)
  | .affine x y => (x.val,y.val)
private def readPoint (pair : Nat × Nat) : Point :=
  if pair = (0,0) then .identity else .affine (baseFromNat pair.1) (baseFromNat pair.2)

private def advice (a b : Point) : Nat :=
  match a,b with
  | .affine x y,.affine u _ => Nat.powMod (denominator x y u).val (baseModulus-2) baseModulus
  | _,_ => 0

abbrev Entry := (Nat × Nat) × Nat × Nat
def generate (k : Nat) : Array Entry := Id.run do
  let mut acc := Point.identity
  let mut entries := #[]
  for i in [:255] do
    let doubled := acc.add acc
    entries := entries.push (coordinate acc, advice acc acc, advice doubled base)
    acc := if k.testBit (254-i) then doubled.add base else doubled
  return entries.push (coordinate acc,0,0)

def generator : G := lift base (by change (baseFromNat 2)*(baseFromNat 2) = _; decide)

theorem generator_ne_zero : generator ≠ 0 := by intro h; cases h

def acc (table : Array Entry) (i : Nat) := readPoint table[i]!.1

def step (table : Array Entry) (k i : Nat) := do
  let entry := table[i]!
  let a ← checkedAdd (acc table i) (acc table i) (baseFromNat entry.2.1)
  if k.testBit (254-i) then checkedAdd a base (baseFromNat entry.2.2) else some a

section
variable (table : Array Entry) (k : Nat)
variable (steps : ∀ j : Fin 255, step table k j.val = some (acc table (j.val+1)))
include steps

private theorem transition (i : Nat) (hi : i < 255) :
    acc table (i+1) = if k.testBit (254-i) then ((acc table i).add (acc table i)).add base
      else (acc table i).add (acc table i) := by
  have h := steps ⟨i,hi⟩
  change step table k i = some (acc table (i+1)) at h
  unfold step at h
  cases hd : checkedAdd (acc table i) (acc table i) (baseFromNat (table[i]!.2.1)) with
  | none => simp [hd] at h
  | some doubled =>
    rw [checkedAdd_sound hd]
    cases bit : k.testBit (254-i) with
    | false => simpa [hd,bit] using h.symm
    | true =>
      simp only [hd,bit,ite_true] at h
      exact (checkedAdd_sound h).symm

private theorem scalarPrefix (small : k < 2^255) (start : acc table 0 = .identity) (i : Nat) (hi : i ≤ 255) :
    acc table i = forget ((k / 2^(255-i)) • generator) := by
  induction i with
  | zero =>
    rw [Nat.sub_zero,Nat.div_eq_of_lt small,zero_nsmul]
    exact start
  | succ i ih =>
    let n := 254-i
    have hn : 255-i = n+1 := by dsimp [n]; omega
    have next : 255-(i+1) = n := by omega
    have bit : (k / 2^n) % 2 = 1 ↔ k.testBit n = true := by
      rw [Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_div_two_pow,Nat.zero_add]
    rw [transition table k steps i (by omega),ih (by omega),hn,next]
    change (if k.testBit n then _ else _) = _
    have twice := Nat.mod_add_div (k/2^n) 2
    rw [Nat.div_div_eq_div_mul,← pow_succ] at twice
    have hg : base = forget generator := (forget_lift ..).symm
    rw [hg,← forget_add,← forget_add]
    by_cases hb : k.testBit n = true
    · rw [ite_eq_left hb]
      apply congrArg forget
      rw [← add_smul,← succ_nsmul]
      congr 1
      rw [bit.mpr hb] at twice
      omega
    · rw [ite_eq_right hb]
      apply congrArg forget
      rw [← add_smul]
      congr 1
      have := mt bit.mp hb
      have := Nat.mod_lt (k/2^n) (by decide : 0 < 2)
      omega

/-- Check a supplied 255-bit double-and-add chain at the nonzero point (-1,2). -/
theorem multiple (small : k < 2^255) (start : acc table 0 = .identity) :
    acc table 255 = forget (k • generator) := by
  simpa only [Nat.sub_self,pow_zero,Nat.div_one] using
    scalarPrefix table k steps small start 255 (by decide)

end

set_option maxRecDepth 8192 in
private def checkpoints : Array Entry := eval% generate scalarModulus

set_option maxRecDepth 8192 in
private theorem endpoints : acc checkpoints 0 = .identity ∧ acc checkpoints 255 = .identity := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem allSteps : ∀ i : Fin 255, step checkpoints scalarModulus i.val =
    some (acc checkpoints (i.val+1)) := by decide

/-- The point (-1,2) is nonzero and is annihilated by the scalar modulus.
The certificate uses only the independent complete affine group law. -/
theorem exists_annihilated : ∃ p : G, p ≠ 0 ∧ scalarModulus • p = 0 := by
  refine ⟨generator,generator_ne_zero,?_⟩
  have h := multiple checkpoints scalarModulus allSteps (by decide) endpoints.1
  rw [endpoints.2] at h
  cases e : scalarModulus • generator with
  | zero => rfl
  | some x y hxy => rw [e] at h; contradiction

end RecoveryJoinSplit.PallasGroup.OrderTrace
