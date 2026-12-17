module
public import Ironwood.Outer.Stage
public import Ironwood.Outer.Honest
public import Ironwood.Outer.Soundness
import Mathlib.Tactic.Linarith

/-! Stage composition. Entry buys a single allowance for ambiguous pins.
Each round consumes a separate set of keys. The exit has no oracle charge. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding Finset
open scoped Classical BigOperators

variable {F I D : Type} [Field F] {s : Shape} (O : D → Type)
  [Fintype I] [Fintype F] (v : View F I s.m s.depth) (b : Budget s v)

open EntryPoint

section Soundness
variable [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

theorem initialPin_sound : Accounted (initialPin O v b.bad) (Log.weightedCount entryFee) := by
  refine pin_sound O b.bad (.input v.valid (Table F s.m s.depth)) (creditAt v) id (retain O v b.bad) b.entry ?_ ?_
  · intro l x w
    simp only
    split <;> simp
  intro l x p w hit good
  simp only [creditAt]
  split
  · rename_i h
    obtain ⟨t,rfl,valid,answers⟩ := h
    have keep : retain O v b.bad l x p.values t = some t :=
      ite_eq_left ⟨p.points,hit,good,valid.2,answers⟩
    simp only [Option.bind_some,keep]
    exact le_of_eq (ite_eq_left (show ∃ u, some t = some u ∧ v.valid x u from ⟨t,rfl,valid⟩)).symm
  · split <;> simp

theorem enter_sound : Accounted (enter O v b.bad) (Log.weightedCount entryFee) := by
  have moves := (initialPin_sound O v b).compose (attach_sound v O b.bad)
  simp only [add_zero] at moves
  exact moves.repack (fun _ _ _ => le_rfl)

/-- Discharge the allowance even on ambiguous entry points. -/
theorem exit_sound :
    Accounted (leave O v b.bad) (fun _ => 0) := by
  apply Accounted.ofNonincrease
  intro l x m y run w
  change some x = some y at run
  cases run
  have back : w.bind ((leave O v b.bad).extract l x m) = w := by cases w <;> rfl
  rw [back]
  change State F s 0 at x
  have := best_le v x
  simp only [guarded,pinnedBoundary]
  split_ifs <;> linarith

def foldFee (n : ℕ) (k : Key F s D) : ℝ :=
  match level k with
  | some j => if j < n then 1 / q F else 0
  | none => 0

theorem rounds_sound (n : ℕ) :
    Accounted (rounds O v b.bad n) (Log.weightedCount (foldFee n)) := by
  induction n with
  | zero =>
    have zero : (foldFee 0 : Key F s D → ℝ) = fun _ => 0 := by
      funext k
      unfold foldFee
      cases level k <;> simp
    rw [zero,rounds]
    simpa [Wire.Rounds,Log.weightedCount] using exit_sound O v b
  | succ n ih =>
    rw [rounds]
    convert! (step_sound O v b n).composeRates ih using 1
    apply congrArg Log.weightedCount
    funext k
    unfold foldFee fee
    cases level k with
    | none => simp
    | some j =>
      simp only [Option.some.injEq]
      split_ifs <;> first | omega | simp

def price (k : Key F s D) := entryFee k + foldFee s.depth k

omit [Field F] in
/-- Every stage key costs exactly one unit, regardless of depth.
The path witness rules out a query claiming an impossible dimension. -/
theorem price_eq (k : Key F s D) :
    price k = match k with
      | .outside _ => 0
      | _ => 1 / q F := by
  cases k with
  | entry | outside => simp [price,entryFee,foldFee,level]
  | @probes n x _ | @close n x _ _ _ _ =>
    have h : n < s.depth := x.path.remaining
    simp [price,entryFee,foldFee,level,h]

theorem stage_sound : Accounted (reduceStage O v b.bad) (Log.weightedCount price) :=
  (enter_sound O v b).composeRates (rounds_sound O v b s.depth)

end Soundness

section Honesty
variable (bad : Pins F s → Prop) (t : Table F s.m s.depth)

theorem enter_honest :
    Preserves (enter O v bad) (fun x h => (v.valid x h ∧ h = t) ∧ x.quadratic = 0)
      (Wire.valid v t) := by
  rintro l x h m u ⟨valid,lin⟩ run
  obtain ⟨hv,rfl⟩ := valid
  cases hit : l.lookup .entry with
  | none => simp [enter,Reduction.repack,Reduction.compose,initialPin,pin,Algo.replay_bind,
      Algo.replay,hit] at run
  | some p =>
    simp [enter,Reduction.repack,Reduction.compose,initialPin,pin,EntryPoint.attach,
      Algo.replay_bind,Algo.replay,hit,Equiv.prodPUnit] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨start (s := s) x p (fun i => eval (p i) h),?_,
      ⟨⟨hv,fun _ => rfl⟩,rfl,fun ok => ⟨ok,hv.1,fun _ => rfl,fun i => Fin.elim0 i⟩⟩,lin⟩
    simp [enter,Reduction.repack,Reduction.compose,initialPin,pin,EntryPoint.attach,
      Algo.replay_bind,Algo.replay,hit,Equiv.prodPUnit]
    rfl

theorem rounds_honest (n : ℕ) :
    Preserves (rounds O v bad n) (Wire.valid v t) (Wire.valid v t) := by
  induction n with
  | zero =>
    intro l x u m z h run
    change some ((),u) = some (m,z) at run
    cases run
    exact ⟨x,rfl,h⟩
  | succ n ih =>
    exact (step_honest O v bad t n).compose ih

theorem stage_honest :
    Preserves (reduceStage O v bad) (fun x h => (v.valid x h ∧ h = t) ∧ x.quadratic = 0)
      (Wire.valid v t) :=
  (enter_honest O v bad t).compose (rounds_honest O v bad t s.depth)

end Honesty
end Ironwood.Outer
