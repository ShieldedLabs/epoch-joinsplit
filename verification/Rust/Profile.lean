import Rust.Coefficient

/-! A traversal evaluates a profile against scale and terminal-weight
pairs. The two branches satisfy the same specification. The count
affects only which implementation Rust chooses. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear epoch_joinsplit.frobenius.evaluate
open Ironwood.Inner DriftLab
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

abbrev StepFn (T : Type) := core.ops.function.Fn T (UnredAcc × F128 × F128) UnredAcc

def Adds {T} (f : StepFn T) (step : T) (g : F128 → F128) : Prop :=
  ∀ (a w z : F128) (sum : UnredAcc), Represents sum z →
    f.call step (sum,a,w) ⦃ t => Represents t (z+w*g a) ⦄

def Traversal {P} (inst : Pairs P) (pairs : P) (value : (F128 → F128) → F128) : Prop :=
  ∀ {T} (f : StepFn T) step g, Adds f step g →
    ∀ init, Represents init 0 → inst.fold f pairs init step ⦃ t => Represents t (value g) ⦄

def packed (L : F128 →+ F128) (start : ℕ) (d : List F128) :=
  weighted L d.length (lookup d) (traceWeight start)

variable {s : Switch} {L : F128 →+ F128} {P : Type} (inst : Pairs P)

open Switch.contract.closure_1.Insts in
theorem tabulated {tab : LookupTable} {g : F128 → F128} (values : Evaluates tab g) :
    Adds (CoreOpsFunctionFnTupleUnredAccF128F128UnredAcc inst) tab g := by
  intro a w z sum init
  change CoreOpsFunctionFnTupleUnredAccF128F128UnredAcc.call inst tab (sum,a,w)
    ⦃ t => Represents t (z+w*g a) ⦄
  unfold CoreOpsFunctionFnTupleUnredAccF128F128UnredAcc.call
  apply spec_bind (values a)
  rintro _ rfl
  exact mac init _ _

open Switch.contract.closure.Insts Switch.contract.closure.closure.Insts in
theorem direct (valid : Valid s L) (start : Usize) (d : Slice F128)
    (fit : start.val + d.val.length ≤ 128) :
    Adds (CoreOpsFunctionFnTupleUnredAccF128F128UnredAcc inst) (s,start,d)
      (packed L start.val d.val) := by
  intro a w z sum init
  change CoreOpsFunctionFnTupleUnredAccF128F128UnredAcc.call inst (s,start,d) (sum,a,w)
    ⦃ t => Represents t (z+w*packed L start.val d.val a) ⦄
  unfold CoreOpsFunctionFnTupleUnredAccF128F128UnredAcc.call
  by_cases ha : a = 0
  · subst a
    have zero : packed L start.val d.val 0 = 0 := by simp [packed,weighted]
    simpa [F128.ZERO,nonzero,zero] using init
  by_cases hw : w = 0
  · subst w
    simpa [F128.ZERO,nonzero,ha] using init
  simp [F128.ZERO,nonzero,ha,hw]
  apply spec_bind (precompute a)
  intro mult hm
  apply spec_bind (coefficient valid start d fit (CoreOpsFunctionFnTupleF128F128 inst)
    (s,mult) (fun x => L (a*x)) (by simp) (by
      intro x
      change CoreOpsFunctionFnTupleF128F128.call inst (s,mult) x ⦃ y => y = L (a*x) ⦄
      simp only [CoreOpsFunctionFnTupleF128F128.call]
      apply spec_bind (hm x)
      rintro _ rfl
      exact valid.common _))
  rintro _ rfl
  exact mac init _ _

theorem contract (valid : Valid s L) (start : Usize) (d : Slice F128)
    (fit : start.val + d.val.length ≤ 128) (count : Usize)
    (room : count.val * d.val.length ≤ Usize.max)
    {pairs : P} {value} (input : Traversal inst pairs value) :
    Switch.contract inst s start d count pairs
      ⦃ r => r = value (packed L start.val d.val) ⦄ := by
  unfold Switch.contract
  apply spec_bind empty
  intro sum init
  step as ⟨i,hi⟩
  refine spec_bind (Pₘ := fun t =>
    Represents t (value (packed L start.val d.val))) ?_ (fun _ h => finish h)
  split
  · exact input _ _ _ (direct inst valid start d fit) sum init
  · apply spec_bind (lanes valid start d fit)
    intro tab ok
    exact input _ _ _ (tabulated inst ok) sum init

end Ironwood.Verifier.Rust.Native.SwitchBasis
