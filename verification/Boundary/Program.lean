import Ironwood.Online.Log

/-! Queries to local oracles are ordinary calls on the same Drift log.
The verifier can stop early. Missing answers never count as rejection
or success in the replay lemmas. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab Outer.Family
open scoped Classical
variable {Q A B : Type} {O : Q → Type}

structure Check (O : Q → Type) (A : Type) where
  run : Algo O (Option A)

namespace Check

def bind (x : Check O A) (f : A → Check O B) : Check O B :=
  -- A failed check stops here. Only success can ask the next question.
  ⟨x.run.bind fun a => match a with
    | none => .done none
    | some y => (f y).run⟩

instance : Monad (Check O) where
  pure a := ⟨.done (some a)⟩
  bind := bind
  map f x := bind x (fun a => ⟨.done (some (f a))⟩)

def require (p : Prop) [Decidable p] : Check O Unit :=
  -- A successful guard returns () because only the decision matters.
  ⟨.done (if p then some () else none)⟩

def need (a : Option A) : Check O A := ⟨.done a⟩

def useAlgo (p : Algo O A) : Check O A := ⟨p.bind fun a => .done (some a)⟩

def ask (i : Q) : Check O (O i) := useAlgo (.query i .done)

variable [DecidableEq Q]
def Pass (l : Log O) (p : Check O A) (a : A) := p.run.replay l = some (some a)

variable (l : Log O)
@[simp] theorem pass_bind (x : Check O A) (f : A → Check O B) (y : B) :
    Pass l (x >>= f) y ↔ ∃ a, Pass l x a ∧ Pass l (f a) y := by
  change Pass l (bind x f) y ↔ _
  simp only [Pass,bind,Algo.replay_bind]
  cases x.run.replay l with
  | none => simp
  | some a => cases a <;> simp [Algo.replay]

@[simp] theorem pass_pure (a b : A) : Pass l (pure a) b ↔ a = b := by
  change some (some a) = some (some b) ↔ _
  simp

@[simp] theorem pass_need (a : Option A) (b : A) : Pass l (need a) b ↔ a = some b :=
  by simp [Pass,need,Algo.replay]

@[simp] theorem pass_require (p : Prop) [Decidable p] (a : Unit) : Pass l (require p) a ↔ p := by
  cases a
  simp [Pass,require,Algo.replay]

@[simp] theorem pass_use (p : Algo O A) (a : A) :
    Pass l (useAlgo p) a ↔ p.replay l = some a := by
  simp only [Pass,useAlgo,Algo.replay_bind]
  cases p.replay l <;> simp [Algo.replay]

@[simp] theorem pass_ask (i : Q) (a : O i) : Pass l (ask i) a ↔ l.lookup i = some a := by
  simp [ask,Algo.replay]

end Check

open Check

def scope (c : Online.Context) {A : Type} : Algo (Online.Reply c) A → Algo Online.Oracle A
  | .done a => .done a
  | .query k f => .query ⟨c,k⟩ (fun a => scope c (f a))

def atKey (c : Online.Context) (p : Check (Online.Reply c) A) : Check Online.Oracle A := ⟨scope c p.run⟩

theorem scope_replay (l : Online.Log) (c : Online.Context) (x : Algo (Online.Reply c) A) :
    (scope c x).replay l = x.replay (slice l c) := by
  induction x with
  | done => rfl
  | query k f ih =>
    simp only [scope,Algo.replay,Outer.Family.lookup,ih]

@[simp] theorem pass_key (l : Online.Log) (c : Online.Context) (p : Check (Online.Reply c) A) (a : A) :
    Pass l (atKey c p) a ↔ Pass (slice l c) p a := by
  unfold Pass atKey
  rw [scope_replay]

end Ironwood.Boundary
