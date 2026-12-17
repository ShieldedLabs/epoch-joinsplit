module
public import Ironwood.Outer.Rename
public import Ironwood.Outer.Block
public import Ironwood.Outer.Terminal
import Mathlib.Tactic.NormNum.Pow

/-! A component sees its own queries first and all others as outside
queries. These bijections put the same four families in protocol order. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Folding
open scoped Classical

namespace Rename
variable {Q R S : Type} (O : Q → Type) (P : R → Type) (U : S → Type)

/-- Move a component past the first family without touching the rest. -/
def swap : Rename (Join O (Join P U)) (Join P (Join O U)) where
  key :=
    { toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)
      invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)
      left_inv := by rintro (i | i | i) <;> rfl
      right_inv := by rintro (i | i | i) <;> rfl }
  answer := by rintro (i | i | i) <;> exact Equiv.refl _

def right (e : Rename P U) : Rename (Join O P) (Join O U) where
  key := Equiv.sumCongr (Equiv.refl _) e.key
  answer := by
    rintro (i | i)
    · exact Equiv.refl _
    · exact e.answer i

end Rename

namespace Routes

abbrev Closed (_ : Empty) := Unit

variable {D : Type} (O : D → Type) (F : Type) (s a b : Shape) (I : Type) (j : ℕ)

def stage : Rename (Answer F s O) (Join (Answer F s Closed) O) where
  key :=
    { toFun := fun
        | .entry => .inl .entry
        | .probes x h id => .inl (.probes x h id)
        | .close x h id p r i => .inl (.close x h id p r i)
        | .outside d => .inr d
      invFun := fun
        | .inl .entry => .entry
        | .inl (.probes x h id) => .probes x h id
        | .inl (.close x h id p r i) => .close x h id p r i
        | .inl (.outside d) => d.elim
        | .inr d => .outside d
      left_inv := by intro k; cases k <;> rfl
      right_inv := by
        rintro (k | d)
        · cases k <;> first | rfl | contradiction
        · rfl }
  answer := by intro k; cases k <;> exact Equiv.refl _

def link : Rename (Link.Oracle O F I a b j) (Join (Link.Oracle Closed F I a b j) O) where
  key :=
    { toFun := fun
        | .entry => .inl .entry
        | .probes x h id => .inl (.probes x h id)
        | .close x h id p r i => .inl (.close x h id p r i)
        | .outside (.positions z i) => .inl (.outside (.positions z i))
        | .outside (.weights y i) => .inl (.outside (.weights y i))
        | .outside (.other d) => .inr d
      invFun := fun
        | .inl .entry => .entry
        | .inl (.probes x h id) => .probes x h id
        | .inl (.close x h id p r i) => .close x h id p r i
        | .inl (.outside (.positions z i)) => .outside (.positions z i)
        | .inl (.outside (.weights y i)) => .outside (.weights y i)
        | .inl (.outside (.other d)) => d.elim
        | .inr d => .outside (.other d)
      left_inv := by
        intro k
        cases k with
        | outside d => cases d <;> rfl
        | _ => rfl
      right_inv := by
        rintro (k | d)
        · cases k with
          | outside d => cases d <;> first | rfl | contradiction
          | _ => rfl
        · rfl }
  answer := by
    intro k
    cases k with
    | outside d => cases d <;> exact Equiv.refl _
    | _ => exact Equiv.refl _

variable (a b : Schedule)

abbrev A := Answer F a.shape Closed
abbrev B := Link.Oracle Closed F a.Position a.shape b.shape a.queries
abbrev C := Link.Oracle Closed F b.Position b.shape Third.shape b.queries
abbrev T := Terminal.Coins F

abbrev oracle := Join (A F a) (Join (B F a b) (Join (C F b) (Join (T F) O)))

abbrev rest₁ := Join (B F a b) (Join (C F b) (Join (T F) O))
abbrev rest₂ := Join (A F a) (Join (C F b) (Join (T F) O))
abbrev rest₃ := Join (A F a) (Join (B F a b) (Join (T F) O))
abbrev rest₄ := Join (A F a) (Join (B F a b) (Join (C F b) O))

def first := stage (rest₁ O F a b) F a.shape

def second := (link (rest₂ O F a b) F a.shape b.shape a.Position
    a.queries).trans (Rename.swap (B F a b) (A F a) _)

def third := (link (rest₃ O F a b) F b.shape Third.shape b.Position
    b.queries).trans ((Rename.swap (C F b) (A F a) _).trans
      (Rename.right (A F a) _ _ (Rename.swap (C F b) (B F a b) _)))

def terminal : Rename (Join (T F) (rest₄ O F a b)) (oracle O F a b) :=
  (Rename.swap (T F) (A F a) _).trans (Rename.right (A F a) _ _
    ((Rename.swap (T F) (B F a b) _).trans (Rename.right (B F a b) _ _ (Rename.swap (T F) (C F b) O))))

/-- Every outer key belongs to exactly one of the four reductions. -/
abbrev Keys (D : Type) :=
  Key F a.shape Empty ⊕
  Link.Keys F a.Position Empty a.shape b.shape a.queries ⊕
  Link.Keys F b.Position Empty b.shape Third.shape b.queries ⊕
  Terminal.Request F ⊕ D

inductive Part where
  | first | second | third | terminal
  deriving DecidableEq

def owner : Keys F a b D → Option Part
  | .inl _ => some .first
  | .inr (.inl _) => some .second
  | .inr (.inr (.inl _)) => some .third
  | .inr (.inr (.inr (.inl _))) => some .terminal
  | .inr (.inr (.inr (.inr _))) => none

variable [Fintype F]

def charge (p : Part) (k : Keys F a b D) : ℝ :=
  if owner F a b k = some p then 1 / q F else 0

def rate (k : Keys F a b D) : ℝ := if (owner F a b k).isSome then 1 / q F else 0

theorem accounting (k : Keys F a b D) :
    charge F a b .first k + (charge F a b .second k +
      (charge F a b .third k + charge F a b .terminal k)) = rate F a b k := by
  unfold charge rate
  cases owner F a b k with
  | none => simp
  | some p => cases p <;> simp

/-- Count every outer key in the shared log, regardless of who asked it. -/
def attempts (l : Log (oracle O F a b)) :=
  (l.filter fun e => (owner F a b e.input).isSome).length

theorem total (card : Fintype.card F = 2^128) (l : Log (oracle O F a b)) :
    Log.weightedCount (rate F a b) l = (attempts O F a b l : ℝ) / 2^128 := by
  unfold Log.weightedCount attempts
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    unfold rate
    split <;> simp [q,card,add_div,add_comm]
    norm_num

theorem first_cost (i) : charge F a b .first ((first O F a b).key i) = price i := by
  rw [price_eq]
  cases i with
  | outside d => rcases d with _ | _ | _ | _ <;> rfl
  | _ => rfl

theorem second_cost (i) : charge F a b .second ((second O F a b).key i) = Link.rate i := by
  rw [Link.rate_eq]
  cases i with
  | outside d =>
    cases d with
    | other d => rcases d with _ | _ | _ | _ <;> rfl
    | _ => rfl
  | _ => rfl

theorem third_cost (i) : charge F a b .third ((third O F a b).key i) = Link.rate i := by
  rw [Link.rate_eq]
  cases i with
  | outside d =>
    cases d with
    | other d => rcases d with _ | _ | _ | _ <;> rfl
    | _ => rfl
  | _ => rfl

theorem terminal_cost (i) : charge F a b .terminal ((terminal O F a b).key i) = Terminal.rate i := by
  rcases i with _ | _ | _ | _ | _ <;> rfl

end Routes
end Ironwood.Outer
