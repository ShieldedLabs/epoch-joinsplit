import Proofs.Arithmetic.Residues.Leaf.Equations

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PastaResidues

private theorem linearTranslate (w : Nat → Bool) (m : Nat) (f : Span → Span) (xs : List (Nat × Span))
    (agree : ∀ p ∈ xs, Nat.ModEq m (p.2.read w) ((f p.2).read w)) :
    Nat.ModEq m (linearValue w xs) (linearValue w (xs.map (fun (c,x) => (c,f x)))) := by
  induction xs with
  | nil => exact Nat.ModEq.rfl
  | cons p xs ih =>
    obtain ⟨c,x⟩ := p
    exact ((agree (c,x) (by simp)).mul_left c).add (ih (fun p h => agree p (by simp [h])))

theorem Leaf.translateCongr (row : Leaf) (f : Span → Span) (m : Nat) (w : Nat → Bool)
    (agree : ∀ x ∈ row.spans, Nat.ModEq m (x.read w) ((f x).read w)) :
    Nat.ModEq m (row.lhs w) ((row.translate f).lhs w) ∧
      Nat.ModEq m (row.rhs w) ((row.translate f).rhs w) := by
  obtain ⟨prod,xs,q,r⟩ := row
  constructor
  · apply Nat.ModEq.add
    · cases prod with
      | none => exact Nat.ModEq.rfl
      | square x =>
        have h := agree x (by simp [Leaf.spans,Product.spans])
        exact h.mul h
      | mul x y =>
        exact (agree x (by simp [Leaf.spans,Product.spans])).mul (agree y (by simp [Leaf.spans,Product.spans]))
    · apply linearTranslate
      intro p hp
      exact agree p.2 (by
        change p.2 ∈ (prod.spans ++ xs.map Prod.snd) ++ [q,r]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)))
  · exact ((agree q (by simp [Leaf.spans])).mul_left pallas).add (agree r (by simp [Leaf.spans]))

theorem doubled_translate (mode : Wrap) (row : Leaf) (f : Span → Span) :
    doubled mode (row.translate f) = doubled mode row := by
  cases row with | mk prod xs q r =>
    cases mode <;> cases prod <;> rfl

abbrev Address := Nat × Nat

def lowCheck (body : ChipBody) (row : Leaf) (n : Nat) (st : Address) : Bool :=
  let k := n+doubled .trunc row
  let f := fun (x : Span) => {x with bits := k}
  row.spans.all (fun x => k ≤ x.bits) &&
    ((row.translate f).check .trunc k st.1 st.2 body).isSome

theorem lowCheck_sound {body : ChipBody} {row : Leaf} {n : Nat} {st : Address}
    (ok : lowCheck body row n st) {w : Nat → Bool} (one : w 0=true) (sat : body.LocalHolds w) :
    Nat.ModEq (2^n) (row.lhs w) (row.rhs w) := by
  let k := n+doubled .trunc row
  let f := fun (s : Span) => {s with bits := k}
  obtain ⟨widths,localOk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨next,h⟩ := Option.isSome_iff_exists.mp localOk
  change (row.translate f).check .trunc k st.1 st.2 body = some next at h
  have kdef : k = n+doubled .trunc (row.translate f) := by simp [k,doubled_translate]
  rw [kdef] at h
  have localResult := Leaf.low_modular h one sat
  have ⟨hl,hr⟩ := row.translateCongr f (2^n) w (by
    intro x hx
    exact (x.truncate w (of_decide_eq_true (List.all_eq_true.mp widths x hx))).of_dvd
      (Nat.pow_dvd_pow 2 (by omega)))
  exact hl.trans (localResult.trans hr.symm)

def branchCheck (body : ChipBody) (row : Leaf) (j : Nat) (neg : Bool) (st : Address)
    (tree : Span → Option Tree) : Bool :=
  let f := fun x => ((tree x).getD default).span neg
  row.spans.all (fun x => (tree x).any (fun t => t.check body x j)) &&
    ((row.translate f).check (if neg then .nega else .cyclic) j st.1 st.2 body).isSome

theorem branchCheck_sound {body : ChipBody} {row : Leaf} {j : Nat} {neg : Bool} {st : Address}
    {tree : Span → Option Tree} (ok : branchCheck body row j neg st tree)
    {w : Nat → Bool} (one : w 0=true) (sat : body.LocalHolds w) :
    Nat.ModEq (pairModulus j neg) (row.lhs w) (row.rhs w) := by
  let f := fun x => ((tree x).getD default).span neg
  obtain ⟨trees,localOk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨next,h⟩ := Option.isSome_iff_exists.mp localOk
  have localResult := Leaf.branch_modular (row := row.translate f) h one sat
  have ⟨hl,hr⟩ := row.translateCongr f (pairModulus j neg) w (by
    intro x hx
    have cert := List.all_eq_true.mp trees x hx
    cases ht : tree x with
    | none => simp [ht] at cert
    | some t =>
      simp only [ht,Option.any_some] at cert
      simpa [f,ht] using Tree.sound cert one sat neg)
  exact hl.trans (localResult.trans hr.symm)
end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
