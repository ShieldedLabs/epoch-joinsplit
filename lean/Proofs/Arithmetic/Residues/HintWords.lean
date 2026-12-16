import Proofs.Arithmetic.Residues.Witness.Batch

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction PastaResidues

def Span.disjoint (a b : Span) := a.pin+a.bits≤b.pin ∨ b.pin+b.bits≤a.pin
instance (a b : Span) : Decidable (a.disjoint b) := inferInstanceAs (Decidable (_ ∨ _))

def Span.write (s : Span) (w : Witness) (value : Nat) : Witness :=
  fun i => if s.pin≤i ∧ i<s.pin+s.bits then value.testBit (i-s.pin) else w i

theorem Span.keep (s : Span) (w : Witness) (n : Nat) : Agree s.pin w (s.write w n) := by
  intro i hi
  simp [Span.write,show ¬s.pin≤i by omega]

theorem Span.written (s : Span) (w : Witness) {n : Nat} (fit : n<2^s.bits) : s.read (s.write w n)=n := by
  apply writtenWord (w := w) _ fit
  intro i hi
  by_cases old : i<s.pin <;> simp [Reduction.install,Span.write,old,hi,show s.pin≤i ↔ ¬i<s.pin by omega]

theorem Span.other {s x : Span} (sep : x.disjoint s) (w : Witness) (n : Nat) :
    x.read (s.write w n)=x.read w := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have outside : ¬(s.pin≤x.pin+i ∧ x.pin+i<s.pin+s.bits) := by rcases sep with before|after <;> omega
  simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,Span.write,outside,↓reduceIte]

def Leaf.inputs (l : Leaf) := l.product.spans ++ l.linear.map Prod.snd

private theorem productCongr {p : Product} {w z : Witness} (agree : ∀x∈p.spans, x.read z=x.read w) :
    p.value z=p.value w := by
  cases p with
  | none => rfl
  | square x => simp [Product.value,agree x (by simp [Product.spans])]
  | mul x y => simp [Product.value,agree x (by simp [Product.spans]),agree y (by simp [Product.spans])]

theorem Leaf.inputCongr {l : Leaf} {w z : Witness} (agree : ∀x∈l.inputs, x.read z=x.read w) : l.lhs z=l.lhs w := by
  apply congrArg₂ Nat.add (productCongr (fun x h => agree x (List.mem_append_left _ h))) _
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact congrArg (a.1*·) (agree a.2 (List.mem_append_right _ (List.mem_map_of_mem ha)))

theorem Leaf.validCongr {l : Leaf} {w z : Witness} (agree : ∀x∈l.spans, x.read z=x.read w)
    (pre : l.validInput w) : l.validInput z := by
  have a := l.inputCongr fun x hx => agree x (List.mem_append_left _ hx)
  have q := agree l.quotient (by simp [Leaf.spans])
  have r := agree l.remainder (by simp [Leaf.spans])
  constructor
  · change l.lhs z=pallas*l.quotient.read z+l.remainder.read z
    rw [a,q,r];exact pre.1
  · exact r.trans_lt pre.2

private def maximum (p : Product) : Nat := match p with | .none => 0 | _ => (pallas-1)*(pallas-1)
def Leaf.maxCanonical (l : Leaf) := maximum l.product+(l.linear.map (fun x => x.1*(pallas-1))).sum

theorem Leaf.lhsBound {l : Leaf} {w : Witness} (small : ∀ x∈l.inputs, x.read w<pallas) : l.lhs w≤l.maxCanonical := by
  have value (x) (hx : x∈l.inputs) := Nat.le_pred_of_lt (small x hx)
  apply Nat.add_le_add _ _
  · cases eqn : l.product with
    | none => rfl
    | square x =>
      have h := value x (by simp [Leaf.inputs,eqn,Product.spans])
      exact Nat.mul_le_mul h h
    | mul x y =>
      exact Nat.mul_le_mul (value x (by simp [Leaf.inputs,eqn,Product.spans])) (value y (by simp [Leaf.inputs,eqn,Product.spans]))
  · have cap (xs : List (Nat × Span)) (included : ∀ x∈xs, x∈l.linear) :
        linearValue w xs ≤ (xs.map (fun x => x.1*(pallas-1))).sum := by
      induction xs with
      | nil => exact le_rfl
      | cons a t ih =>
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (value a.2 (List.mem_append_right _ (List.mem_map_of_mem (included a (by simp))))))
          (ih fun x h => included x (by simp [h]))
    exact cap _ (fun _ h => h)

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
