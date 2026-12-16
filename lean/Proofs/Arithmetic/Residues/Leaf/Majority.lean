import Proofs.Arithmetic.Binary.PackedAdder

/-! The carry-save compressor in signed residue arithmetic uses an affine
sum bit and at most one fresh pin for the majority bit. This certificate
covers the optimized constants, identical inputs and input reordering. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueMajority
open PackedAdder

abbrev Expr := List Nat
def inv (f : Expr) := canonical (0::f)
def xor (x y : Expr) := canonical (x++y)

theorem eval_inv (w : Nat → Bool) (one : w 0 = true) (f : Expr) :
    parity w (inv f) = !parity w f := by simp [inv,parity_canonical,parity,one]

theorem eval_xor (w : Nat → Bool) (x y : Expr) :
    parity w (xor x y) = (parity w x ^^ parity w y) := by simp [xor,parity_canonical,parity_append]

structure Node where
  out : Expr
  equation : Option (Expr × Expr × Expr)
  deriving Inhabited

def Node.accept (n : Node) (w : Nat → Bool) : Prop := match n.equation with
  | none => True
  | some (a,b,c) => (parity w a && parity w b) = parity w c

def Node.cost (n : Node) := n.equation.isSome.toNat

def Node.check (n : Node) (body : ChipBody) (e : Nat) : Bool := match n.equation with
  | none => true | some (a,b,c) => gateAt body e a b c

theorem Node.holds_iff (n : Node) {body : ChipBody} {e} (cert : n.check body e) (w : Nat → Bool) :
    (∀ i < n.cost, HoldsAt body w (e+i)) ↔ n.accept w := by
  rcases n with ⟨out,_|⟨a,b,c⟩⟩
  · simp [Node.cost,Node.accept]
  · simpa [Node.cost,Node.accept,Nat.lt_one_iff] using gateAt_iff cert w

def product (p : Nat) (x y : Expr) : Node :=
  if x = [] || y = [] then ⟨[],none⟩
  else if x = [0] then ⟨y,none⟩ else if y = [0] || x = y then ⟨x,none⟩ else ⟨[p],some (x,y,[p])⟩

theorem product_iff (p : Nat) (x y : Expr) (w : Nat → Bool) (one : w 0 = true) :
    (product p x y).accept w ↔ (parity w (product p x y).out = (parity w x && parity w y)) := by
  unfold product
  split
  · rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|rfl <;> simp [Node.accept,parity]
  split
  · rename_i h
    subst x; simp [Node.accept,parity,one]
  split
  · rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|rfl <;> simp [Node.accept,parity,one]
  · simp [Node.accept,eq_comm]

private def mux (p : Nat) (x y z : Expr) : Node := ⟨[p],some (x++y,x++z,p::x)⟩

private theorem mux_iff (p : Nat) (x y z : Expr) (w : Nat → Bool) :
    (mux p x y z).accept w ↔ parity w (mux p x y z).out = Bool.atLeastTwo (parity w x) (parity w y) (parity w z) := by
  simp only [mux,Node.accept,parity_append,parity,Bool.xor_false]
  cases parity w x <;> cases parity w y <;> cases parity w z <;> cases w p <;> decide

private def muxSorted (p : Nat) (x y z : Expr) : Node :=
  let (x,y) := if x.length ≤ y.length then (x,y) else (y,x)
  let (y,z) := if y.length ≤ z.length then (y,z) else (z,y)
  let (x,y) := if x.length ≤ y.length then (x,y) else (y,x)
  mux p x y z

private theorem muxSorted_iff (p : Nat) (x y z : Expr) (w : Nat → Bool) :
    (muxSorted p x y z).accept w ↔ parity w (muxSorted p x y z).out = Bool.atLeastTwo (parity w x) (parity w y) (parity w z) := by
  unfold muxSorted
  by_cases hxy : x.length ≤ y.length <;> simp only [hxy,↓reduceIte]
  all_goals first | split | skip
  all_goals try dsimp only
  all_goals first | split | skip
  all_goals try dsimp only
  all_goals rw [mux_iff] <;> cases parity w x <;> cases parity w y <;> cases parity w z <;> rfl

def node (p : Nat) (x y z : Expr) : Node :=
  if x = y then ⟨x,none⟩ else if y = z then ⟨y,none⟩ else if x = z then ⟨x,none⟩
  else if z = [] then product p x y else if z = [0] then
    let n := product p (inv x) (inv y)
    { n with out := inv n.out }
  else muxSorted p x y z

theorem node_iff (p : Nat) (x y z : Expr) (w : Nat → Bool) (one : w 0 = true) :
    (node p x y z).accept w ↔ parity w (node p x y z).out = Bool.atLeastTwo (parity w x) (parity w y) (parity w z) := by
  unfold node
  split
  · subst y; simp only [Node.accept,true_iff]; cases parity w x <;> cases parity w z <;> decide
  split
  · subst z; simp only [Node.accept,true_iff]; cases parity w x <;> cases parity w y <;> decide
  split
  · subst z; simp only [Node.accept,true_iff]; cases parity w x <;> cases parity w y <;> decide
  split
  · subst z; rw [product_iff _ _ _ _ one]; simp [parity]
  split
  · subst z
    change (product p (inv x) (inv y)).accept w ↔ _
    rw [product_iff _ _ _ _ one]
    simp only [eval_inv w one,parity,one,Bool.xor_false]
    cases parity w x <;> cases parity w y <;> cases parity w (product p (inv x) (inv y)).out <;> decide
  · exact muxSorted_iff ..

theorem fullAdder (a b c : Bool) : a.toNat+b.toNat+c.toNat =
    (a ^^ (b ^^ c)).toNat + 2*(Bool.atLeastTwo a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

end Ironwood.R1CS.Circuit.JoinSplit.ResidueMajority
