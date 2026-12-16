import Proofs.Arithmetic.Residues.Leaf.Correctness
import Proofs.Arithmetic.Residues.Wide

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PastaResidues

def Product.spans : Product → List Span
  | .none => [] | .square x => [x] | .mul x y => [x,y]

def Leaf.spans (row : Leaf) := row.product.spans ++ row.linear.map Prod.snd ++ [row.quotient,row.remainder]

def Leaf.translate (f : Span → Span) (row : Leaf) : Leaf :=
  let product := match row.product with
    | .none => Product.none | .square x => .square (f x) | .mul x y => .mul (f x) (f y)
  ⟨product,row.linear.map (fun (c,x) => (c,f x)),f row.quotient,f row.remainder⟩

def Leaf.mapSpans (f : Span → Option Span) (row : Leaf) : Option Leaf :=
  if row.spans.all (fun s => (f s).isSome) then some (row.translate (fun s => (f s).getD default)) else none

def sourceSpan (x : Bus) : Option Span := do
  let #[p] ← x[0]? | none
  guard (x == rawBus p x.size)
  return ⟨p,x.size⟩

def sourceRows (chip : ChipDef) : Option (Array Leaf) := do
  let mut rows := #[]
  for step in chip.steps do
    let fromLinear := fun (cs : Array Nat) (xs : Array Bus) => do
      guard (cs.size == xs.size)
      xs.toList.zip cs.toList |>.mapM (fun (x,c) => do return (c,← sourceSpan x))
    match step with
    | .productDivRem q r n p a b =>
      guard (p == pallas && n == 255)
      let x ← sourceSpan a
      let y ← sourceSpan b
      rows := rows.push ⟨if x=y then .square x else .mul x y,[],⟨q,n⟩,⟨r,255⟩⟩
    | .linearDivRem q r n p cs xs =>
      guard (p == pallas && n == 257)
      rows := rows.push ⟨.none,← fromLinear cs xs,⟨q,n⟩,⟨r,255⟩⟩
    | .productLinearDivRem q r n p a b cs xs =>
      guard (p == pallas && n == 257)
      rows := rows.push ⟨.mul (← sourceSpan a) (← sourceSpan b),← fromLinear cs xs,⟨q,n⟩,⟨r,255⟩⟩
    | _ => pure ()
  return rows.qsort (fun x y => x.remainder.pin < y.remainder.pin)

structure Tree where
  wide : ResidueFold.Site
  cyclic : ResidueSplit.Site
  deriving Inhabited

def Tree.span (tree : Tree) (neg : Bool) : Span :=
  let c := tree.cyclic
  if neg then ⟨c.result+c.width,c.width+1⟩ else ⟨c.result,c.width⟩

def Tree.after (tree : Tree) : Option (Nat × Nat) := do
  let c := tree.cyclic
  let n := tree.span true
  let acc := ((Acc.new c.width .nega).word (rawBus c.input (2*c.width)) 0).word n.bus 0 true
  let s ← replay 128 acc ⟨c.e+c.width,n.pin+n.bits,#[]⟩
  return (s.gate,s.pin)

def findTree (wide : Array ResidueFold.Site) (splits : Array ResidueSplit.Site) (j : Nat) (x : Span) : Option Tree := do
  let w ← wide.find? (fun w => w.input == x.pin && w.bits == x.bits && w.k == 2*j)
  let c ← splits.find? (fun c => c.input == w.result && c.width == j)
  return ⟨w,c⟩

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
