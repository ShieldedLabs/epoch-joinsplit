import Proofs.Arithmetic.Reduction.Trace
import Circuit.Builder

/-! Build a candidate certificate for the shared direct integer reducers. All
advice from this generator is checked, including the reconstructed coefficient
of the quotient, the register widths and every gate of the packed body. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder

structure Recipe where
  ops : Array Op := #[]
  widths : Array Nat := #[258,255,0]
  deriving Inhabited

private def emit (hi lo k n : Nat) : StateM Recipe Nat := do
  let s ← get
  set { s with ops := s.ops.push ⟨hi,lo,k,n⟩,widths := s.widths.push n }
  return s.widths.size

private def part (qBits : Nat) : Nat → Array Nat → Nat → Nat → StateM Recipe Nat
  | 0,_,_,_ => pure 2
  | fuel+1,table,c,bits => do
    if c == 0 then return 2
    if c < 16 then
      let k := (Int.ofNat c).trailingZeros
      let src := table[c >>> k]!
      if k == 0 then return src
      return ← emit src 2 k ((← get).widths[src]!+k)
    let k := 4*((bits+7)/8)
    let lo ← part qBits fuel table (c%2^k) k
    let hi ← part qBits fuel table (c/2^k) (bits-k)
    if hi == 2 then return lo
    emit hi lo k (qBits+1+c.log2)

def recipe (p : Nat) (qBits := 258) : List Op := ((do
  let mut table := (Array.replicate 16 2).set! 1 0
  for d in [3,5,7,9,11,13,15] do
    let k := (Int.ofNat (d-1)).trailingZeros
    let ix ← emit table[(d-1)/2^k]! 0 k (qBits+1+d.log2)
    table := table.set! d ix
  let low ← part qBits 7 table (p-2^254) 128
  let addR ← emit low 1 0 ((← get).widths[low]!+1)
  emit 0 addR 254 (qBits+255)) : StateM Recipe Nat).run {widths := #[qBits,255,0]} |>.2.ops.toList

def lastReg (s : Cursor) := s.regs.back!
def recon (body : ChipBody) (s : Cursor) := (List.finRange 513).all fun i =>
  gateAt body (s.gate+i.val) [0] (padded 1 512 i.val ++ (lastReg s).bit i.val) []

def checkOut (chip : ChipDef) :=
  decide (chip.output = Array.ofFn (fun i : Fin 255 => #[771+i.val]))

def padding (body : ChipBody) (s : Cursor) :=
  (List.range (64*body.packets-(s.gate+770))).all fun i => gateAt body (s.gate+770+i) [] [] []

/-- Check the entire packed Euclidean division body, including padding. -/
def check (chip : ChipDef) (p : Nat) : Bool :=
  let ops := recipe p
  let s := finish ops start
  (List.finRange 3).all (fun i => gateAt chip.body i.val [0] [1026+i.val] []) &&
    checkOps chip.body ops start && decide ((lastReg s).coeff = ⟨p,1⟩ ∧ (lastReg s).pins.size = 513) &&
    recon chip.body s && Canonical.check chip.body (s.gate+513) 771 s.pin p &&
    padding chip.body s && checkOut chip

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
