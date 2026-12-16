import Proofs.Arithmetic.Residues.Leaf.GateIdentity
import Proofs.Arithmetic.Residues.Leaf.Compress
import Circuit.PastaResidues

/-! Candidate generation for the deployed column compressor. Its arithmetic
is checked independently: the physical gate identities must sum, coefficient
by coefficient, to the caller's polynomial modulo its specified modulus. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder ResidueMajority PastaResidues

structure Trace where
  gate : Nat
  pin : Nat
  equations : Array Step := #[]
  deriving Inhabited

private def Trace.emit (s : Trace) (c : Int) (eqn : Equation) (cost : Nat) : Trace :=
  {s with gate := s.gate+cost,pin := s.pin+cost,equations := s.equations.push (c,eqn)}

/-- Replay the physical allocation order. The independent equation and
coefficient checks below validate every candidate produced here. -/
def columnPass (acc : Acc) (s : Trace) : Acc × Trace :=
  let record (i : Nat) (x y z : Form) : StateM Trace (Option Form) := do
    let a := x.toList
    let b := y.toList
    let d := z.toList
    let trace ← get
    if acc.keepCarry i then
      let n := node trace.pin a b d
      set (trace.emit (2^i) (.majority trace.gate trace.pin a b d) n.cost)
      return some n.out.toArray
    set (trace.emit (2^i) (.dropCarry a b d) 0)
    return none
  (acc.compressLayer record).run s

private def terminal (acc : Acc) (s : Trace) (t : Nat) : Trace := Id.run do
  let k := acc.width
  let x := acc.cols.map fun c => c[0]?.getD Form.zero
  let y := acc.cols.map fun c => c[1]?.getD Form.zero
  let mut s := s
  let mut r := Bus.const (if acc.mode == .nega then t+1 else t) k
  if acc.mode == .cyclic && t == 0 then
    -- The terminal sum has a repeated bit. Its value is a multiple of the
    -- modulus for either assignment to that bit, independent of its source.
    let a := Form.inv x[0]!
    let b := Form.inv y[0]!
    let (choice,cost) := if a.isEmpty || b.isEmpty then (Form.zero,0)
      else if a == Form.one then (b,0)
      else if b == Form.one || a == b then (a,0) else (Form.pin s.pin,1)
    s := {s with gate := s.gate+cost,pin := s.pin+cost}
    r := Array.replicate k (Form.inv choice)
  let carry := Bus.xor (Bus.xor x y) r
  if acc.mode == .trunc then
    let low := carry[0]!
    s := {s with gate := s.gate+(!low.isEmpty).toNat, equations := s.equations.push (-1,.zero s.gate low.toList)}
  for i in [:k] do
    let a := x[i]!.toList
    let b := y[i]!.toList
    if i+1 < k || acc.mode != .trunc then
      let next := if i+1<k then carry[i+1]! else if acc.mode == .nega then Form.inv carry[0]! else carry[0]!
      s := {s with gate := s.gate+1,equations := s.equations.push (2^i,.ripple s.gate a b r[i]!.toList next.toList)}
    else s := {s with equations := s.equations.push (2^i,.dropCarry a b carry[i]!.toList)}
  return s

/-- Fuel exhaustion rejects the candidate. Physical equations and the
modular coefficient check separately validate every successful trace. -/
def replay : Nat → Acc → Trace → Option Trace
  | 0, _, _ => none
  | fuel+1, acc, s =>
    if acc.cols.any (fun c => c.size > 2) then
      let (next,s) := columnPass acc s
      replay fuel next s
    else
      let t := ((-acc.const)%acc.modulus).toNat
      if acc.mode == .nega && t+2 > 2^acc.width then
        replay fuel {acc with cols := acc.cols.modify 1 (·.push Form.one),const := acc.const-2} s
      else some (terminal acc s t)

def negate (ts : Poly) : Poly := ts.map (fun (a,c) => (a,-c))

theorem eval_negate (w : Nat → Bool) (ts : Poly) : eval w (negate ts) = -eval w ts := by
  induction ts with
  | nil => simp [negate,eval]
  | cons h ts ih =>
    rcases h with ⟨a,c⟩
    change (-c)*a.eval w+eval w (negate ts) = -(c*a.eval w+eval w ts)
    rw [ih]
    ring

def certifies (body : ChipBody) (m : Int) (target : Poly) (s : Trace) : Bool :=
  s.equations.all (fun (c,e) => e.check m c body) && vanishes m (target++negate (gateTerms s.equations.toList))

theorem certifies_sound {body : ChipBody} {m : Int} {target : Poly} {s : Trace}
    (ok : certifies body m target s) {w : Nat → Bool} (one : w 0 = true)
    (sat : body.LocalHolds w) : m ∣ eval w target := by
  obtain ⟨gates,identity⟩ := Bool.and_eq_true_iff.mp ok
  have g := gateTerms_sound s.equations.toList (by simpa using gates) one sat
  have d := vanishes_sound identity w
  rw [append,eval_negate] at d
  convert Int.dvd_add d g using 1; ring

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
