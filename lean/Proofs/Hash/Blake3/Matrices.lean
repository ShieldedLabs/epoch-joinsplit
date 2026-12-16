import Lean

/-! Sparse A/B/C artifacts for chip-local binary R1CS. Positive pins index
local witness bits; column zero contributes a constant one to an affine form. -/
namespace Epoch.Matrices

abbrev Form := Array Nat

structure CSR where
  offsets : Array Nat
  columns : Array Nat
  deriving Lean.FromJson, Inhabited

structure Port where
  target : String
  guard : Form
  input : Array Form
  result : Array Form
  deriving Lean.FromJson, Inhabited

structure Body where
  name : String
  inputs : Nat
  variables : Nat
  packets : Array Nat
  a : CSR
  b : CSR
  c : CSR
  output : Array Form
  calls : Array Port
  deriving Lean.FromJson, Inhabited

structure Artifact where
  schema : String
  lanes : Nat
  root : String
  public_inputs : Nat
  bodies : Array Body
  deriving Lean.FromJson, Inhabited

def CSR.form (m : CSR) (lane : Nat) : Form :=
  m.columns.extract (m.offsets[lane]?.getD 0) (m.offsets[lane+1]?.getD 0)

def evalForm (w : Nat → Bool) (f : Form) : Bool :=
  f.foldl (fun acc p => acc ^^ (if p = 0 then true else w p)) false

def Body.LaneHolds (b : Body) (w : Nat → Bool) (lane : Nat) : Prop :=
  (evalForm w (b.a.form lane) && evalForm w (b.b.form lane)) = evalForm w (b.c.form lane)

/-- The first occupied lane is the low bit of the packed operand. -/
def pack {n : Nat} (lanes : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn lanes)).cast (by simp)

theorem get_pack {n : Nat} (f : Fin n → Bool) (i : Fin n) : (pack f)[i.val] = f i := by
  simp [pack, ← BitVec.getLsbD_eq_getElem, List.getD_eq_getElem?_getD, i.isLt]

def CSR.packet (m : CSR) (w : Nat → Bool) (start width : Nat) : BitVec width :=
  pack fun i => evalForm w (m.form (start+i.val))

theorem packet_holds_iff (b : Body) (w : Nat → Bool) (start width : Nat) :
    b.a.packet w start width &&& b.b.packet w start width = b.c.packet w start width ↔
    ∀ i : Fin width, b.LaneHolds w (start + i.val) := by
  constructor
  · intro h i
    have e := congrArg (fun v : BitVec width => v[i.val]) h
    simpa only [BitVec.getElem_and, CSR.packet, get_pack, Body.LaneHolds] using e
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have E := h ⟨i, hi⟩
    simp only [BitVec.getElem_and, CSR.packet]
    rw [get_pack _ ⟨i, hi⟩, get_pack _ ⟨i, hi⟩, get_pack _ ⟨i, hi⟩]
    exact E

private def check (ok : Bool) (msg : String) : Except String Unit :=
  if ok then pure () else throw msg

private def checkForm (bound : Nat) (f : Form) : Except String Unit := do
  for h : i in [:f.size] do
    let pin := f[i]
    check (pin ≤ bound) s!"pin {pin} exceeds {bound}"
    if i > 0 then check (f[i-1]! < pin) "unordered or repeated pin"

private def CSR.audit (m : CSR) (lanes bound : Nat) : Except String Unit := do
  check (m.offsets.size == lanes+1) "wrong number of CSR offsets"
  check (m.offsets[0]? == some 0 && m.offsets.back? == some m.columns.size) "wrong CSR endpoints"
  for i in [:lanes] do
    let lo := m.offsets[i]!
    let hi := m.offsets[i+1]!
    check (lo ≤ hi && hi ≤ m.columns.size) "invalid CSR offset"
    checkForm bound (m.columns.extract lo hi)

def Artifact.body? (a : Artifact) (name : String) : Option Body :=
  a.bodies.find? (fun b => b.name == name)

private def Body.audit (b : Body) (a : Artifact) : Except String Unit := do
  check (b.inputs ≤ b.variables) "inputs exceed variables"
  check (b.packets[0]? == some 0) "missing initial packet offset"
  let lanes := b.packets.back?.getD 0
  for i in [:b.packets.size-1] do
    let lo := b.packets[i]!
    let hi := b.packets[i+1]!
    check (lo < hi && hi-lo ≤ a.lanes) "invalid packet width"
  for m in #[b.a,b.b,b.c] do m.audit lanes b.variables
  for f in b.output do checkForm b.variables f
  for call in b.calls do
    let some target := a.body? call.target | throw s!"unknown callee {call.target}"
    check (target.inputs == call.input.size && target.output.size == call.result.size)
      s!"call to {call.target} has incorrect port widths"
    checkForm b.variables call.guard
    for f in call.input do checkForm b.variables f
    for f in call.result do checkForm b.variables f

def Artifact.audit (a : Artifact) : Except String Unit := do
  check (a.schema == "epoch-chip-matrices/f2/v1") "unknown schema"
  check ([1,32,64,128].contains a.lanes) "unsupported lane width"
  let some root := a.body? a.root | throw "unknown root"
  check (root.inputs == a.public_inputs) "public input width differs from root"
  let mut seen : Std.HashSet String := {}
  for b in a.bodies do
    check (!b.name.isEmpty && !seen.contains b.name) s!"empty or repeated name {b.name}"
    seen := seen.insert b.name
    match b.audit a with
    | .ok () => pure ()
    | .error msg => throw s!"{b.name}: {msg}"

/-- Returns the actual imported chip definitions only after checking their sparse
coordinates, interface widths, and named call bindings. -/
def parse (text : String) : Except String Artifact := do
  let artifact : Artifact ← Lean.Json.parse text >>= Lean.fromJson?
  artifact.audit
  return artifact

end Epoch.Matrices

namespace Epoch.Matrices

/-- All equations of this chip over one frame assignment. Call ports are
described separately and carry no implied cross-chip proof. -/
def Body.LocalHolds (b : Body) (w : Nat → Bool) : Prop :=
  ∀ i : Fin (b.a.offsets.size - 1), b.LaneHolds w i.val

/-- Exactly the local matrix interpretation used to validate supplied witnesses. -/
def Body.checkLocal (b : Body) (w : Nat → Bool) : Bool :=
  (List.range (b.a.offsets.size - 1)).all fun r =>
    (evalForm w (b.a.form r) && evalForm w (b.b.form r)) == evalForm w (b.c.form r)

theorem checkLocal_iff (b : Body) (w : Nat → Bool) : b.checkLocal w = true ↔ b.LocalHolds w := by
  simp only [Body.checkLocal, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨fun h i => h i i.isLt, fun h j hj => h ⟨j,hj⟩⟩

end Epoch.Matrices
