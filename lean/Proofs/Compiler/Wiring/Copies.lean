import Proofs.Compiler.LocalConstraints
import Std.Data.HashMap

/-! Certificates for bit equalities in the packed copy constraints. Both
whole-word and split bit-run ports use the same checked scalar lane. -/
namespace Ironwood.R1CS

structure CopyLane where
  port : Nat
  lane : Fin 64
  deriving Inhabited, Repr

/-- A two-term zero-parity equation in an active copy port. -/
def CopyLane.binds (l : CopyLane) (C : ChipCircuit) (a b : BitRef) : Bool :=
  let refs := (C.ports[l.port]?.getD default).toPacketRow l.lane
  decide (l.port < C.numPorts) && (refs == #[a,b] || refs == #[b,a])

theorem CopyLane.binds_sound {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {l : CopyLane} {a b : BitRef} (ok : l.binds C a b) :
    W.bit a.word a.bit = W.bit b.word b.bit := by
  obtain ⟨hp, pair⟩ := Bool.and_eq_true_iff.mp ok
  have h := congrArg (fun w : Word => w.getLsbD l.lane.val) (sat.2.2 ⟨l.port,of_decide_eq_true hp⟩)
  change (evalPacketRow W _).getLsbD l.lane.val = (0#64).getLsbD l.lane.val at h
  rw [evalPacketRow_getLsbD, BitVec.getLsbD_zero] at h
  change evalBitForm W ((C.ports[l.port]?.getD default).toPacketRow l.lane) = false at h
  rcases Bool.or_eq_true_iff.mp pair with hpair | hpair <;> rw [beq_iff_eq.mp hpair] at h
  · change ((false ^^ W.bit a.word a.bit) ^^ W.bit b.word b.bit) = false at h
    simpa using h
  · change ((false ^^ W.bit b.word b.bit) ^^ W.bit a.word a.bit) = false at h
    exact (by simpa using h : W.bit b.word b.bit = W.bit a.word a.bit).symm

/-- The lookup is a certificate producer. Each suggested port and lane is
checked against the full bit references by `CopyLane.binds`. -/
def locateCopies (C : ChipCircuit) (requests : Array (BitRef × BitRef)) :
    Option (Array CopyLane) := Id.run do
  let key := fun (a b : BitRef) =>
    let x := 64*a.word+a.bit
    let y := 64*b.word+b.bit
    (min x y, max x y)
  let mut wanted : Std.HashSet (Nat × Nat) := {}
  let mut words : Std.HashSet Nat := {}
  for (a,b) in requests do
    wanted := wanted.insert (key a b)
    words := (words.insert a.word).insert b.word
  let mut found : Std.HashMap (Nat × Nat) CopyLane := {}
  for p in [:min C.numPorts C.ports.size] do
    if found.size == wanted.size then break
    let port := C.ports[p]!
    if port.words.any (fun w => words.contains w) || port.runs.any (fun r => words.contains r.word) then
      for k in List.finRange 64 do
        if let #[a,b] := port.toPacketRow k then
          let pair := key a b
          if wanted.contains pair then found := found.insert pair ⟨p,k⟩
  return requests.mapM fun (a,b) => found[key a b]?

end Ironwood.R1CS
