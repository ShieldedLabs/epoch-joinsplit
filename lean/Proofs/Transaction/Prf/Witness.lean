import Proofs.Arithmetic.Reduction.Prf
import Proofs.Transaction.Inputs.Commitment

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
open RecoveryJoinSplit HashBased RecoveryBlake2 PackedAdder

/-- The four key expansions, then the two expansion tags on each of the four
note invocations in their compiled input/output order. -/
inductive Use
  | key (j : Fin 4)
  | psi (note : Fin 4)
  | randomness (note : Fin 4)
  deriving DecidableEq

def Use.first : Use → Nat
  | .key j => j.val
  | .psi j => 4+3*j.val
  | .randomness j => 5+3*j.val

def Use.two : Use → Bool
  | .randomness _ => true
  | _ => false

def Use.isBase : Use → Bool
  | .key j => j.val==1
  | .psi _ => true
  | .randomness _ => false

def Use.reducerIndex : Use → Nat
  | .key j => if j.val<2 then 0 else j.val-1
  | .psi j => 1+j.val
  | .randomness j => 3+j.val

def Use.modulus (u : Use) := if u.isBase then baseModulus else scalarModulus

structure Material where
  seed : Bytes 32
  tag : UInt8
  data : Array UInt8

def Material.message (m : Material) := m.seed.toArray ++ #[m.tag] ++ m.data

def noteOperands (s : Statement) (t : Transfer) (j : Fin 4) : RecoveryJoinSplit.Opening × Point × Base :=
  let side := Fin.ofNat 2 (j.val/2)
  if j.val%2=0 then
    let i := t.inputs side
    (i.toOpening,NoteInput.recipient (keys Orchard.parameters t.spendingKey) i.toInputNote,i.rho)
  else ((t.outputs side).toOpening,(t.outputs side).pk,s.nullifier side)

def material (s : Statement) (t : Transfer) : Use → Material
  | .key j =>
    if j.val<3 then ⟨t.spendingKey,UInt8.ofNat (6+j.val),#[]⟩ else
      let k := keys Orchard.parameters t.spendingKey
      let ext := RecoveryJoinSplit.scalar (expandSeed t.spendingKey 8)
      ⟨le 32 ext.val,0x83,(le 32 k.authorizationPoint.extract.val ++ le 32 k.nk.val).toArray⟩
  | .psi j => let (o,_,rho) := noteOperands s t j; ⟨o.seed,0x09,(le 32 rho.val).toArray⟩
  | .randomness j =>
    let (o,pk,rho) := noteOperands s t j
    let psi := baseFromNat (expandSeed o.seed 0x09 (le 32 rho.val).toArray)
    ⟨o.seed,0x0b,(NoteInput.fields o.gd pk o.value ++ le 32 rho.val ++ le 32 psi.val).toArray⟩

attribute [local irreducible] keys Orchard.parameters noteOperands expandSeed

theorem materialSize (s : Statement) (t : Transfer) (u : Use) :
    (material s t u).data.size≤223 ∧ (128<(material s t u).message.size ↔ u.two=true) := by
  cases u with
  | key j => by_cases h : j.val<3 <;> simp [material,Material.message,Use.two,h]
  | psi j => simp [material,Material.message,Use.two]
  | randomness j => simp [material,Material.message,Use.two]

theorem outputRho {s t} (opens : RecoveryJoinSplit.transferRules Orchard.parameters s t) (i : Fin 2) :
    (noteOperands s t ⟨2*i.val+1,by omega⟩).2.2 =
      (openInput Orchard.parameters (keys Orchard.parameters t.spendingKey) (t.inputs i).toInputNote).nf := by
  have side : Fin.ofNat 2 ((2*i.val+1)/2)=i := Fin.ext (by change (2*i.val+1)/2%2=i.val;omega)
  unfold noteOperands
  simp only [ite_eq_right (show (2*i.val+1)%2≠0 by omega),side]
  exact (opens.2.2 i).2.2.2.1

abbrev reduced (m : Material) (u : Use) := expandSeed m.seed m.tag m.data % u.modulus

/-- All witnesses belonging to one invocation of the independent expansion,
including the first compression for note randomness and the reducer's input
copied from the final digest. -/
structure Frames (hash red : ChipDef) (m : Material) (u : Use) where
  initial : Pins
  final : Pins
  reducer : Pins
  initialUnit : initial 0=true
  finalUnit : final 0=true
  reducerUnit : reducer 0=true
  firstBlock : u.two=true → HonestBlock hash initial personalCV (block m.message 0) 128 false
  onlyBlock : u.two=false → HonestBlock hash final personalCV (block m.message 0) m.message.size true
  lastBlock : u.two=true → HonestBlock hash final (cv final) (block m.message 1) m.message.size true
  chain : u.two=true → ∀ k : Fin 512, wordsBit (cv final) k.val=parity initial (outputBit hash k)
  reducedBlock : red.body.LocalHolds reducer
  digest : ∀ k : Fin 512, reducer (1+k.val)=parity final (outputBit hash k)
  remainder : Reduction.remainder reducer=reduced m u

theorem construct {hash red : ChipDef} (hashCheck : RecoveryBlake2.check hash) (padding : RecoveryBlake2.padding hash.body)
    (s : Statement) (t : Transfer) (u : Use) (redCheck : Reduction.check red u.modulus) :
    Nonempty (Frames hash red (material s t u) u) := by
  let m := material s t u
  have limits := materialSize s t u
  have lower : 2^254≤u.modulus := by unfold Use.modulus;split <;> decide
  have upper : u.modulus≤2^255 := by unfold Use.modulus;split <;> decide
  obtain ⟨w,r,comp,sat,one,link,remEq⟩ := Reduction.honestReducedExpandSeed hashCheck padding redCheck
    lower upper m.seed m.tag m.data limits.1
  change HashFrames hash m.message w at comp
  cases comp with
  | one fits ok =>
    have short : u.two=false := Bool.eq_false_iff.mpr (fun long => (Nat.not_lt_of_ge fits) (limits.2.mpr long))
    exact ⟨⟨w,w,r,ok.unit,ok.unit,one,by simp [short],fun _ => ok,by simp [short],by simp [short],sat,link,remEq⟩⟩
  | two large first firstBlock lastBlock chain =>
    have long : u.two=true := limits.2.mp large
    exact ⟨⟨first,w,r,firstBlock.unit,lastBlock.unit,one,fun _ => firstBlock,by simp [long],fun _ => lastBlock,
      fun _ => chain,sat,link,remEq⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
