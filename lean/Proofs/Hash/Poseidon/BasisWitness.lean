import Proofs.Hash.Poseidon.Parent.Words

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
open PackedAdder Reduction Matrix PointFrame ResidueIdentity
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def changePins (atPin : Nat) (e child : Nat) : Cursor := ⟨#[atPin,atPin+255,atPin+510],atPin+765,e,child⟩

def original (v : V) : Array F := #[v 0,v 1,v 2]

/-- A completed basis change keeps pins outside the scratch segment, supplies
all five multiplication returns, and satisfies both 768-gate adders. -/
structure Changed (body : ChipBody) (b : Basis) (atPin e child : Nat) (v : V) (w : Nat → Bool) : Prop where
  result : ∀ i : Fin 3, Reads w (((changeOps b).foldl Cursor.next (changePins atPin e child)).regs[changeReg i]!) ((b.matrix *ᵥ v) i)
  registers : Matches w ((changeOps b).foldl Cursor.next (changePins atPin e child)).regs (run (changeOps b) (original v))
  gates : PrefixHolds body w (e+1536)

theorem changeEnd (b : Basis) (atPin e child : Nat) :
    let endAt := (changeOps b).foldl Cursor.next (changePins atPin e child)
    endAt.pin=atPin+3576 ∧ endAt.gate=e+1536 := by
  simp [changeOps,changePins,Cursor.next,Op.fresh,Op.gates,Op.arity,Nat.add_assoc]

theorem changeWindow {d : ChipDef} (b : Basis) (atPin e child : Nat)
    (valid : checkedOps d (changeOps b) (changePins atPin e child)) (v : V) (w : Nat → Bool) (one : w 0=true)
    (input : ∀ i : Fin 3, Reads w (atPin+255*i.val) (v i))
    (prior : ∀ z, Agree (atPin+765) w z → PrefixHolds d.body z e) :
    ∃ z, (∀ p, p<atPin+765 ∨ atPin+3576≤p → z p=w p) ∧
      ∀ a, Agree (atPin+3576) z a → Changed d.body b atPin e child v a := by
  let beginAt := changePins atPin e child
  let endAt := (changeOps b).foldl Cursor.next beginAt
  have size := changeEnd b atPin e child
  have entry : Prefix d.body beginAt w (original v) := by
    intro z keep
    have read (i : Fin 3) : natAt z (atPin+255*i.val)=(v i).val :=
      (preserveWord keep (by change atPin+255*i.val+255≤atPin+765;omega)).trans (input i)
    have x := read 0
    have y := read 1
    have t := read 2
    change natAt z (atPin+0)=_ at x
    simp only [Nat.add_zero] at x
    change natAt z (atPin+255)=_ at y
    change natAt z (atPin+510)=_ at t
    exact ⟨by simp [Matches,beginAt,changePins,original,x,y,t],prior z keep⟩
  obtain ⟨u,low,ready⟩ := execute (changeOps b) beginAt w (original v) valid one (by dsimp [beginAt,changePins];omega) entry
  let z := fun p => if p<endAt.pin then u p else w p
  have inner : Agree endAt.pin u z := fun p hp => by simp [z,hp]
  refine ⟨z,?_,fun a keep => ?_⟩
  · intro p hp
    rcases hp with lo|hi
    · have atLo := low p lo
      simp only [z,ite_eq_left (show p<endAt.pin by have e : endAt.pin=atPin+3576 := size.1;omega)]
      exact atLo.symm
    · have upper : endAt.pin≤p := size.1 ▸ hi
      simp only [z,ite_eq_right (Nat.not_lt.mpr upper)]
  · have lower : Agree endAt.pin z a := by simpa only [show endAt.pin=atPin+3576 from size.1] using keep
    obtain ⟨regs,gates⟩ := ready a (agree_trans inner lower)
    have prefixOk : PrefixHolds d.body a endAt.gate := gates
    rw [show endAt.gate=e+1536 from size.2] at prefixOk
    refine ⟨fun i => ?_,regs,prefixOk⟩
    have idx : changeReg i<endAt.regs.size := by fin_cases i <;> simp [endAt,beginAt,changeOps,changePins,changeReg,Cursor.next,Op.results]
    exact (regs.get idx).trans (congrArg ZMod.val (changeEval b v i))

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
