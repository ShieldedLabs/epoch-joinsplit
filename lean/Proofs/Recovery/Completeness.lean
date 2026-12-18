import Proofs.Recovery.Soundness
import Proofs.Transaction.Assembly.Root
import Proofs.Hash.Sinsemilla.Sequential.Construction
import Proofs.Hash.Sinsemilla.Sequential.Transfer

/-! Joint construction of the transaction frames and local completeness
of the five Sinsemilla hashes. Full circuit satisfaction remains open. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit
open RecoveryJoinSplit
open PositionalPorts PositionalPorts.CachedDouble PositionalPorts.TransferHash
open RecoveryJoinSplit.Orchard PoseidonProof
attribute [local irreducible] parameters keys expandSeed sinsemillaHash Statement.encode

/-- A single packed assignment contains the original transfer, its public
prefix, the root and note calls, both paths and all key and note expansions.
The remaining arithmetic and curve children still need to be installed. -/
theorem openingComplete {C} (c : Certificate C) {s t} (valid : RecoveryJoinSplit.opens parameters s t) :
    ∃ (W : Witness C.numWords) (p : OpeningPlan C c.root.groups),
      C.toInstance.PublicHolds (Public.packFor c.publicSize s.encode) W ∧
      extract c s.encode W = some (s,t) ∧
      Tuned.Root c.root.groups c.root.root.copies 1024 s t W ∧
      p.Installed c.root.root.copies s t W ∧
      Path.Wired c.root.groups.path p.hash p.ports p.constants W := by
  obtain ⟨a⟩ := c.opening
  obtain ⟨W,installed⟩ := a.build valid.1
  have root := Tuned.rootOfOpening a.extra installed
  have frames := installed.1.rest
  exact ⟨W,a.plan,frames.publicBytes,root.decoded,root,installed,
    a.plan.paths.copies frames.membership frames.publicBytes.2.2.1⟩

/-- Populate all five hash chains and their actual caller input and result
spans. This does not place the local functions in a single packed witness. -/
theorem transferHashesComplete {C} (c : Certificate C) {s t} (valid : RecoveryJoinSplit.opens parameters s t)
    (prior : TransferHash → Nat → Bool) (q : TransferHash) :
    let m := Shape q
    let bits := preimage s t q
    ∃ caller v pin, m.bits caller = bits ∧ Built c.family m caller m.count v pin ∧
      CachedDouble.Copies v pin caller (resultPin q) ∧
      PointAt caller (resultPin q) (sinsemillaHash parameters m.initial bits) := by
  let m := Shape q
  let bits := preimage s t q
  let out := sinsemillaHash parameters m.initial bits
  let raw := m.install bits (prior q)
  let caller := Reduction.install raw (resultPin q) (ParameterCheck.pointWord out)
  have ord : m.ordered := by unfold m; cases q <;> simp only [Shape,site] <;> decide
  have msg : m.bits caller = bits := by
    have eq : m.bits caller=m.bits raw := by
      apply List.map_congr_left
      intro j hj
      have lt := List.mem_range.mp hj
      have small : m.pin j < resultPin q := by
        unfold m at lt ⊢
        cases q <;> simp only [Shape,site,Message.pin,Message.width,resultPin] at lt ⊢ <;> split <;> omega
      simp only [Message.bit,ite_eq_left lt,caller,Reduction.install,ite_eq_left small]
    exact eq.trans (Message.installedBits ord (size s t q 1024 2561 1601) _)
  have value : PointAt caller (resultPin q) out := by
    intro k
    simpa [caller,Reduction.install] using pointWordBit out k
  have safe := (Sequential.sequential_iff ..).mpr valid.2
  have ok : Legal m bits := List.all_eq_true.mp safe q (by
    cases q with
    | key => simp [TransferHash.all]
    | input i | output i => fin_cases i <;> decide)
  have h : Sequential.hash parameters m.initial (m.bits caller)=some out := by
    rw [msg]
    exact (Sequential.hash_value ..).mp ok
  obtain ⟨v,pin,built,output⟩ := hashComplete c.family m caller h
  exact ⟨caller,v,pin,msg,built,fun k => (output k).trans (value k).symm,value⟩

end Ironwood.Recovery
