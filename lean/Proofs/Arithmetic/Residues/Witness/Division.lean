import Proofs.Arithmetic.Residues.Witness.Field

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueFold PastaResidues

theorem writtenWord {w z : Witness} {p n a : Nat} (h : Agree (p+n) (install w p a) z) (small : a<2^n) :
    ResidueSplit.word z p n=a := by
  change (decode z (consecutive p) n).toNat=_
  rw [installed h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

/-- Install the natural quotient and canonical remainder, then construct the
packed residue computation. This works at any absolute frame coordinates and
leaves surrounding gates and earlier witness bits available to the caller. -/
theorem divisionRegion {body : ChipBody} {l : Leaf} {e pin : Nat}
    (c : Block body (e,pin+510) l.validInput (fun _ => True)) (qPin : l.quotient=⟨pin,255⟩)
    (rPin : l.remainder=⟨pin+255,255⟩) (pos : 0<pin)
    (w : Witness) (one : w 0=true) (n : Nat) (operand : ∀ z, Agree pin w z → l.lhs z=n)
    (fits : n/pallas<2^255) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree c.stop.2 v z →
      Segment body z e c.stop.1 ∧ ResidueSplit.word z pin 255=n/pallas ∧ ResidueSplit.word z (pin+255) 255=n%pallas := by
  let q := n/pallas
  let r := n%pallas
  have roomR : r<pallas := Nat.mod_lt n (by decide)
  let u := install w pin q
  let a := install u (pin+255) r
  have ku : Agree pin w u := install_keep w pin q
  have ka : Agree (pin+255) u a := install_keep u (pin+255) r
  have wa := agree_trans ku (agree_lower ka (by omega : pin≤pin+255))
  have vals (z : Witness) (ext : Agree (pin+510) a z) :
      ResidueSplit.word z pin 255=q ∧ ResidueSplit.word z (pin+255) 255=r :=
    ⟨writtenWord (agree_trans ka (agree_lower ext (by omega))) fits,
      writtenWord (show Agree ((pin+255)+255) a z from ext) (roomR.trans (by decide : pallas<2^255))⟩
  have good (z : Witness) (ext : Agree (pin+510) a z) : l.validInput z := by
    obtain ⟨qz,rz⟩ := vals z ext
    have prod := operand z (agree_trans wa (agree_lower ext (by omega)))
    constructor
    · change l.lhs z=pallas*l.quotient.read z+l.remainder.read z
      rw [prod,qPin,rPin]; change n=pallas*ResidueSplit.word z pin 255+ResidueSplit.word z (pin+255) 255
      rw [qz,rz];exact (Nat.div_add_mod n pallas).symm
    · rw [rPin];change ResidueSplit.word z (pin+255) 255<pallas;rw [rz];exact roomR
  obtain ⟨v,kv,accepted⟩ := c.run a ((wa 0 pos).symm.trans one) good
  refine ⟨v,agree_trans wa (agree_lower kv (by change pin≤pin+510;omega)),fun z ext => ?_⟩
  exact ⟨(accepted z ext).1,vals z (agree_trans kv (agree_lower ext c.pins))⟩

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
