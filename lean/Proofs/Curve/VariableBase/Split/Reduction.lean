import Proofs.Curve.VariableBase.Split.Scalar
import Proofs.Arithmetic.Reduction.Witness
import Proofs.Arithmetic.Binary.ForwardGates

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit.Writer
open PackedAdder Reduction BinaryWords
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
attribute [local irreducible] recipe

def Trace (b : ChipBody) (w : Nat → Bool) (s : BinaryWords.Cursor) :=
  520 ≤ s.pin ∧ ∃ u, Agree 520 w u ∧ ∀ z, Agree s.pin u z → PrefixHolds b z s.gate

def forward (b : ChipBody) (s t : BinaryWords.Cursor) :=
  decide (s.gate≤t.gate ∧ s.pin+(t.gate-s.gate)=t.pin) && Forward.check b s.gate s.pin (t.gate-s.gate)

theorem Trace.next {b w s t} (h : Trace b w s) (ok : forward b s t) : Trace b w t := by
  simp only [forward,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lo,eq⟩,ok⟩ := ok
  obtain ⟨space,u,ku,prev⟩ := h
  obtain ⟨v,kv,done⟩ := Forward.complete ok u
  rw [eq] at done
  refine ⟨by omega,v,agree_trans ku (agree_lower kv space),fun z ext i hi => ?_⟩
  by_cases early : i<s.gate
  · exact prev _ (agree_trans kv (agree_lower ext (by omega))) i early
  · exact (show s.gate+(i-s.gate)=i by omega) ▸ done z ext _ (by omega)

def after (s : BinaryWords.Cursor) : BinaryWords.Cursor :=
  let d := BinaryReduction.finishFor p s.pin s.gate
  ⟨d.gate+767,d.pin+256⟩

def division (b : ChipBody) (s : BinaryWords.Cursor) (data : Bus) :=
  decide (data.size≤509) && (List.range 510).all (fun i => (bit data i).all (·<s.pin)) &&
    BinaryReduction.checkFor b p s.pin s.gate data

private theorem writeQR (u : Nat → Bool) (a q r : Nat) (hq : q<2^255) (hr : r<2^255) :
    ∃ v, Agree a u v ∧ ∀ z, Agree (a+510) v z →
      BinaryReduction.number z a=q ∧ BinaryReduction.number z (a+255)=r := by
  let x := install u a q
  let y := install x (a+255) r
  refine ⟨y,agree_trans (install_keep u a q) (agree_lower (install_keep x (a+255) r) (by omega)),fun z ext => ?_⟩
  have old := agree_trans (install_keep x (a+255) r) (agree_lower ext (by omega))
  unfold BinaryReduction.number
  rw [installed (p:=a) (n:=255) old,installed (p:=a+255) (n:=255) ext,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

theorem Trace.reduce {b w s data} (h : Trace b w s) (unit : w 0=true) (ok : division b s data) :
    Trace b w (after s) := by
  simp only [division,BinaryReduction.checkFor,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨size,inputs,ops,coeff,_,recon,canon⟩ := ok
  obtain ⟨space,u,ku,old⟩ := h
  let q := value u data/p
  let r := value u data%p
  have hq : q < 2^255 := (Nat.div_lt_iff_lt_mul (by decide : 0<p)).mpr
    ((value_lt u data).trans_le ((Nat.pow_le_pow_right (by decide) size).trans (by decide)))
  have small : p ≤ 2^255 := by decide
  have hr : r < p := Nat.mod_lt _ (by decide)
  obtain ⟨v,kv,nums⟩ := writeQR u s.pin q r hq (hr.trans_le small)
  let init := BinaryReduction.start s.pin s.gate
  let d := BinaryReduction.finishFor p s.pin s.gate
  have pos : 0<s.pin := by omega
  have one := (kv 0 pos).symm.trans ((ku 0 (by decide)).symm.trans unit)
  have initOk (z) (ext : Agree init.pin v z) : Valid init z q r ∧ PrefixHolds b z init.gate := by
    obtain ⟨a,c⟩ := nums z ext
    exact ⟨a ▸ c ▸ BinaryReduction.validStart z s.pin s.gate,
      old _ (agree_trans kv (agree_lower ext (show s.pin≤s.pin+510 by omega)))⟩
  obtain ⟨m,km,more⟩ := extend_ops hq (hr.trans_le small) (recipe p 255) init v one
    (show 0<s.pin+510 by omega) ops initOk
  have sizeD : s.pin+510≤d.pin := pin_grows (recipe p 255) init
  have km' : Agree (s.pin+510) v m := km
  have vm := nums m km'
  have mOne := (km' 0 (by omega)).symm.trans one
  obtain ⟨n,kn,last⟩ := Canonical.complete canon m mOne sizeD r vm.2 hr small
  have keep : Agree s.pin u n := agree_trans kv (agree_lower
    (agree_trans km' (agree_lower kn sizeD)) (by omega))
  change Trace b w ⟨d.gate+767,d.pin+256⟩
  refine ⟨show 520≤d.pin+256 by omega,n,agree_trans ku (agree_lower keep space),fun z ext i hi => ?_⟩
  change i<d.gate+767 at hi
  have mz : Agree d.pin m z := agree_trans kn (agree_lower ext (Nat.le_add_right ..))
  obtain ⟨regs,prev⟩ := more z mz
  by_cases early : i<d.gate
  · exact prev i early
  by_cases middle : i<d.gate+510
  · let k := i-d.gate
    have hk : k<510 := by dsimp [k];omega
    have gate := List.all_eq_true.mp recon k (List.mem_range.mpr hk)
    rw [show i=d.gate+k by dsimp [k];omega]
    apply (gateAt_iff gate z).mpr
    have mem : lastReg d ∈ d.regs := BinaryReduction.member _ init (show 0<3 by decide)
    have out : parity z ((lastReg d).bit k)=(p*q+r).testBit k := by
      rw [regs _ mem]
      rw [Reg.val,show (lastReg d).coeff=⟨p,1⟩ from coeff,Linear.eval,Nat.one_mul]
    have uz : Agree s.pin u z := agree_trans keep (agree_lower ext (show s.pin≤d.pin+256 by omega))
    have inp := Forward.stable uz _ (List.all_eq_true.mp inputs k (List.mem_range.mpr hk))
    have eq : p*q+r=value u data := Nat.div_add_mod _ _
    change (_ && parity z (bit data k ++ (lastReg d).bit k))=false
    rw [parity_append,out,eq,bit_value,inp,Bool.xor_self,Bool.and_false]
  · exact (show d.gate+510+(i-(d.gate+510))=i by omega) ▸ last z ext _ (by omega)

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit.Writer
