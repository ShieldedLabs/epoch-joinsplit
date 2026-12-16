import Proofs.Transaction.Membership.HashWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased RecoveryJoinSplit

private def localNode (cmx : Base) (i : Input) (n k : Nat) : Bool :=
  let cur := nodesFor cmx i n
  let sib := i.siblings (Fin.ofNat 32 n)
  if k<256 then byteBitAt cur k
  else if k<512 then byteBitAt sib (k-256)
  else byteBitAt (if i.position.getLsbD n then sib else cur) (k-512)

def pathInputs (cmx : Base) (i : Input) (anchor : Digest) (p : Nat) : Bool :=
  if p=0 then true else if p<256 then cmx.val.testBit (p-1)
  else if p<511 then i.rho.val.testBit (p-256)
  else if p<575 then i.value.getLsbD (p-511)
  else if p<831 then byteBitAt anchor (p-575)
  else if p<863 then i.position.getLsbD (p-831)
  else if p<897 then false
  else localNode cmx i ((p-897)/768) ((p-897)%768)

structure PathValues (w : Nat → Bool) (cmx : Base) (i : Input) (anchor : Digest) : Prop where
  unit : w 0=true
  cm : ∀ k : Fin 255, w (1+k.val)=cmx.val.testBit k.val
  rho : ∀ k : Fin 255, w (256+k.val)=i.rho.val.testBit k.val
  amount : ∀ k : Fin 64, w (511+k.val)=i.value.getLsbD k.val
  root : ∀ k : Fin 256, w (575+k.val)=byteBitAt anchor k.val
  dir : ∀ j : Fin 32, w (direction j.val)=i.position.getLsbD j.val
  current : ∀ (j : Fin 33) (k : Fin 256), w (node j.val+k.val)=byteBitAt (nodesFor cmx i j.val) k.val
  adjacent : ∀ (j : Fin 32) (k : Fin 256), w (sibling j.val+k.val)=byteBitAt (i.siblings j) k.val
  selected : ∀ (j : Fin 32) (k : Fin 256), w (left j.val+k.val)=
    byteBitAt (if i.position.getLsbD j.val then i.siblings j else nodesFor cmx i j.val) k.val

private theorem span {z : Nat → Bool} {cmx : Base} {i : Input} {a : Digest}
    (keep : Reduction.Agree 25729 (pathInputs cmx i a) z) (j k : Nat) (hk : k<768) (endPin : node j+k<25729) :
    z (node j+k)=localNode cmx i j k := by
  rw [←keep _ endPin]
  have rel : node j+k-897=k+768*j := by dsimp [node];omega
  simp only [pathInputs,ite_eq_right (show node j+k≠0 by dsimp [node];omega),
    ite_eq_right (show ¬node j+k<256 by dsimp [node];omega),ite_eq_right (show ¬node j+k<511 by dsimp [node];omega),
    ite_eq_right (show ¬node j+k<575 by dsimp [node];omega),ite_eq_right (show ¬node j+k<831 by dsimp [node];omega),
    ite_eq_right (show ¬node j+k<863 by dsimp [node];omega),ite_eq_right (show ¬node j+k<897 by dsimp [node];omega),
    rel,Nat.add_mul_div_left _ _ (by decide : 0<768),Nat.div_eq_of_lt hk,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]

theorem pathValues {z : Nat → Bool} {cmx : Base} {i : Input} {a : Digest}
    (keep : Reduction.Agree 25729 (pathInputs cmx i a) z) : PathValues z cmx i a := by
  refine ⟨(keep 0 (by decide)).symm,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    rw [←keep _ (by omega)]
    simp [pathInputs,show 1+k.val<256 by omega]
  · intro k
    rw [←keep _ (by omega)]
    simp [pathInputs,show 256+k.val<511 by omega]
  · intro k
    rw [←keep _ (by omega)]
    simp [pathInputs,show 511+k.val<575 by omega,show ¬511+k.val<256 by omega]
  · intro k
    rw [←keep _ (by omega)]
    simp [pathInputs,show 575+k.val<831 by omega,show ¬575+k.val<256 by omega,show ¬575+k.val<511 by omega]
  · intro j
    rw [←keep _ (by dsimp [direction];omega)]
    simp [pathInputs,direction,show 831+j.val<863 by omega,show ¬831+j.val<256 by omega,
      show ¬831+j.val<511 by omega,show ¬831+j.val<575 by omega]
  · intro j k
    rw [span keep _ _ (by omega) (by dsimp [node];omega)]
    simp [localNode,k.isLt]
  · intro j k
    rw [sibling,Nat.add_assoc,span keep _ _ (by omega) (by dsimp [node];omega)]
    simp [localNode,show 256+k.val<512 by omega]
  · intro j k
    rw [left,Nat.add_assoc,span keep _ _ (by omega) (by dsimp [node];omega)]
    simp [localNode,show ¬512+k.val<256 by omega]

end Ironwood.R1CS.Circuit.JoinSplit.Path
