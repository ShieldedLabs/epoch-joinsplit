import Review.Payload
import Review.Proof.Backward

noncomputable section
namespace Review.Output
open Payload Ironwood R1CS Circuit JoinSplit NoteInput PositionalPorts
open RecoveryJoinSplit
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

abbrev Pins := ℕ → Bool
def seq (w : Pins) (p n : ℕ) : Bits n := fun i => w (p+i.val)
def block (w : Pins) (p : ℕ) : Block := fun i => seq w (p+8*i.val) 8
def xy (w : Pins) (s : PrivatePoint.Site) : XY := (seq w s.x 255,seq w s.y 255)
def data (w : Pins) (s : PrivatePoint.Site) (r v : ℕ) : Note := (xy w s,block w r,seq w v 64)
def spent (w p : Pins) : Spent :=
  (data w VariableBase.inputGd NoteInput.input.seed NoteInput.input.value,
   w 766,seq w NoteInput.input.rho 255,fun i => p (Path.direction i.val),
   fun i => block p (Path.sibling i.val))
def created (w : Pins) : Created := (data w outputGd output.seed output.value,xy w outputPk)

def read {n} (g : RootGroups) (W : Witness n) : Data :=
  (block (g.keys.pinVal W 0) 1,
   fun j => spent (g.input.pinVal W j.val) (g.path.pinVal W j.val),
   fun j => created (g.output.pinVal W j.val))

theorem le_seq (w : Pins) (p n : ℕ) :
    Payload.le (seq w p n) = PackedAdder.decode w (PackedAdder.consecutive p) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [PackedAdder.decode_bit _ _ hi]
  simp only [Payload.le,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some,
    seq,PackedAdder.consecutive,PackedAdder.parity]
  cases w (p+i) <;> rfl

theorem decode_point (w : Pins) (s : PrivatePoint.Site) :
    point (xy w s) = s.point w := by
  simp only [point,xy,coord,le_seq]
  rfl

theorem decode {n} (g : RootGroups) (W : Witness n) :
    unpack (read g W) = TransferProof.transfer g W := by
  simp only [unpack,read,Payload.input,spent,created,note,data,decode_point,coord,le_seq]
  rfl

variable {U : Type} {l : U → Commitment.History} {g : Bank U}

private theorem array {A : Type} {n k} {a : U → Fin n → A}
    (p : ∀ i, Cost l g (fun x => a x i) k) : Cost l g a (n*k) := Cost.gather p (by simp)

def Ready (l : U → Commitment.History) (g : Bank U) (w : U → Pins) :=
  ∀ i, Cost l g (fun x => w x i) 1

private theorem rangeCost {w : U → Pins} (hw : Ready l g w) (p n : ℕ) :
    Cost l g (fun x => seq (w x) p n) n :=
  Cost.gather (fun i => hw (p+i.val)) (by simp)

private theorem blockCost {w : U → Pins} (hw : Ready l g w) (p : ℕ) :
    Cost l g (fun x => block (w x) p) (32*8) :=
  array fun i => rangeCost hw (p+8*i.val) 8

private theorem pointCost {w : U → Pins} (hw : Ready l g w) (s : PrivatePoint.Site) :
    Cost l g (fun x => xy (w x) s) (255+255) :=
  (rangeCost hw s.x _).pair (rangeCost hw s.y _)

private theorem noteCost {w : U → Pins} (hw : Ready l g w) (s : PrivatePoint.Site) (r v : ℕ) :
    Cost l g (fun x => data (w x) s r v) (510+(256+64)) :=
  (pointCost hw s).pair ((blockCost hw r).pair (rangeCost hw v _))

theorem cost {n : ℕ} {W : U → Witness n} (groups : RootGroups)
    (pin : ∀ (c : ChipGroup) i, Ready l g (fun x => c.pinVal (W x) i)) :
    Cost l g (fun x => read groups (W x)) 32768 := by
  have first (j : Fin 2) : Cost l g
      (fun x => spent (groups.input.pinVal (W x) j.val) (groups.path.pinVal (W x) j.val))
      (830+(1+(255+(32*1+32*256)))) := by
    have a := pin groups.input j.val
    have b := pin groups.path j.val
    exact (noteCost a _ _ _).pair ((a 766).pair ((rangeCost a _ _).pair
      ((array fun i : Fin 32 => b (Path.direction i.val)).pair
       (array fun i : Fin 32 => blockCost b (Path.sibling i.val)))))
  have second (j : Fin 2) : Cost l g
      (fun x => created (groups.output.pinVal (W x) j.val)) (830+510) := by
    have a := pin groups.output j.val
    exact (noteCost a _ _ _).pair (pointCost a _)
  exact ((blockCost (pin groups.keys 0) 1).pair
    ((array first).pair (array second))).pad (by decide)

end Review.Output
