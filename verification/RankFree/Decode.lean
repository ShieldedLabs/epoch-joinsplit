import RankFree.ShearedCode
import Review.Proof.Backward

/-! Decode in the ordinary basis. Only the column used for support
and the decoded lanes need to change basis. The scalar is a circuit
input, so the same extractor works for every adversarial choice. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Outer DriftLab Binary Privacy.RS.Query.Fold Privacy.RS.Offline
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {s : Schedule} {i : Fin 13} (t : Fin s.queries ↪ Pivot i)
    (fit : fitsSource t s.queries) (c : RS.Code s F)
    {U : Type} {l : U → Commitment.History} {g : Bank U}
    (z : U → F) (w : U → s.Word F) (p : U → Path F s.shape.depth 0)
    (h : U → Table F s.shape.m 0)

private theorem restore (a : F) (q : Polynomial F) :
    (code t fit a c).restore q = shear t fit a (c.restore q) := by
  have neg : -a = a := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)
  unfold RS.Code.restore
  split
  · change shear t fit (-a) _ = _
    rw [neg]; rfl
  · exact (map_zero (changeBasis t fit a)).symm

private def child (x : U) : Table F s.shape.m 0 := fun j => shear t fit (z x) (h x j)

private theorem answer (x : U) (j : Bits s.shape.depth) :
    Stage.answer (code t fit (z x) c) w p h x j =
      shear t fit (z x) (Stage.answer c w p (child t fit z h) x j) := by
  unfold Stage.answer Coding.Decode.batch RS.Code.read Coding.Decode.column
  exact restore t fit c (z x) _

private theorem transform (a : Cost l g z 0) (v : U → s.Column F)
    (inputs : ∀ j, Cost l g (fun x => v x j) 0) :
    Cost l g (fun x => shear t fit (z x) (v x)) (2^s.shape.m) := by
  refine Cost.gather (n := 1) (fun j => ?_) (by simp [Bits])
  have tap : Cost l g (fun x => padded (s := s) (readTaps t fit (v x)) j) 0 := by
    unfold padded
    split
    · exact inputs _
    · exact .fixed _
  exact (a.fma tap (inputs j)).rewrite fun x => add_comm _ _

def price (s : Schedule) :=
  2^s.shape.m + (Stage.price s + 2^s.shape.depth * 2^s.shape.m)

theorem run (bound : 2^s.shape.m + s.positions < 2^32)
    (read : ∀ i f, (f = (fun _ : Cube s.shape.depth F => (1 : F)) ∨ ∃ j, f = fun v => v j) →
      Cost l g (fun x => Tree.view f (w x i)) 20000)
    (scalar : Cost l g z 0) (path : Cost l g p 0)
    (table : ∀ j, Cost l g (fun x => h x Fin.elim0 j) 0) :
    Cost l g (fun x => Stage.answer (code t fit (z x) c) w p h x) (price s) := by
  refine (transform t fit z scalar (fun x => h x Fin.elim0) table).use ?_
  intro g₁ u col
  have decoded := Stage.run c w p (child t fit z h) bound
    (fun i f e => (read i f e).more u) (path.more u) (fun j => col.atIdx j)
  refine decoded.use ?_
  intro g₂ v lanes
  refine Cost.gather (n := 2^s.shape.m) (fun j => ?_) (by simp [Bits])
  exact (transform t fit z (scalar.more (u.trans v)) _ (lanes.atIdx j).atIdx).rewrite
    fun x => (answer t fit c z w p h x j).symm

namespace Decoder
open Outer.Family Online Commitment
open Backward (trees)
set_option maxHeartbeats 1200000

variable {U : Type} (l : U → History) (z : U → Exits) (a : U → F)

def middle (x : U) := Stage.answer (setup (a x)).second (fun x => (trees l z x).second)
  (fun x => (z x).second) (fun x => (Link.splitColumn F 5 7).symm (Backward.last l z x)) x
def table (x : U) := Stage.answer (setup (a x)).first (fun x => (trees l z x).first)
  (fun x => (z x).first) (fun x => (Link.splitColumn F 4 12).symm (middle l z a x)) x

def price := Stage.price Third.schedule + (LinkShear.price Second.schedule + LinkShear.price First.schedule)

theorem cost {g : Bank U} (scalar : Cost l g a 0)
    (root : Cost l g (fun x => (z x).a) 0) (b : Cost l g (fun x => (z x).b) 0)
    (c : Cost l g (fun x => (z x).c) 0) (p : Cost l g (fun x => (z x).first) 0)
    (q : Cost l g (fun x => (z x).second) 0) (r : Cost l g (fun x => (z x).third) 0)
    (t : Cost l g (fun x => (z x).column) 0) : Cost l g (table l z a) price := by
  have h : Cost l g (Backward.last l z) (Stage.price Third.schedule) := by
    unfold Backward.last
    apply Stage.run _ _ _ _ (by decide) _ r
    · exact fun j => (t.atIdx Fin.elim0).atIdx j
    · exact fun i f h => (Tree.read 2 5 8 rfl 17 i c f h).pad (by decide)
  refine h.use ?_
  intro g₁ u v
  have h' : Cost l g₁ (middle l z a) (LinkShear.price Second.schedule) := by
    unfold middle
    apply run second secondLow RS.secondary a _ _ _ (by decide) _ (scalar.more u) (q.more u)
    · exact fun j => (v.atIdx (fun i => j (Fin.castAdd 7 i))).atIdx (fun k : Fin 7 => j (Fin.natAdd 5 k))
    · exact fun i f h => (Tree.read 1 4 4 rfl 18 i (b.more u) f h).pad (by decide)
  refine h'.use ?_
  intro g₂ w y
  unfold table
  apply run first firstFits RS.primary a _ _ _ (by decide) _ (scalar.more (u.trans w)) (p.more (u.trans w))
  · exact fun j => (y.atIdx (fun i => j (Fin.castAdd 12 i))).atIdx (fun k : Fin 12 => j (Fin.natAdd 4 k))
  · exact fun i f h => (Tree.read 0 4 4 rfl 20 i (root.more (u.trans w)) f h).pad (by decide)

theorem small : price + 32768 ≤ 2^54 := by decide +kernel

end Decoder
end Review.LinkShear
