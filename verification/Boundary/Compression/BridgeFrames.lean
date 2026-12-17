import Boundary.Compression.Matched

/-! The bridge follows the final Frobenius draw. There are no full
absorption blocks between these squeezes. The next CV always comes
from counter zero, including before reading the long weight array. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Bridge
open Ironwood.Inner Security FieldStream Verifier.Query Commitment DriftLab
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def pair (x y : GF128) : FiatShamir.Blake3.Block := ((LaneCodec.bits x,LaneCodec.bits y),(0,0))
def last (mu : GF128) (i : BitVec 64) : FiatShamir.Blake3.Block :=
  ((LaneCodec.bits mu,0),(0,i ++ (0 : BitVec 64)))

theorem pair_bytes (x y : GF128) : Entry.fields [x,y] = Entry.wire (pair x y) 4 := by
  rw [Entry.limbs _ (by decide)]
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
    Entry.fields,List.flatMap_cons,List.flatMap_nil,Entry.le128,List.append_assoc]
  rfl

theorem scalar_bytes (mu : GF128) : Entry.fields [mu] = Entry.wire (last mu 0) 2 := by
  rw [Entry.limbs _ (by decide)]
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
    Entry.fields,List.flatMap_cons,List.flatMap_nil,Entry.le128]
  rfl

private theorem high_zero : (0 : Limb) = (halves 0).2 := by
  apply Fin.ext
  rw [high]
  simp

theorem pack_pair (x y : GF128) : Channel.pack (Entry.fields [x,y]) = pair x y := by
  rw [pair_bytes]
  apply eight.symm_apply_eq.mpr
  funext i
  by_cases lt : i.val < 4
  · exact Entry.lane _ _ _ lt
  rw [Entry.pad _ _ _ (by omega)]
  have hi : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · rfl
  · exact high_zero
  · rfl
  · exact high_zero

theorem tag_one (mu : GF128) (i : BitVec 64) :
    Channel.tagged (Entry.fields [mu]) i = last mu i := by
  rw [scalar_bytes]
  apply eight.symm_apply_eq.mpr
  funext j
  by_cases lt : j.val < 2
  · rw [ite_eq_right (by omega),Entry.lane _ _ _ lt]
    have lo : j = 0 ∨ j = 1 := by omega
    rcases lo with rfl|rfl <;> simp [eight,last]
  rw [Entry.pad _ _ _ (by omega)]
  fin_cases j
  · contradiction
  · contradiction
  · rfl
  · exact high_zero
  · rfl
  · exact high_zero
  · change (0 : Limb) = (halves (i ++ (0 : BitVec 64))).1
    apply Fin.ext
    rw [Verifier.Query.low,BitVec.toNat_append_eq_mul_add]
    simp
  · change i.toFin = (halves (i ++ (0 : BitVec 64))).2
    apply Fin.ext
    rw [high,BitVec.toNat_append_eq_mul_add]
    simp

def respond (d : Digest) : FieldStream.Block := (d,Channel.pack [])
def resume (f : Channel.Table) (b : FieldStream.Block) := (f (key b 0)).1

def mix (f : Channel.Table) (b : FieldStream.Block) (x y : GF128) : FieldStream.Block :=
  (resume f b,pair x y)

def weights (f : Channel.Table) (b : FieldStream.Block) : FieldStream.Block :=
  respond (resume f b)

def mask (f : Channel.Table) (b : FieldStream.Block) (mu : GF128) (i : UInt32) :
    FieldStream.Block := (resume f b,last mu (i.toBitVec.setWidth 64))

theorem no_collision {f : Channel.Table} {a b : FieldStream.Block} {l : Commitment.History}
    (ok : Safe LaneCodec.iv l)
    (left : DriftLab.Log.lookup l (key a 0) = some (f (key a 0)))
    (right : DriftLab.Log.lookup l (key b 0) = some (f (key b 0))) :
    resume f a = resume f b ↔ a = b := by
  refine ⟨fun eq => ?_,by rintro rfl; rfl⟩
  have first := ok.here _ (DriftLab.Log.mem_of_lookup left)
  have second := ok.here _ (DriftLab.Log.mem_of_lookup right)
  change producer l (resume f a) = some (key a 0) at first
  change producer l (resume f b) = some (key b 0) at second
  rw [eq,second] at first
  exact congrArg Counters.blockOf (Option.some.inj first).symm

end Ironwood.Boundary.Simulator.Bridge
