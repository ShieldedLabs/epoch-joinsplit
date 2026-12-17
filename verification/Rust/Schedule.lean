import Rust.StageOpening
import Rust.Domain
import Ironwood.Outer.Profile

/-! Check the three extracted descriptors. Rust visits the fresh counts
in wire order. The game indexes them by folds remaining after the draw. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std WP
open epoch_joinsplit epoch_joinsplit.outer.encoder.domain
open DriftLab Binary Ironwood.Outer
open Ironwood.Boundary Simulator.Flow
set_option maxHeartbeats 650000

def shapeAt (j : Fin 3) : outer.Stage :=
  outer.STAGES.val[j.val]'(by rw [Array.property]; exact j.isLt)

def tag (j : Fin 3) : U16 :=
  U16.ofNatCore j.val (by have := j.isLt; change j.val < 65536; omega)

structure Descriptor (code : outer.encoder.Encoder) (s : Outer.Schedule) (n : ℕ)
    (fmt : Commitment.Layout (Cube s.shape.depth Inner.GF128)) : Prop extends Parameters code s n where
  dimension : code.shape.k.val = 2^s.shape.m
  anchors : code.shape.anchors.val = s.shape.anchors
  foldBits : code.shape.fold_bits.val = s.shape.workBits
  fresh : code.shape.fresh.val.map (·.val) =
    List.ofFn (fun i : Fin s.shape.depth => s.shape.fresh (s.shape.depth-1-i.val))
  codec : layout toParameters = fmt

private theorem room {s : Outer.Schedule} (small : s.queries * Opening.stride s < 1024) :
    s.queries * Opening.stride s < Usize.max :=
  lt_trans small (by scalar_tac)

/-- The constructor establishes the schedule and every domain cell.
The proof of the descriptor is independent of the allocated table. -/
def Prepared (s : Outer.Schedule) (n : ℕ)
    (fmt : Commitment.Layout (Cube s.shape.depth Inner.GF128)) (code : outer.encoder.Encoder) :=
  Descriptor code s n fmt ∧ Native.Table s.shape.m s.logN code.domain

private theorem build (j : Fin 3) (s : Outer.Schedule) (n : ℕ)
    (fmt : Commitment.Layout (Cube s.shape.depth Inner.GF128))
    (lower : 6 ≤ s.shape.m) (fits : s.shape.m ≤ s.logN)
    (checked : ∀ d : Domain, Descriptor ⟨shapeAt j,tag j,d⟩ s n fmt) :
    outer.encoder.Encoder.new (tag j) (shapeAt j) ⦃ Prepared s n fmt ⦄ := by
  have p := checked ⟨alloc.vec.Vec.new _⟩
  have h : (shapeAt j).log_n.val = s.logN := p.height
  have bits : (shapeAt j).log_n.val < 32 := h.trans_lt p.small
  unfold outer.encoder.Encoder.new outer.Stage.n
  apply spec_bind (Native.powerOfTwo _ bits)
  intro size power
  rw [h] at power
  apply spec_bind (Native.Basis.domain power p.dimension lower fits p.small)
  intro d table
  exact (spec_ok _).mpr ⟨checked d,table⟩

theorem first : outer.encoder.Encoder.new (tag 0) (shapeAt 0)
    ⦃ Prepared Outer.First.schedule 4 Commitment.LaneCodec.first ⦄ := by
  apply build _ _ _ _ (by decide) (by decide)
  intro d
  unfold shapeAt outer.STAGES
  exact ⟨⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,by decide,by decide,room (by decide)⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem second : outer.encoder.Encoder.new (tag 1) (shapeAt 1)
    ⦃ Prepared Second.schedule 4 Commitment.LaneCodec.second ⦄ := by
  apply build _ _ _ _ (by decide) (by decide)
  intro d
  unfold shapeAt outer.STAGES
  exact ⟨⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,by decide,by decide,room (by decide)⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem third : outer.encoder.Encoder.new (tag 2) (shapeAt 2)
    ⦃ Prepared Third.schedule 8 Commitment.LaneCodec.third ⦄ := by
  apply build _ _ _ _ (by decide) (by decide)
  intro d
  unfold shapeAt outer.STAGES
  exact ⟨⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,by decide,by decide,room (by decide)⟩,
    rfl,rfl,rfl,rfl,rfl⟩

end Ironwood.Verifier.Rust.Stage
