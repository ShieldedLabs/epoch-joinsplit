import Rust.StageOpening
import Ironwood.Outer.Profile

/-! Check the three extracted descriptors. Rust visits the fresh counts
in wire order. The game indexes them by folds remaining after the draw. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std
open epoch_joinsplit epoch_joinsplit.outer.encoder.domain
open DriftLab Binary Ironwood.Outer
open Ironwood.Boundary Simulator.Flow
set_option maxHeartbeats 650000

def encoder (j : Fin 3) (d : Domain) : outer.encoder.Encoder :=
  ⟨outer.STAGES.val[j.val]'(by rw [Array.property]; exact j.isLt),
    U16.ofNatCore j.val (by have := j.isLt; change j.val < 65536; omega),d⟩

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

theorem first (d : Domain) :
    Descriptor (encoder 0 d) Outer.First.schedule 4 Commitment.LaneCodec.first := by
  unfold encoder outer.STAGES
  refine ⟨⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,by decide,by decide,room (by decide)⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem second (d : Domain) :
    Descriptor (encoder 1 d) Second.schedule 4 Commitment.LaneCodec.second := by
  unfold encoder outer.STAGES
  refine ⟨⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,by decide,by decide,room (by decide)⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem third (d : Domain) :
    Descriptor (encoder 2 d) Third.schedule 8 Commitment.LaneCodec.third := by
  unfold encoder outer.STAGES
  refine ⟨⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,by decide,by decide,room (by decide)⟩,
    rfl,rfl,rfl,rfl,rfl⟩

end Ironwood.Verifier.Rust.Stage
