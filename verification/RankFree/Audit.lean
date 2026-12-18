import Checks
import RankFree.Availability
import RankFree.Replay
import RankFree.Fresh

/-! RSM4 single-attempt privacy and typed outer protocol. -/
namespace Review.LinkShear
run_cmd auditAxioms [``valid, ``failure, ``privacy, ``refusal, ``fieldLoss, ``knowledge,
  ``Honest.uniform, ``Honest.replay, ``Honest.draws, ``Ironwood.Composition.Adaptive.controlAt]
end Review.LinkShear
