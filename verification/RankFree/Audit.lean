import Checks
import RankFree.Availability
import RankFree.Knowledge

/-! RSM4 single-attempt privacy and typed outer knowledge. -/
namespace Review.LinkShear
run_cmd auditAxioms [``valid, ``failure, ``privacy, ``refusal, ``fieldLoss, ``knowledge,
  ``Ironwood.Composition.Adaptive.controlAt]
end Review.LinkShear
