import Checks
import RankFree.Availability
import RankFree.Recovery
import RankFree.Extract

/-! RSM4 single-attempt privacy and typed outer protocol. -/
namespace Review.LinkShear
run_cmd auditAxioms [``valid, ``failure, ``privacy, ``refusal, ``fieldLoss, ``knowledge,
  ``Honest.uniform, ``Honest.replay, ``Honest.draws, ``Honest.refusal, ``Honest.completeness, ``Honest.recovery,
  ``Recovery.sound, ``Recovery.load, ``Ironwood.Composition.Adaptive.controlAt]
end Review.LinkShear
