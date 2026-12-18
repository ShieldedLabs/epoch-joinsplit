import Privacy.Propagation

namespace Ironwood.Privacy.RS.Query.Fold
open Concrete
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {p : Plan} {s : Outer.Schedule} {d : ℕ} {c : Coins s} {t : Input s}

def depth (d : ℕ) {s : Outer.Schedule} (k : Fin s.shape.depth) :=
  d + (s.shape.depth - (k.val+1))

set_option maxHeartbeats 800000 in
theorem current (a : AtStage p d c t) (w : Masks) (k : Fin s.shape.depth) :
    Matches p w (depth (s := s) d k) (atDepth t c.r (k.val+1) k.isLt) := by
  cases a <;> fin_cases k <;> repeat' apply down
  all_goals first | exact start p w | exact middle p w | exact last p w

end Ironwood.Privacy.RS.Query.Fold
