import Checks
import Privacy.RSEndToEnd
import Privacy.RSReduction

#check Ironwood.Boundary.RSM2.privacy
run_cmd auditAxioms [
  ``Ironwood.Boundary.Placement.Checked.rsInstall,
  ``Ironwood.Boundary.Placement.Checked.rsMasked,
  ``Ironwood.Privacy.RS.Tape.between,
  ``Ironwood.Privacy.RS.Concrete.Plan.privacy,
  ``Ironwood.Privacy.RS.Concrete.Plan.false_accept,
  ``Ironwood.Privacy.RS.Concrete.Plan.private_release,
  ``Ironwood.Privacy.RS.Concrete.Reduction.pass,
  ``Ironwood.Privacy.RS.Concrete.Reduction.release,
  ``Ironwood.Boundary.RSM2.privacy,
  ``Ironwood.Privacy.RS.Tape.line,
  ``Ironwood.Privacy.RS.Blocks.checked,
  ``Ironwood.Privacy.RS.Blocks.pass,
  ``Ironwood.Privacy.RS.Sender.replay]
