import Lean.Elab.Command
import Lean.Util.CollectAxioms

-- Fail closed if an external template, proof hole or native oracle slips in.
def auditAxioms (decls : List Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  for decl in decls do
    let deps ← Lean.collectAxioms decl
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
    Lean.logInfo m!"{decl} depends on {deps.toList}"
