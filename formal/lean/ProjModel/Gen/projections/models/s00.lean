-- Written by formal/extract from src/projections/models/mod.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.cdn_name {α : Type} [Num α] (name : String) : (Option String) := do
  let t'1 ← Rs.stripPrefix name (Rs.pStr "https://cdn.proj.org/")
  let rest := t'1
  if (((rest.isEmpty = true) ∨ ((Rs.contains rest (Rs.pChar '/')) = true)) ∨ ((Rs.contains rest (Rs.pChar '\\')) = true)) ∨ ((Rs.contains rest (Rs.pChar '?')) = true) then
    return (← none)
  some rest

end ProjModel
