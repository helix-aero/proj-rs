-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.proj_export.WKT_INDENT {α : Type} [Num α] : Int :=
  (4 : Int)

@[nospecialize] def Gen.proj.proj_export.has_crs_token {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let bare := (Rs.stripPrefix token (Rs.pChar '+')).getD token; decide (bare = "type=crs")))

end ProjModel
