-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.niche.is_iso_8601 {α : Type} [Num α] (text : String) : Bool :=
  (Option.map (fun (ch : Char) => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars text) 0)).getD false

end ProjModel
