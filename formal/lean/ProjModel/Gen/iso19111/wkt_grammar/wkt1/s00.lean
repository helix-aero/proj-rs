-- Written by formal/extract from src/iso19111/wkt_grammar/wkt1.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_grammar.wkt1.EOF {α : Type} [Num α] : Int :=
  (-1 : Int)

end ProjModel
