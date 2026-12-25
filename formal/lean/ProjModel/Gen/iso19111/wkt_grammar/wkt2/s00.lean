-- Written by formal/extract from src/iso19111/wkt_grammar/wkt2.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_grammar.wkt2.END_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "”"

@[nospecialize] def Gen.iso19111.wkt_grammar.wkt2.EOF {α : Type} [Num α] : Int :=
  (-1 : Int)

@[nospecialize] def Gen.iso19111.wkt_grammar.wkt2.START_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "“"

end ProjModel
