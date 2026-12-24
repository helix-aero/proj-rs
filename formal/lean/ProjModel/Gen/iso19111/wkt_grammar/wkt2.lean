-- Written by formal/extract from src/iso19111/wkt_grammar/wkt2.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.wkt_grammar.wkt2.END_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "”"

def Gen.iso19111.wkt_grammar.wkt2.EOF {α : Type} [Num α] : Int :=
  (-1 : Int)

def Gen.iso19111.wkt_grammar.wkt2.START_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "“"

end ProjModel
