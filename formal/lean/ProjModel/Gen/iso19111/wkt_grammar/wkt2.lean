-- Written by formal/extract from src/iso19111/wkt_grammar/wkt2.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.wkt_grammar.wkt2

def END_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "”"

def EOF {α : Type} [Num α] : Int :=
  (-1 : Int)

def START_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "“"

end Gen.iso19111.wkt_grammar.wkt2

end ProjModel
