-- Written by formal/extract from src/iso19111/introsort.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.introsort.THRESHOLD {α : Type} [Num α] : Int :=
  (16 : Int)

end ProjModel
