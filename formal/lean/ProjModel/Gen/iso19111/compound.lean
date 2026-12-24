-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.compound

def BALLPARK_VERTICAL_TRANSFORMATION {α : Type} [Num α] : String :=
  "ballpark vertical transformation"

inductive EndOfStep where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def EndOfStep.toIdx : EndOfStep → Int
  | .Source => 0
  | .Target => 1

def NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

def improves {α : Type} [Num α] (accuracy : α) (steps : Int) (best : (α × Int)) : Bool :=
  (decide (accuracy ≥ (0.0 : α))) && (((decide (best.1 < (0.0 : α))) || (decide (accuracy < best.1))) || ((decide (Num.eq accuracy best.1)) && (decide (steps < best.2))))

end Gen.iso19111.compound

end ProjModel
