-- Written by formal/extract from src/grid_info.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.grid_info

def ELASTICITY {α : Type} [Num α] : Int :=
  (10 : Int)

structure GridKey where
  name : String
  network : Bool
  known : Bool
deriving Inhabited, Repr, DecidableEq

def MAX_SIZE {α : Type} [Num α] : Int :=
  (128 : Int)

end Gen.grid_info

end ProjModel
