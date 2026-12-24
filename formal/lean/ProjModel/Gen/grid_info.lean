-- Written by formal/extract from src/grid_info.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.grid_info.ELASTICITY {α : Type} [Num α] : Int :=
  (10 : Int)

structure Gen.grid_info.GridKey where
  name : String
  network : Bool
  known : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.grid_info.GridInfoCache where
  entries : (Array (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup))
deriving Inhabited, Repr, DecidableEq

def Gen.grid_info.MAX_SIZE {α : Type} [Num α] : Int :=
  (128 : Int)

end ProjModel
