-- Written by formal/extract from src/iso19111/buildop/transformations.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.buildop.transformations

def YEAR {α : Type} [Num α] : α :=
  (31556925.445 : α)

def empty_domain {α : Type} [Num α] : (Gen.iso19111.model.ObjectDomain α) :=
  ({ scope := none, area := none, south := none, west := none, north := none, east := none, vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

def transformation_name {α : Type} [Num α] (source : String) (target : String) : String :=
  "Transformation from {source} to {target}"

end Gen.iso19111.buildop.transformations

end ProjModel
