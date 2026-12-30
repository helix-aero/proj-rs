-- Written by formal/extract from src/iso19111/buildop/transformations.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.transformations.transformation_name {α : Type} [Num α] (source : String) (target : String) : String :=
  "Transformation from " ++ source ++ " to " ++ target

inductive Gen.iso19111.buildop.transformations.HelmertDomain where
  | Geocentric
  | Geographic2D
  | Geographic3D
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.buildop.transformations.HelmertDomain.toIdx : Gen.iso19111.buildop.transformations.HelmertDomain → Int
  | .Geocentric => 0
  | .Geographic2D => 1
  | .Geographic3D => 2

@[nospecialize] def Gen.iso19111.buildop.transformations.HelmertDomain.pick {α : Type} [Num α] (self : Gen.iso19111.buildop.transformations.HelmertDomain) (geocentric : Int) (geographic_2d : Int) (geographic_3d : Int) : Int :=
  match self with | Gen.iso19111.buildop.transformations.HelmertDomain.Geocentric => geocentric | Gen.iso19111.buildop.transformations.HelmertDomain.Geographic2D => geographic_2d | Gen.iso19111.buildop.transformations.HelmertDomain.Geographic3D => geographic_3d

@[nospecialize] def Gen.iso19111.buildop.transformations.YEAR {α : Type} [Num α] : α :=
  (31556925.445 : α)

end ProjModel
