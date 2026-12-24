-- Written by formal/extract from src/api/catalog.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.api.crs

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.api.catalog

inductive CatalogKind where
  | Geographic2D
  | Geographic3D
  | Geocentric
  | Projected
  | DerivedProjected
  | Vertical
  | Compound
  | Engineering
  | Other
deriving Inhabited, Repr, DecidableEq
def CatalogKind.toIdx : CatalogKind → Int
  | .Geographic2D => 0
  | .Geographic3D => 1
  | .Geocentric => 2
  | .Projected => 3
  | .DerivedProjected => 4
  | .Vertical => 5
  | .Compound => 6
  | .Engineering => 7
  | .Other => 8

def CatalogKind.from_type_name {α : Type} [Num α] (name : String) : Gen.api.catalog.CatalogKind :=
  match name with | "geographic 2D" => Gen.api.catalog.CatalogKind.Geographic2D | "geographic 3D" => Gen.api.catalog.CatalogKind.Geographic3D | "geocentric" => Gen.api.catalog.CatalogKind.Geocentric | "projected" => Gen.api.catalog.CatalogKind.Projected | "derived projected" => Gen.api.catalog.CatalogKind.DerivedProjected | "vertical" => Gen.api.catalog.CatalogKind.Vertical | "compound" => Gen.api.catalog.CatalogKind.Compound | "engineering" => Gen.api.catalog.CatalogKind.Engineering | _ => Gen.api.catalog.CatalogKind.Other

structure CrsEntry (α : Type) where
  authority : String
  code : String
  name : String
  kind : Gen.api.catalog.CatalogKind
  deprecated : Bool
  area_name : (Option String)
  area_of_use : (Option (Gen.api.crs.BBox α))
deriving Inhabited

inductive DeprecatedCrs where
  | Exclude
  | Include
deriving Inhabited, Repr, DecidableEq
def DeprecatedCrs.toIdx : DeprecatedCrs → Int
  | .Exclude => 0
  | .Include => 1

end Gen.api.catalog

end ProjModel
