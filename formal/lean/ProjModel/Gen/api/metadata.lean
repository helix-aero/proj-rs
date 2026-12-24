-- Written by formal/extract from src/api/metadata.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.version

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.api.metadata

structure DatabaseMetadata where
  layout_version : (Option (Int × Int))
  epsg_version : (Option String)
  proj_version : (Option String)
  proj_data_version : (Option String)
deriving Inhabited, Repr, DecidableEq

structure ProjVersion where
  major : Int
  minor : Int
  patch : Int
deriving Inhabited, Repr, DecidableEq

def proj_version {α : Type} [Num α] : Gen.api.metadata.ProjVersion :=
  ({ major := (Gen.version.MAJOR (α := α) : Int), minor := (Gen.version.MINOR (α := α) : Int), patch := (Gen.version.PATCH (α := α) : Int) } : Gen.api.metadata.ProjVersion)

end Gen.api.metadata

end ProjModel
