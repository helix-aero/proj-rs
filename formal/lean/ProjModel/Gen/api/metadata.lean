-- Written by formal/extract from src/api/metadata.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.version

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.metadata.DatabaseMetadata where
  layout_version : (Option (Int × Int))
  epsg_version : (Option String)
  proj_version : (Option String)
  proj_data_version : (Option String)
deriving Inhabited, Repr, DecidableEq

structure Gen.api.metadata.ProjVersion where
  major : Int
  minor : Int
  patch : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.api.metadata.ProjVersion.fmt {α : Type} [Num α] (self : Gen.api.metadata.ProjVersion) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ((toString self.major) ++ "." ++ (toString self.minor) ++ "." ++ (toString self.patch))
  .ok ()
  return f

@[nospecialize] def Gen.api.metadata.proj_version {α : Type} [Num α] : Gen.api.metadata.ProjVersion :=
  ({ major := (Gen.version.MAJOR (α := α) : Int), minor := (Gen.version.MINOR (α := α) : Int), patch := (Gen.version.PATCH (α := α) : Int) } : Gen.api.metadata.ProjVersion)

end ProjModel
