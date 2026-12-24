-- Written by formal/extract from src/context.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.context.DatabaseSource where
  | Embedded
  | File (f0 : String)
deriving Inhabited, Repr, DecidableEq

opaque Gen.context.Context.set_default_database {α : Type} [Num α] (a0 : Gen.context.DatabaseSource) : Unit

opaque Gen.context.Context.set_default_sqlite_vfs_name {α : Type} [Num α] (a0 : (Option String)) : Unit

end ProjModel
