-- Written by formal/extract from src/gridpath.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.network.s04
import ProjModel.Gen.network.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gridpath.read {α : Type} [Num α] (name : String) : (Option (Array Int)) := Id.run do
  match (Gen.gridpath.resolve (α := α)) name with
  | some path =>
    return ((Gen.network.read_file (α := α)) path).toOption
  | _ =>
    pure ()
  return (Gen.network.fetch_missing (α := α)) name

end ProjModel
