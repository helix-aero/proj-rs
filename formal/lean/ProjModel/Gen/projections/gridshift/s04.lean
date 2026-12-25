-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.lock_file {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Gen.grid_file.GridFile α) :=
  (.ok file : Except Unit _).toOption.getD default

end ProjModel
