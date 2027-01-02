-- Written by formal/extract from src/proj_meta.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_meta.with_epoch {α : Type} [Num α] (crs : (Gen.proj.Proj α)) (epoch : α) : (Gen.proj.Proj α) := Id.run do
  let mut object := crs
  object := ({ object with epoch := some epoch } : (Gen.proj.Proj α))
  return object

@[nospecialize] def Gen.proj_meta.epoch_of {α : Type} [Num α] (object : (Gen.proj.Proj α)) : α :=
  object.epoch.getD (Num.nan : α)

end ProjModel
