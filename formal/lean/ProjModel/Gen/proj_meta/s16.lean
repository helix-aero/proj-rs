-- Written by formal/extract from src/proj_meta.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_meta.has_point_motion {α : Type} [Num α] (definition : String) : Bool := Id.run do
  let .ok db := Gen.iso19111.factory.DatabaseContext.create (α := α)
    | return false
  match (Gen.iso19111.json.create_from_user_input (α := α)) definition db with
  | .ok object =>
    return ((Gen.iso19111.coordinate_metadata.has_point_motion (α := α)) object db).toOption.getD false
  | .error _ =>
    return false

@[nospecialize] def Gen.proj_meta.changes_epoch {α : Type} [Num α] (from' : String) (to : String) (epochs : ((Option α) × (Option α))) : Bool := Id.run do
  let (some source, some target) := epochs
    | return false
  return (decide (¬ Num.eq source target)) && (((Gen.proj_meta.has_point_motion (α := α)) from') || ((Gen.proj_meta.has_point_motion (α := α)) to))

end ProjModel
