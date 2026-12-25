-- Written by formal/extract from src/projections/models/deformation.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.errno
import ProjModel.Gen.projections.models.deformation.s07
import ProjModel.Gen.projections.models.deformation.s09
import ProjModel.Gen.projections.models.deformation.s10
import ProjModel.Gen.projections.models.deformation_generic.s12

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.deformation.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let has_grids := Gen.engine.Params.flag (α := α) params "grids"
  let has_xy := Gen.engine.Params.flag (α := α) params "xy_grids"
  let has_z := Gen.engine.Params.flag (α := α) params "z_grids"
  if (¬ (has_grids = true)) ∧ (¬ ((has_xy = true) ∧ (has_z = true))) then
    throw ((Gen.engine.CreateError.missing (α := α)) "Either +grids or (+xy_grids and +z_grids) should be specified.")
  let mut t'1 : (Gen.projections.models.deformation.Grids α) := default
  if has_grids = true then
    let t'2 ← Except.mapError (fun (_ : Gen.engine.CreateError) => (Gen.engine.CreateError.file (α := α)) "could not find required grid(s).)") ((Gen.projections.models.deformation_generic.load (α := α)) ((Gen.engine.Params.text (α := α) params "grids").getD ""))
    t'1 := Gen.projections.models.deformation.Grids.Generic t'2
  else
    let t'3 ← Except.mapError (fun (_ : Gen.engine.CreateError) => (Gen.engine.CreateError.file (α := α)) "could not find requested xy_grid(s).") ((Gen.projections.models.deformation.load_list (α := α)) ((Gen.engine.Params.text (α := α) params "xy_grids").getD ""))
    let t'4 ← Except.mapError (fun (_ : Gen.engine.CreateError) => (Gen.engine.CreateError.file (α := α)) "could not find requested z_grid(s).") ((Gen.projections.models.deformation.load_list (α := α)) ((Gen.engine.Params.text (α := α) params "z_grids").getD ""))
    t'1 := Gen.projections.models.deformation.Grids.Split t'3 t'4
  let grids := t'1
  if (Gen.engine.Params.flag (α := α) params "t_obs") = true then
    throw ((Gen.engine.CreateError.missing (α := α)) "+t_obs parameter is deprecated. Use +dt instead.")
  let t'5 ← Gen.engine.Params.number (α := α) params "dt"
  let dt := t'5
  let t'6 ← Gen.engine.Params.number (α := α) params "t_epoch"
  let t_epoch := t'6
  if (dt.isNone = true) ∧ (t_epoch.isNone = true) then
    throw ((Gen.engine.CreateError.missing (α := α)) "either +dt or +t_epoch needs to be set.")
  if (dt.isSome = true) ∧ (t_epoch.isSome = true) then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS (α := α) : Int) "+dt or +t_epoch are mutually exclusive.")
  return Gen.projections.models.deformation.Deformation.toStep (α := α) ({ grids := grids, dt := dt, t_epoch := t_epoch, earth := frame.earth } : (Gen.projections.models.deformation.Deformation α))

end ProjModel
