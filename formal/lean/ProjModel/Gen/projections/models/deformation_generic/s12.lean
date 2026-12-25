-- Written by formal/extract from src/projections/models/deformation_generic.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.gridshift.public'.s00
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.public'.s11

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.deformation_generic.load {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError (Array (Gen.projections.gridshift.public'.GenericShiftGridSet α))) := do
  if text.isEmpty = true then
    throw (Gen.engine.CreateError.MissingArgument "grids")
  let mut sets : (Array (Gen.projections.gridshift.public'.GenericShiftGridSet α)) := #[]
  for raw in Rs.split text (Rs.pChar ',') do
    let mut name := Rs.trim raw
    if name.isEmpty = true then
      throw (Gen.engine.CreateError.IllegalValue "grids")
    let optional := Rs.startsWith name (Rs.pChar '@')
    if optional = true then
      name := Rs.sliceStr name (1 : Int) (Rs.slen name)
    let t'1 := (Gen.projections.gridshift.public'.GenericShiftGridSet.open' (α := α)) name
    match t'1 with
    | .ok set =>
      let thin := (Gen.projections.gridshift.public'.GenericShiftGridSet.grids (α := α) set).any (fun (grid : (Gen.projections.gridshift.public'.Grid α)) => (!(Gen.projections.gridshift.public'.Grid.is_null_grid (α := α) grid)) && (decide ((Gen.projections.gridshift.public'.Grid.samples_per_pixel (α := α) grid) < (3 : Int))))
      if thin = true then
        throw (Gen.engine.CreateError.IllegalValue "grids")
      sets := sets.push set
    | .error (Gen.projections.gridshift.public'.GridError.NotFound _) =>
      if (optional = true) then
        pure ()
      else
        match t'1 with
        | .error (Gen.projections.gridshift.public'.GridError.NotFound _) =>
          throw (Gen.engine.CreateError.IllegalValue "file")
        | .error _ =>
          throw (Gen.engine.CreateError.IllegalValue "grids")
        | _ =>
          throw default
    | _ =>
      match t'1 with
      | .error (Gen.projections.gridshift.public'.GridError.NotFound _) =>
        throw (Gen.engine.CreateError.IllegalValue "file")
      | .error _ =>
        throw (Gen.engine.CreateError.IllegalValue "grids")
      | _ =>
        throw default
  if sets.isEmpty = true then
    throw (Gen.engine.CreateError.IllegalValue "grids")
  return sets

end ProjModel
