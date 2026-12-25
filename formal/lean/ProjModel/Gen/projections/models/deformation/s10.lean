-- Written by formal/extract from src/projections/models/deformation.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.models.grid.s00
import ProjModel.Gen.projections.models.grid.s02
import ProjModel.Gen.projections.models.s09

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.deformation.load_list {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError (Array (Gen.projections.models.grid.Grid α))) := do
  let mut grids : (Array (Gen.projections.models.grid.Grid α)) := #[]
  if text.isEmpty = true then
    throw (Gen.engine.CreateError.MissingArgument "grids")
  for raw in Rs.split text (Rs.pChar ',') do
    let mut name := Rs.trim raw
    if name.isEmpty = true then
      throw (Gen.engine.CreateError.IllegalValue "grids")
    let optional := Rs.startsWith name (Rs.pChar '@')
    if optional = true then
      name := Rs.sliceStr name (1 : Int) (Rs.slen name)
    let t'1 := (Gen.projections.models.read_resource (α := α)) name
    match t'1 with
    | .ok bytes =>
      let some grid := (Gen.projections.models.grid.open_named (α := α)) name bytes
        | throw (Gen.engine.CreateError.IllegalValue "grids")
      grids := grids.push grid
    | .error (Gen.engine.CreateError.IllegalValue "file") | .error (Gen.engine.CreateError.Unsupported _) =>
      if (optional = true) then
        pure ()
      else
        match t'1 with
        | .error error =>
          throw error
        | _ =>
          throw default
    | _ =>
      match t'1 with
      | .error error =>
        throw error
      | _ =>
        throw default
  if grids.isEmpty = true then
    throw (Gen.engine.CreateError.IllegalValue "grids")
  return grids

end ProjModel
