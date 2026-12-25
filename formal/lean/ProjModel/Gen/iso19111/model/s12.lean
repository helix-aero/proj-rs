-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.buildop.s11
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.create {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)) := do
  if (Int.ofNat steps.size) < (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid "ConcatenatedOperation must have at least 2 operations")
  for pair in Rs.windowsA steps (2 : Int) do
    let (some previous, some next) := (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) (Rs.idx pair (0 : Int)), Gen.iso19111.model.CoordinateOperation.source_crs (α := α) (Rs.idx pair (1 : Int)))
      | throw (Gen.iso19111.model.FactoryError.Invalid "Operations are missing their source or target CRS")
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) previous next) = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid ("Inconsistent chaining of CRS in operations: " ++ (Gen.iso19111.model.Crs.name (α := α) previous) ++ " != " ++ (Gen.iso19111.model.Crs.name (α := α) next)))
  let source := (Rs.getO steps 0).bind (Gen.iso19111.model.CoordinateOperation.source_crs (α := α))
  let target := (steps.back?).bind (Gen.iso19111.model.CoordinateOperation.target_crs (α := α))
  let (source'1, target'2) := (Option.map (fun x => x) source, Option.map (fun x => x) target)
  let interpolation := Option.map (fun x => x) ((Gen.iso19111.buildop.concatenation_interpolation (α := α)) steps)
  let computed_name := (Option.map (fun (x__ : String) => x__.isEmpty) props.name).getD true
  let joined := Rs.join (steps.map (Gen.iso19111.model.CoordinateOperation.name (α := α))) " + "
  let mut identified := (Gen.iso19111.buildop.identified_from (α := α)) props joined
  if computed_name = true then
    identified := ({ identified with name := joined } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified, steps := steps.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))), source := source'1, target := target'2, accuracy := accuracy, accuracy_text := none, version := none, computed_name := computed_name, proj_based := none, source_epoch := none, target_epoch := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α))

end ProjModel
