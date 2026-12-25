-- Written by formal/extract from src/projections/models/defmodel.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.models.defmodel.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.defmodel.Model.forward {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Model α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ ((Num.isFinite coord.t) = true) then
    throw Gen.engine.TransformError.MissingTime
  let t'1 ← Rs.okOr (Gen.projections.models.defmodel.Evaluator.evaluate (α := α) self.evaluator coord.x coord.y coord.z coord.t) Gen.engine.TransformError.OutsideDomain
  let t'2 := t'1
  let x := Rs.idx t'2 0
  let y := Rs.idx t'2 1
  let z := Rs.idx t'2 2
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.models.defmodel.Model.input_kind {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Model α)) : Gen.engine.IoKind :=
  if self.geographic = true then Gen.engine.IoKind.Angular else Gen.engine.IoKind.Projected

@[nospecialize] def Gen.projections.models.defmodel.Model.inverse {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Model α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ ((Num.isFinite coord.t) = true) then
    throw Gen.engine.TransformError.MissingTime
  let t'1 ← Rs.okOr (Gen.projections.models.defmodel.Evaluator.evaluate_inverse (α := α) self.evaluator coord.x coord.y coord.z coord.t) Gen.engine.TransformError.OutsideDomain
  let t'2 := t'1
  let x := Rs.idx t'2 0
  let y := Rs.idx t'2 1
  let z := Rs.idx t'2 2
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.models.defmodel.Model.output_kind {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Model α)) : Gen.engine.IoKind :=
  Gen.projections.models.defmodel.Model.input_kind (α := α) self

end ProjModel
