-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.normalize.axes_are_switched {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : Bool := Id.run do
  let t'1 := axes
  if ¬ ((2 ≤ t'1.size)) then
    return false
  let first := Rs.idx t'1 0
  let second := Rs.idx t'1 1
  let along := fun (axis : (Gen.iso19111.model.Axis α)) (degrees : α) => (Option.map (fun (meridian : (Gen.iso19111.model.Meridian α)) => (let longitude := Gen.iso19111.model.Measure.convert_to (α := α) (Gen.iso19111.model.Meridian.longitude' (α := α) meridian) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)); decide ((Num.abs (longitude - degrees)) < (1.0e-10 : α)))) (Gen.iso19111.model.Axis.meridian' (α := α) axis)).getD false
  match (Gen.iso19111.model.Axis.direction' (α := α) first, Gen.iso19111.model.Axis.direction' (α := α) second) with
  | ("north", "east") =>
    return true
  | ("south", "south") =>
    return (along first (180.0 : α)) && (along second (90.0 : α))
  | ("north", "north") =>
    return ((along first (0.0 : α)) && (along second (90.0 : α))) || ((along first (180.0 : α)) && (along second (-90.0 : α)))
  | _ =>
    return false

end ProjModel
