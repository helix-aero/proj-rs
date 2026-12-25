-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound.bind' {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (hub : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source hub (Gen.iso19111.model.CoordinateOperation.Transformation transformation))

@[nospecialize] def Gen.iso19111.bound.hub_is_wgs84 {α : Type} [Num α] (hub : (Gen.iso19111.model.Crs α)) : Bool :=
  (match hub with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => true | _ => false) && (Rs.eqIgnoreCase (Gen.iso19111.model.Crs.name (α := α) hub) "WGS 84")

@[nospecialize] def Gen.iso19111.bound.single_towgs84_candidate {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Option (Gen.iso19111.model.Transformation α)) := Id.run do
  let mut count := (0 : Int)
  let mut candidate : (Option (Gen.iso19111.model.Transformation α)) := none
  for operation in operations do
    let some transformation := (Gen.iso19111.bound.helmert_for_towgs84 (α := α)) operation
      | continue
    if (Rs.startsWith (Gen.iso19111.model.Transformation.name (α := α) transformation) (Rs.pStr "Ballpark geo")) = true then
      continue
    if (Gen.iso19111.model.Transformation.towgs84_lenient (α := α) transformation).isNone = true then
      continue
    if candidate.isNone = true then
      count := (0 : Int)
      candidate := some transformation
    count := count + (1 : Int)
  let t'1 := candidate
  match t'1 with
  | some transformation =>
    if (count = (1 : Int)) then
      return some transformation
    else
      match t'1 with
      | _ =>
        return none
  | _ =>
    match t'1 with
    | _ =>
      return none

end ProjModel
