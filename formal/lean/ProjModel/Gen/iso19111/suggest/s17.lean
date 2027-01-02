-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.iso19111.suggest.s02
import ProjModel.Gen.iso19111.suggest.s03
import ProjModel.Gen.iso19111.suggest.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.suggest.source_kind {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.suggest.SourceKind α))) := do
  match (Gen.iso19111.factory.geographic_of (α := α)) source with
  | some geographic =>
    let t'1 ← (Gen.iso19111.suggest.axis_order (α := α)) geographic
    return some (Gen.iso19111.suggest.SourceKind.Geographic t'1)
  | _ =>
    pure ()
  let t'2 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'2
  match source with
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) =>
    return Option.map Gen.iso19111.suggest.SourceKind.Geocentric ((Gen.iso19111.select.geocentric_to_lon_lat (α := α)) source db).toOption
  | _ =>
    pure ()
  let some base := (Gen.iso19111.select.reference_base (α := α)) source
    | return none
  return Option.map Gen.iso19111.suggest.SourceKind.Projected ((Gen.iso19111.select.geodetic_to_crs (α := α)) base source db).toOption.join

@[nospecialize] def Gen.iso19111.suggest.suggested_forward {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (coord : (α × α × α)) : (Except Gen.iso19111.model.FactoryError (Option Int)) := do
  if (Int.ofNat operations.size) = (1 : Int) then
    return some (0 : Int)
  let t'1 ← (Gen.iso19111.suggest.source_kind (α := α)) source
  let some kind := t'1
    | return none
  let candidates := (Gen.iso19111.suggest.prepare (α := α)) operations kind
  let point := match kind with | Gen.iso19111.suggest.SourceKind.Geocentric to_lon_lat => Option.map (fun (lonlat : (Gen.engine.Coord α)) => (lonlat.x, lonlat.y)) (Gen.engine.Operation.forward (α := α) to_lon_lat ({ x := coord.1, y := coord.2.1, z := coord.2.2, t := (0.0 : α) } : (Gen.engine.Coord α))).toOption | Gen.iso19111.suggest.SourceKind.Geographic _ | Gen.iso19111.suggest.SourceKind.Projected _ => some (coord.1, coord.2.1)
  let mut best : (Option Int) := none
  let mut best_accuracy := (1.7976931348623157e308 : α)
  for (position, candidate) in candidates.mapIdx fun k x => ((k : Int), x) do
    if ¬ (((Gen.iso19111.suggest.covers (α := α)) candidate point kind) = true) then
      continue
    let replaces := match best with | none => true | some current => (let chosen := Rs.idx candidates current; let better_accuracy := (decide (candidate.accuracy ≥ (0.0 : α))) && (decide (candidate.accuracy < best_accuracy)); let same_accuracy_smaller_area := (((decide (Num.eq candidate.accuracy best_accuracy)) && (decide (candidate.pseudo_area < chosen.pseudo_area))) && (!(candidate.unknown_area && (!chosen.unknown_area)))) && (!chosen.priority); (better_accuracy || same_accuracy_smaller_area) && (!candidate.offshore))
    if replaces = true then
      best := some position
      best_accuracy := candidate.accuracy
  return Option.map (fun (position : Int) => (Rs.idx candidates position).index) best

end ProjModel
