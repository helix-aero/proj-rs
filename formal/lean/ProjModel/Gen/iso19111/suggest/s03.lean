-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.suggest.s00
import ProjModel.Gen.iso19111.suggest.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.suggest.SourceKind (α : Type) where
  | Geographic (f0 : Gen.iso19111.suggest.AxisOrder)
  | Projected (f0 : (Gen.engine.Operation α))
  | Geocentric (f0 : (Gen.engine.Operation α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.suggest.covers {α : Type} [Num α] (candidate : (Gen.iso19111.suggest.Prepared α)) (point : (Option (α × α))) (kind : (Gen.iso19111.suggest.SourceKind α)) : Bool := Id.run do
  let bounds := candidate.bounds
  match kind with
  | Gen.iso19111.suggest.SourceKind.Projected _ =>
    return (Option.map (fun ((x, y) : (α × α)) => (Gen.iso19111.suggest.inside (α := α)) bounds x y) point).getD false
  | Gen.iso19111.suggest.SourceKind.Geocentric _ =>
    let world := (((decide (Num.eq bounds.min_x (-180.0 : α))) && (decide (Num.eq bounds.min_y (-90.0 : α)))) && (decide (Num.eq bounds.max_x (180.0 : α)))) && (decide (Num.eq bounds.max_y (90.0 : α)))
    return world || ((Option.map (fun ((x, y) : (α × α)) => (Gen.iso19111.suggest.inside (α := α)) bounds x y) point).getD false)
  | Gen.iso19111.suggest.SourceKind.Geographic order =>
    let some (x, y) := point
      | return false
    let (lat, lon) := match order with | Gen.iso19111.suggest.AxisOrder.LatitudeFirst => (x, y) | Gen.iso19111.suggest.AxisOrder.LongitudeFirst => (y, x)
    if ¬ ((lat ≥ bounds.min_y) ∧ (lat ≤ bounds.max_y)) then
      return false
    let inside_lon := fun (value : α) => (decide (value ≥ bounds.min_x)) && (decide (value ≤ bounds.max_x))
    return (inside_lon lon) || (inside_lon ((Gen.iso19111.suggest.normalize_longitude (α := α)) lon))

end ProjModel
