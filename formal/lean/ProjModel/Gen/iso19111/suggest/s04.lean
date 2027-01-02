-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s03
import ProjModel.Gen.iso19111.suggest.s00
import ProjModel.Gen.iso19111.suggest.s01
import ProjModel.Gen.iso19111.suggest.s02
import ProjModel.Gen.iso19111.suggest.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.suggest.prepare {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (kind : (Gen.iso19111.suggest.SourceKind α)) : (Array (Gen.iso19111.suggest.Prepared α)) := Id.run do
  let mut candidates : (Array (Gen.iso19111.suggest.Prepared α)) := #[]
  for (index, operation) in operations.mapIdx fun k x => ((k : Int), x) do
    let (area, (west, south, east, north)) := (Gen.iso19111.suggest.area_of_use (α := α)) operation
    let accuracy := (Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation).getD (-1.0 : α)
    let priority := (Gen.iso19111.suggest.priority_operation (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) operation)
    let offshore := Rs.contains area (Rs.pStr "- offshore")
    let unknown_area := area.isEmpty || (decide (area = "unknown"))
    let pieces := if west ≤ east then #[(west, east)] else #[(west, (180.0 : α)), ((-180.0 : α), east)]
    for (piece_west, piece_east) in pieces do
      let bounds := match kind with | Gen.iso19111.suggest.SourceKind.Geographic _ | Gen.iso19111.suggest.SourceKind.Geocentric _ => some ({ min_x := piece_west, min_y := south, max_x := piece_east, max_y := north } : (Gen.iso19111.alternatives.Bounds α)) | Gen.iso19111.suggest.SourceKind.Projected to_source => (Gen.iso19111.select.reproject_box (α := α)) (some to_source) piece_west south piece_east north
      let some bounds'1 := bounds
        | continue
      let w := Rs.toRadians piece_west
      let e := Rs.toRadians piece_east
      candidates := candidates.push ({ index := index, bounds := bounds'1, pseudo_area := (e - w) * ((Num.sin (Rs.toRadians north)) - (Num.sin (Rs.toRadians south))), accuracy := accuracy, offshore := offshore, unknown_area := unknown_area, priority := priority } : (Gen.iso19111.suggest.Prepared α))
  return candidates

end ProjModel
