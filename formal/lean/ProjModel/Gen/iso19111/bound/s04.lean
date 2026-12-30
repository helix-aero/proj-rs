-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.World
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

end ProjModel
