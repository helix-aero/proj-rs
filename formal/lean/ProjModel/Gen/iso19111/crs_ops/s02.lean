-- Written by formal/extract from src/iso19111/crs_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.crs_ops.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.crs_ops.anchor_of_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) :=
  (Gen.iso19111.model.GeodeticCRS.datum (α := α) crs, Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs)

@[nospecialize] def Gen.iso19111.crs_ops.cartesian_with_unit {α : Type} [Num α] (cs : (Gen.iso19111.model.CartesianCS α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) := Id.run do
  let mut cs'1 := cs
  for t'3 in Rs.rangeI 0 (Int.ofNat cs'1.axes.size) do
    let t'6 := t'3
    let t'8 := Gen.iso19111.crs_ops.replace_linear_axis (α := α) (Rs.idx cs'1.axes t'6) unit
    cs'1 := ({ cs'1 with axes := Rs.setIdx cs'1.axes t'6 t'8 } : (Gen.iso19111.model.CartesianCS α))
  return cs'1

@[nospecialize] def Gen.iso19111.crs_ops.engineering_linear_unit {α : Type} [Num α] (crs : (Gen.iso19111.model.EngineeringCRS α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut crs'1 := crs
  match crs'1.coordinate_system with
  | Gen.iso19111.model.CoordinateSystem.Cartesian cs =>
    let mut cs := cs
    cs := (Gen.iso19111.crs_ops.cartesian_with_unit (α := α)) cs unit
    crs'1 := ({ crs'1 with coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian cs } : (Gen.iso19111.model.EngineeringCRS α))
  | Gen.iso19111.model.CoordinateSystem.Vertical cs =>
    let mut cs := cs
    let t'5 := Gen.iso19111.crs_ops.replace_linear_axis (α := α) cs.axis unit
    cs := ({ cs with axis := t'5 } : (Gen.iso19111.model.VerticalCS α))
    crs'1 := ({ crs'1 with coordinate_system := Gen.iso19111.model.CoordinateSystem.Vertical cs } : (Gen.iso19111.model.EngineeringCRS α))
  | _ =>
    return Gen.iso19111.model.Crs.Engineering crs'1
  return Gen.iso19111.model.Crs.Engineering crs'1

@[nospecialize] def Gen.iso19111.crs_ops.geographic_angular_unit {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut crs'1 := crs
  for t'3 in Rs.rangeI 0 (Int.ofNat crs'1.coordinate_system.axes.size) do
    let t'6 := t'3
    if (Rs.idx crs'1.coordinate_system.axes t'6).unit.kind = Gen.iso19111.model.UnitKind.Angular then
      crs'1 := ({ crs'1 with coordinate_system := ({ crs'1.coordinate_system with axes := Rs.setIdx crs'1.coordinate_system.axes t'6 ({ (Rs.idx crs'1.coordinate_system.axes t'6) with unit := unit } : (Gen.iso19111.model.Axis α)) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  crs'1 := ({ crs'1 with identified := ({ crs'1.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return crs'1

@[nospecialize] def Gen.iso19111.crs_ops.geographic_linear_unit {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut crs'1 := crs
  for t'3 in Rs.rangeI 0 (Int.ofNat crs'1.coordinate_system.axes.size) do
    let t'6 := t'3
    let t'8 := Gen.iso19111.crs_ops.replace_linear_axis (α := α) (Rs.idx crs'1.coordinate_system.axes t'6) unit
    crs'1 := ({ crs'1 with coordinate_system := ({ crs'1.coordinate_system with axes := Rs.setIdx crs'1.coordinate_system.axes t'6 t'8 } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  crs'1 := ({ crs'1 with identified := ({ crs'1.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return crs'1

end ProjModel
