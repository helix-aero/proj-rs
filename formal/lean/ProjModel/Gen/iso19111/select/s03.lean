-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.iso19111.select.reproject_box {α : Type} [Num α] (a0 : (Option (Gen.engine.Operation α))) (a1 : α) (a2 : α) (a3 : α) (a4 : α) : (Option (Gen.iso19111.alternatives.Bounds α))

def Gen.iso19111.select.degree_order {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Bool × Bool) := Id.run do
  let some geographic := (Gen.iso19111.factory.geographic_of (α := α)) crs
    | return (false, false)
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)
  let is_degree_east := fun (axis : (Option (Gen.iso19111.model.Axis α))) => (Option.map (fun (axis'1 : (Gen.iso19111.model.Axis α)) => (decide ((Gen.iso19111.model.Axis.direction' (α := α) axis'1) = "east")) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis'1)) - ((Num.pi : α) / (180.0 : α)))) < (1.0e-14 : α)))) axis).getD false
  return (is_degree_east (Rs.getO axes 0), is_degree_east (Rs.getO axes (1 : Int)))

def Gen.iso19111.select.is_engineering {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Engineering _ => true | Gen.iso19111.model.Crs.Derived derived => decide ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Engineering) | _ => false

end ProjModel
