-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.niche.simple_vertical_derivation {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) : Bool := Id.run do
  let mut current := crs
  for _ in [0:Rs.loopFuel] do
    let code := Gen.iso19111.model.OperationMethod.epsg_text (α := α) current.conversion.method
    if ¬ ((match code with | "1069" | "1104" | "1068" => true | _ => false) = true) then
      return false
    let t'1 := Gen.iso19111.niche.DerivedCRS.base_crs (α := α) current
    match t'1 with
    | Gen.iso19111.model.Crs.Derived next =>
      if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) next) = Gen.iso19111.niche.DerivedKind.Vertical) then
        current := next
      else
        match t'1 with
        | _ =>
          return true
    | _ =>
      match t'1 with
      | _ =>
        return true
  return default

@[nospecialize] def Gen.iso19111.wkt.niche.vertical_view {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) : (Gen.iso19111.model.VerticalCRS α) := Id.run do
  let mut innermost := Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs
  for _ in [0:Rs.loopFuel] do
    let Gen.iso19111.model.Crs.Derived next := innermost
      | break
    innermost := Gen.iso19111.niche.DerivedCRS.base_crs (α := α) next
  let (datum, ensemble) := match innermost with | Gen.iso19111.model.Crs.Vertical base => (base.datum, base.ensemble) | _ => (none, none)
  let axis := match crs.coordinate_system with | Gen.iso19111.model.CoordinateSystem.Vertical cs => cs.axis | other => (Option.map (fun (x__ : (Gen.iso19111.model.Axis α)) => x__) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) other) 0)).getD ((fun (_ : Unit) => (Gen.iso19111.model.Axis.create (α := α)) "Gravity-related height" "H" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) ())
  return ({ identified := crs.identified, datum := datum, ensemble := ensemble, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := axis } : (Gen.iso19111.model.VerticalCS α)), geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

end ProjModel
