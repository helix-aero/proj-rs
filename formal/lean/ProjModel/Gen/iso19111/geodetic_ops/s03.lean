-- Written by formal/extract from src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.geodetic_ops.geographic_axes {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option Int) :=
  Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) ((Gen.iso19111.factory.geographic_of (α := α)) crs)

@[nospecialize] def Gen.iso19111.geodetic_ops.qualifier {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : String := Id.run do
  if (match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false) = true then
    return " (geocentric)"
  match (Gen.iso19111.geodetic_ops.geographic_axes (α := α)) crs with
  | some 2 =>
    return " (geog2D)"
  | some _ =>
    return " (geog3D)"
  | none =>
    return ""

@[nospecialize] def Gen.iso19111.geodetic_ops.prime_meridian_offset {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Measure α)) := do
  let t'1 ← (Gen.iso19111.equiv.geodetic_frame (α := α)) source
  let left := Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) t'1)
  let t'2 ← (Gen.iso19111.equiv.geodetic_frame (α := α)) target
  let right := Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) t'2)
  if ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right))) ∧ (Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right))) then
    return (← some ({ value := (Gen.iso19111.model.Measure.value' (α := α) left) - (Gen.iso19111.model.Measure.value' (α := α) right), unit := Gen.iso19111.model.Measure.unit' (α := α) left } : (Gen.iso19111.model.Measure α)))
  let degree := Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  let to_degree := fun (measure : (Gen.iso19111.model.Measure α)) => ((Gen.iso19111.model.Measure.value' (α := α) measure) * (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Measure.unit' (α := α) measure))) / (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) degree)
  some ({ value := (to_degree left) - (to_degree right), unit := degree } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.geodetic_ops.prime_meridian_si {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : α :=
  (Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame))) ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.geodetic_ops.same_prime_meridian {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool :=
  decide (Num.eq ((Gen.iso19111.geodetic_ops.prime_meridian_si (α := α)) left) ((Gen.iso19111.geodetic_ops.prime_meridian_si (α := α)) right))

end ProjModel
