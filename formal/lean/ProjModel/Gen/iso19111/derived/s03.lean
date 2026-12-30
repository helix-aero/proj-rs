-- Written by formal/extract from src/iso19111/derived.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.derived.derived_parts {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.model.Crs α))) := Id.run do
  let mut t'1 : ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.model.Crs α)) := default
  match crs with
  | Gen.iso19111.model.Crs.Projected projected =>
    t'1 := (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected, Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected))
  | Gen.iso19111.model.Crs.DerivedProjected derived =>
    t'1 := (Gen.iso19111.model.DerivedProjectedCRS.deriving_conversion (α := α) derived, Gen.iso19111.model.Crs.Projected (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) derived))
  | Gen.iso19111.model.Crs.Derived derived =>
    t'1 := (Gen.iso19111.niche.DerivedCRS.deriving_conversion (α := α) derived, Gen.iso19111.niche.DerivedCRS.base_crs (α := α) derived)
  | _ =>
    return none
  let (conversion, base) := t'1
  let conversion'6 := Gen.iso19111.model.Conversion.with_endpoints (α := α) conversion base crs
  return some (conversion'6, base)

@[nospecialize] def Gen.iso19111.derived.derived_base {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Option.map (fun ((_, base) : ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.model.Crs α))) => base) ((Gen.iso19111.derived.derived_parts (α := α)) crs)

@[nospecialize] def Gen.iso19111.derived.is_derived {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  ((Gen.iso19111.derived.derived_parts (α := α)) crs).isSome

end ProjModel
