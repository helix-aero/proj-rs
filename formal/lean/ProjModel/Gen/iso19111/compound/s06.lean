-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.compound.s03
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.flatten_steps {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for operation in operations do
    let t'1 := operation
    match t'1 with
    | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
      if (concatenated.proj_based.isNone = true) then
        steps := steps ++ (concatenated.steps.map (Gen.iso19111.model.ConcatenatedStep.oriented_operation (α := α)))
      else
        match t'1 with
        | other =>
          steps := steps.push other
    | _ =>
      match t'1 with
      | other =>
        steps := steps.push other
  return steps

@[nospecialize] def Gen.iso19111.compound.compatible_transformations {α : Type} [Num α] (first : (Gen.iso19111.model.CoordinateOperation α)) (second : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  for step_a in (Gen.iso19111.compound.flat_operations (α := α)) first do
    if ¬ (((Gen.iso19111.compound.is_transformation_step (α := α)) step_a) = true) then
      continue
    let name_a := (Gen.iso19111.compound.normalize_2d_3d_in_name (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) step_a)
    let (some source_a, some target_a) := (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) step_a, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) step_a)
      | continue
    if ((Gen.iso19111.model.Crs.name (α := α) source_a) = "unknown") ∨ ((Gen.iso19111.model.Crs.name (α := α) target_a) = "unknown") then
      continue
    for step_b in (Gen.iso19111.compound.flat_operations (α := α)) second do
      if ¬ (((Gen.iso19111.compound.is_transformation_step (α := α)) step_b) = true) then
        continue
      let (some source_b, some target_b) := (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) step_b, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) step_b)
        | continue
      if ((Gen.iso19111.model.Crs.name (α := α) source_b) = "unknown") ∨ ((Gen.iso19111.model.Crs.name (α := α) target_b) = "unknown") then
        continue
      let both_null := (Rs.startsWith name_a (Rs.pStr (Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET (α := α) : String))) && (Rs.startsWith (Gen.iso19111.model.CoordinateOperation.name (α := α) step_b) (Rs.pStr (Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET (α := α) : String)))
      if ((Gen.iso19111.model.Crs.name (α := α) source_a) = (Gen.iso19111.model.Crs.name (α := α) source_b)) ∧ ((Gen.iso19111.model.Crs.name (α := α) target_a) = (Gen.iso19111.model.Crs.name (α := α) target_b)) then
        if both_null = true then
          continue
        if name_a ≠ ((Gen.iso19111.compound.normalize_2d_3d_in_name (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) step_b)) then
          return false
      else
        if ((Gen.iso19111.model.Crs.name (α := α) source_a) = (Gen.iso19111.model.Crs.name (α := α) target_b)) ∧ ((Gen.iso19111.model.Crs.name (α := α) target_a) = (Gen.iso19111.model.Crs.name (α := α) source_b)) then
          if both_null = true then
            continue
          if name_a ≠ ((Gen.iso19111.compound.normalize_2d_3d_in_name (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) (Gen.iso19111.model.CoordinateOperation.inverse (α := α) step_b))) then
            return false
  return true

@[nospecialize] def Gen.iso19111.compound.same_datum_derived_vertical {α : Type} [Num α] (vertical : (Gen.iso19111.model.Crs α)) (geographic : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let Gen.iso19111.model.Crs.Derived derived := vertical
    | return (← none)
  if (Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) ≠ Gen.iso19111.niche.DerivedKind.Vertical then
    return (← none)
  let t'2 ← (Gen.iso19111.derived.derived_parts (α := α)) vertical
  let (conversion, base) := t'2
  let Gen.iso19111.model.Crs.Vertical base'3 := base
    | return (← none)
  let same_datum := (decide (((Gen.iso19111.compound.vertical_datum_name (α := α)) base'3) = (some "Ellipsoid"))) && ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) (Gen.iso19111.model.Crs.Geographic horizontal) geographic)
  if same_datum then some (Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.inverse (α := α) conversion)) else none

@[nospecialize] def Gen.iso19111.compound.vertical_geog_synthesized {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let mut t'1 : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α) × Bool) := default
  match (source, target) with
  | (Gen.iso19111.model.Crs.Vertical _, other) =>
    t'1 := (source, other, true)
  | (other, Gen.iso19111.model.Crs.Vertical _) =>
    t'1 := (target, other, false)
  | _ =>
    return (← none)
  let (vertical, geog_crs, from_vertical) := t'1
  let Gen.iso19111.model.Crs.Vertical vertical_crs := vertical
    | return (← none)
  let t'2 ← (Gen.iso19111.factory.geographic_of (α := α)) geog_crs
  let geog := t'2
  let t'3 ← (Gen.iso19111.compound.vertical_ballpark (α := α)) vertical vertical_crs none ((Gen.iso19111.compound.geographic_datum_name (α := α)) geog) geog geog_crs
  let operation := t'3
  some (if from_vertical = true then operation else (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation))

end ProjModel
