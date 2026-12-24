-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.interpolation_geographic {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Option (Gen.iso19111.model.GeographicCRS α)) := do
  let mut t'1 : (Option (Gen.iso19111.model.Transformation α)) := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    t'1 := some transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut transformations := (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).filterMap (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (let t'4 := Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step; match t'4 with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (if (¬ (((Gen.iso19111.compound.is_same_datum_unit_change (α := α)) transformation) = true)) then (some transformation) else (match t'4 with | _ => none)) | _ => (match t'4 with | _ => none)))
    let t'5 := Rs.getO transformations 0
    transformations := Rs.slice transformations 1 (Int.ofNat transformations.size)
    let first := t'5
    let t'6 := Rs.getO transformations 0
    transformations := Rs.slice transformations 1 (Int.ofNat transformations.size)
    if t'6.isSome = true then
      t'1 := none
    else
      t'1 := first
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    t'1 := none
  let t'8 ← t'1
  let transformation := t'8
  if ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation) = true) ∨ ((Rs.contains (Rs.lower (Gen.iso19111.model.Transformation.name (α := α) transformation)) (Rs.pStr "ballpark")) = true) then
    return (← none)
  let mut t'9 : (Gen.iso19111.model.GeographicCRS α) := default
  match Gen.iso19111.model.Transformation.interpolation_crs (α := α) transformation with
  | some crs =>
    let t'11 ← (Gen.iso19111.factory.geographic_of (α := α)) crs
    t'9 := t'11
  | none =>
    let t'13 ← Gen.iso19111.model.Transformation.target_crs (α := α) transformation
    let t'14 ← (Gen.iso19111.factory.geographic_of (α := α)) t'13
    t'9 := t'14
  let interpolation := t'9
  some (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) interpolation db)

def Gen.iso19111.compound.promote_with_axis {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) (height : (Option (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut promoted := Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) geographic none)
  match height with
  | some height'1 =>
    let t'4 := (2 : Int)
    if 0 ≤ t'4 ∧ t'4 < Int.ofNat promoted.coordinate_system.axes.size then
      let t'7 := t'4
      promoted := ({ promoted with coordinate_system := ({ promoted.coordinate_system with axes := Rs.setIdx promoted.coordinate_system.axes t'7 height'1 } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  | _ =>
    pure ()
  return promoted

def Gen.iso19111.compound.bound_cancels {α : Type} [Num α] (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)) : Bool := Id.run do
  let Gen.iso19111.model.Crs.Bound bound := horizontal
    | return false
  let (some base, some target'2) := ((Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound), (Gen.iso19111.factory.geographic_of (α := α)) target)
    | return false
  let some hub := (Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound)
    | return false
  return (Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) base (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) target'2 none) Gen.iso19111.equiv.Equivalence.Equivalent) && (Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) hub none) (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) interpolation none) Gen.iso19111.equiv.Equivalence.Equivalent)

def Gen.iso19111.compound.interpolation_geographic_2d {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  (Gen.iso19111.compound.interpolation_geographic (α := α)) operation none

end ProjModel
