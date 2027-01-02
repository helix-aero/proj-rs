-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.equiv.s05
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.identify.s00
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.identify.s03
import ProjModel.Gen.iso19111.identify.s06
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.add_projected_candidate {α : Type} [Num α] (source : (Gen.iso19111.model.ProjectedCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (res : (Array ((Gen.iso19111.model.ProjectedCRS α) × Int))) (candidate : (Gen.iso19111.model.ProjectedCRS α)) (flags : Gen.iso19111.identify.CandidateFlags) : (Int × (Array ((Gen.iso19111.model.ProjectedCRS α) × Int))) := Id.run do
  let mut res := res
  let { name_equivalent := eq_name, non_matching_id := has_non_matching_id } := flags
  let this_name := Gen.iso19111.model.ProjectedCRS.name (α := α) source
  let source_unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx (Gen.iso19111.model.CartesianCS.axes' (α := α) source.coordinate_system) (0 : Int))
  let candidate_unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx (Gen.iso19111.model.CartesianCS.axes' (α := α) candidate.coordinate_system) (0 : Int))
  let implicit := source.implicit_cs
  let unit_match := implicit && ((Gen.iso19111.factory.same_unit (α := α)) source_unit candidate_unit)
  let source_datum := (Gen.iso19111.identify.frame_name (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) source)
  let candidate_datum := (Gen.iso19111.identify.frame_name (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate)
  let mixed_unknown := decide ((decide (source_datum = "unknown")) ≠ (decide (candidate_datum = "unknown")))
  let equivalent_except_axis_order := (Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with_database (α := α) source candidate Gen.iso19111.equiv.Equivalence.ExceptAxisOrder db) || ((unit_match && ((Gen.iso19111.identify.geodetic_equivalent_with_database (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) source) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate) Gen.iso19111.equiv.Equivalence.ExceptAxisOrder db)) && (Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) source) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) candidate) Gen.iso19111.equiv.Equivalence.Equivalent))
  if (equivalent_except_axis_order = true) ∧ (¬ (mixed_unknown = true)) then
    let mut t'1 : Int := default
    if (Gen.iso19111.model.ProjectedCRS.name (α := α) candidate) = this_name then
      res := #[]
      if has_non_matching_id = true then
        t'1 := (70 : Int)
      else
        t'1 := (100 : Int)
    else
      if eq_name = true then
        t'1 := (90 : Int)
      else
        t'1 := (70 : Int)
    let confidence := t'1
    res := res.push (candidate, confidence)
    return (confidence, res)
  let confidence := (let t'2 := (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) source), Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate)); match t'2 with | (some left, some right) => (if ((((Gen.iso19111.equiv.ellipsoid_parameters_match (α := α)) left right) = true) ∧ ((Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) source) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) candidate) Gen.iso19111.equiv.Equivalence.Equivalent) = true)) then (let axes_match := unit_match || ((Gen.iso19111.equiv.directions_and_units (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) source.coordinate_system) (Gen.iso19111.model.CartesianCS.axes' (α := α) candidate.coordinate_system)); if axes_match = true then (let significant_datum := (!(Rs.startsWith (Rs.lower source_datum) (Rs.pStr "unknown"))) && (decide (source_datum ≠ "unnamed")); if (¬ (significant_datum = true)) ∨ (((Gen.iso19111.identify.datum_equivalent_loose (α := α)) source candidate) = true) then (70 : Int) else (60 : Int)) else (50 : Int)) else (match t'2 with | _ => (25 : Int))) | _ => (match t'2 with | _ => (25 : Int)))
  res := res.push (candidate, confidence)
  return (confidence, res)

end ProjModel
