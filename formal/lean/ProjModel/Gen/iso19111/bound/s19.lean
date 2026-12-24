-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound.s04
import ProjModel.Gen.iso19111.bound.s16
import ProjModel.Gen.iso19111.bound_ops.s18
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.bound.candidate_operations {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (authority : String) (area : (Option (Gen.iso19111.model.ObjectDomain α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db authority
  let (t'1, t'2) := Gen.iso19111.factory.CoordinateOperationContext.set_area_of_interest (α := α) context area
  context := t'2
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source target context

def Gen.iso19111.bound.horizontal_bound {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  match crs with
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) =>
    let hub := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.epsg_4978 (α := α))
    if (((Gen.iso19111.bound.has_known_datum (α := α)) crs) = true) ∧ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) crs hub Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      return none
    let t'2 ← (Gen.iso19111.bound.candidate_operations (α := α)) db crs hub authority ((Gen.iso19111.bound.geodetic_extent (α := α)) crs db)
    let operations := t'2
    return Option.map (fun (transformation : (Gen.iso19111.model.Transformation α)) => (Gen.iso19111.bound.bind' (α := α)) crs hub transformation) ((Gen.iso19111.bound.single_towgs84_candidate (α := α)) operations)
  | _ =>
    pure ()
  let some geographic := (Gen.iso19111.bound.extract_geographic (α := α)) crs
    | return none
  let known_datum := (Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) ≠ "unknown")) (Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic)).getD false
  if (known_datum = true) ∧ ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)) Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
    return none
  let hub := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))
  let source := Gen.iso19111.model.Crs.Geographic geographic
  let t'4 ← (Gen.iso19111.bound.candidate_operations (α := α)) db source hub authority ((Gen.iso19111.bound.geodetic_extent (α := α)) crs db)
  let operations := t'4
  return Option.map (fun (transformation : (Gen.iso19111.model.Transformation α)) => (Gen.iso19111.bound.bind' (α := α)) crs hub transformation) ((Gen.iso19111.bound.single_towgs84_candidate (α := α)) operations)

def Gen.iso19111.bound.vertical_bound {α : Type} [Num α] (vertical : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let hub := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α))
  let t'1 ← (Gen.iso19111.bound.candidate_operations (α := α)) db hub vertical authority ((Gen.iso19111.bound.bound_extent (α := α)) vertical)
  let operations := t'1
  let mut candidate : (Option (Gen.iso19111.model.Transformation α)) := none
  for operation in operations do
    let Gen.iso19111.model.CoordinateOperation.Transformation transformation := operation
      | continue
    let t'3 ← Gen.iso19111.model.Transformation.with_proj_grid_names (α := α) transformation db
    let transformation'4 := t'3
    let t'5 ← Gen.iso19111.model.Transformation.grids_known (α := α) transformation'4 db
    if ¬ (t'5 = true) then
      continue
    if candidate.isSome = true then
      return none
    candidate := some transformation'4
  return Option.map (fun (transformation : (Gen.iso19111.model.Transformation α)) => (Gen.iso19111.bound.bind' (α := α)) vertical hub transformation) candidate

end ProjModel
