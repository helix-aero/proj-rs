-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.operation_crs_name {α : Type} [Num α] (kind : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : String := Id.run do
  let mut source_qualifier : String := ""
  let mut target_qualifier : String := ""
  if (Gen.iso19111.model.Crs.name (α := α) source) = (Gen.iso19111.model.Crs.name (α := α) target) then
    source_qualifier := (Gen.iso19111.factory.crs_qualifier (α := α)) source
    target_qualifier := (Gen.iso19111.factory.crs_qualifier (α := α)) target
    if source_qualifier = target_qualifier then
      source_qualifier := ""
      target_qualifier := ""
  return kind ++ " from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ source_qualifier ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ target_qualifier

@[nospecialize] def Gen.iso19111.factory.geographic_geocentric {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Conversion α)) :=
  (let name := (Gen.iso19111.factory.operation_crs_name (α := α)) "Conversion" source target; Option.map (fun (conversion : (Gen.iso19111.model.Conversion α)) => Gen.iso19111.model.Conversion.with_endpoints (α := α) conversion source target) ((Gen.iso19111.model.Conversion.create_geographic_geocentric (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name)).toOption)

@[nospecialize] def Gen.iso19111.factory.geographic_geocentric_link {α : Type} [Num α] (from' : (Gen.iso19111.model.Crs α)) (to : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Conversion α)) := Id.run do
  if (Gen.iso19111.model.Crs.name (α := α) from') ≠ (Gen.iso19111.model.Crs.name (α := α) to) then
    return none
  let from_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) from').isSome
  let to_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) to).isSome
  if ((from_geographic = true) ∧ (((Gen.iso19111.factory.is_geocentric_crs (α := α)) to) = true)) ∨ ((((Gen.iso19111.factory.is_geocentric_crs (α := α)) from') = true) ∧ (to_geographic = true)) then
    return (Gen.iso19111.factory.geographic_geocentric (α := α)) from' to
  else
    return none

@[nospecialize] def Gen.iso19111.factory.append_geographic_geocentric_tail {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  let some last := steps.back?
    | return steps
  let end' := if last.reverse = true then (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) last.operation) else (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) last.operation)
  let some end''2 := end'
    | return steps
  match (Gen.iso19111.factory.geographic_geocentric_link (α := α)) end''2 target with
  | some bridge =>
    steps := steps.push ({ operation := Gen.iso19111.model.CoordinateOperation.Conversion bridge, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))
  | _ =>
    pure ()
  return steps

@[nospecialize] def Gen.iso19111.factory.AuthorityObject.name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityObject α)) : String :=
  match self with | Gen.iso19111.factory.AuthorityObject.Ellipsoid object => Gen.iso19111.model.Ellipsoid.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic object) => Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical object) => Gen.iso19111.model.VerticalReferenceFrame.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering object) => Gen.iso19111.model.EngineeringDatum.name (α := α) object | Gen.iso19111.factory.AuthorityObject.DatumEnsemble object => Gen.iso19111.model.DatumEnsemble.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Crs object => Gen.iso19111.model.Crs.name (α := α) object | Gen.iso19111.factory.AuthorityObject.PrimeMeridian object => Gen.iso19111.model.PrimeMeridian.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Operation object => Gen.iso19111.model.CoordinateOperation.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Extent _ | Gen.iso19111.factory.AuthorityObject.Unit _ => ""

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.objects_from_name_matched {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (tables : (Array String)) (mode : Gen.iso19111.factory.NameMatch) (limit : Int) (load : ((Gen.iso19111.factory.AuthorityFactory α) → Gen.iso19111.factory.NameRow → (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)))) : (Except Gen.iso19111.model.FactoryError (Array ((Gen.iso19111.factory.AuthorityObject α) × String))) := do
  let (name'1, deprecated) := match Rs.stripSuffix name (Rs.pStr " (deprecated)") with | some stripped => (stripped, Gen.iso19111.factory.DeprecatedFilter.Only) | none => (name, Gen.iso19111.factory.DeprecatedFilter.Any)
  let canonical := (Gen.iso19111.factory.canonical_search_name (α := α)) name'1
  if (Int.ofNat (Rs.chars canonical).size) ≤ (1 : Int) then
    return #[]
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.name_rows (α := α) self tables name'1 mode limit deprecated
  let rows := t'2
  let mut seen : (Array String) := #[]
  let mut built : (Array (Gen.iso19111.factory.BuiltObject α)) := #[]
  let mut first := true
  let mut first_deprecated := false
  let mut exact_official := (0 : Int)
  let mut exact_alias := (0 : Int)
  let mut first_class : (Option Int) := none
  let mut one_class := true
  for row in rows do
    if (mode = Gen.iso19111.factory.NameMatch.Approximate) ∧ (¬ (((Gen.iso19111.factory.approximate_name (α := α)) row.matched_name name'1 canonical) = true)) then
      continue
    let key := row.authority ++ "\x00" ++ row.code
    let t'3 := !(seen.contains key)
    seen := Rs.setPut (some Rs.cmpS) seen key
    if ¬ (t'3 = true) then
      continue
    if first = true then
      first_deprecated := row.deprecated
      first := false
    if ((row.deprecated = true) ∧ (¬ (built.isEmpty = true))) ∧ (¬ (first_deprecated = true)) then
      break
    let .ok object := load (Gen.iso19111.factory.AuthorityFactory.child (α := α) self row.authority) row
      | continue
    if ((Gen.iso19111.factory.equivalent_object_name (α := α)) (Gen.iso19111.factory.AuthorityObject.name (α := α) object) name'1) = true then
      exact_official := exact_official + (1 : Int)
    else
      if ((Gen.iso19111.factory.equivalent_object_name (α := α)) row.matched_name name'1) = true then
        exact_alias := exact_alias + (1 : Int)
    let class' := Gen.iso19111.factory.AuthorityObject.class' (α := α) object
    match first_class with
    | some kept =>
      if kept ≠ class' then
        one_class := false
    | _ =>
      first_class := some class'
    built := built.push ({ matched_name := row.matched_name, object := object } : (Gen.iso19111.factory.BuiltObject α))
    if (limit > (0 : Int)) ∧ ((Int.ofNat built.size) = limit) then
      break
  if ((mode = Gen.iso19111.factory.NameMatch.Exact) ∧ ((exact_official + exact_alias) ≥ (1 : Int))) ∧ (one_class = true) then
    let alias_only := decide (exact_official = (0 : Int))
    built := built.filter (fun (item : (Gen.iso19111.factory.BuiltObject α)) => ((Gen.iso19111.factory.equivalent_object_name (α := α)) (Gen.iso19111.factory.AuthorityObject.name (α := α) item.object) name'1) || (alias_only && ((Gen.iso19111.factory.equivalent_object_name (α := α)) item.matched_name name'1)))
  built := Rs.sortBy (fun (left : (Gen.iso19111.factory.BuiltObject α)) (right : (Gen.iso19111.factory.BuiltObject α)) => Ordering.then (Ordering.then (Rs.cmpI (Rs.slen (Gen.iso19111.factory.AuthorityObject.name (α := α) left.object)) (Rs.slen (Gen.iso19111.factory.AuthorityObject.name (α := α) right.object))) (Rs.cmpI (Int.ofNat (Gen.iso19111.factory.AuthorityObject.identifiers (α := α) left.object).size) (Int.ofNat (Gen.iso19111.factory.AuthorityObject.identifiers (α := α) right.object).size))) ((Gen.iso19111.factory.order_of_identifiers (α := α)) (Gen.iso19111.factory.AuthorityObject.identifiers (α := α) left.object) (Gen.iso19111.factory.AuthorityObject.identifiers (α := α) right.object))) built
  return built.map (fun (item : (Gen.iso19111.factory.BuiltObject α)) => (item.object, item.matched_name))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.objects_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (tables : (Array String)) (mode : Gen.iso19111.factory.NameMatch) (limit : Int) (load : ((Gen.iso19111.factory.AuthorityFactory α) → Gen.iso19111.factory.NameRow → (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.AuthorityObject α))) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.objects_from_name_matched (α := α) self name tables mode limit load
  return t'1.map (fun ((object, _) : ((Gen.iso19111.factory.AuthorityObject α) × String)) => object)

@[nospecialize] def Gen.iso19111.factory.pivot_allowed {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (pivot : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let (source'1, target'2, pivot'3) := (Gen.iso19111.model.Crs.name (α := α) source, Gen.iso19111.model.Crs.name (α := α) target, Gen.iso19111.model.Crs.name (α := α) pivot)
  if (((Rs.startsWith source'1 (Rs.pStr "ETRF")) = true) ∧ ((Rs.startsWith target'2 (Rs.pStr "ETRF")) = true)) ∧ ((Rs.startsWith pivot'3 (Rs.pStr "ITRF")) = true) then
    let year := fun (text : String) => (let value := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (String.ofList (Rs.takeWhileA (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.chars text)).toList)).toOption.getD (0 : Int); if (decide ((80 : Int) ≤ value) && decide (value ≤ (99 : Int))) = true then (value + (1900 : Int)) else value)
    let (source_year, target_year, pivot_year) := (year (Rs.sliceStr source'1 (4 : Int) (Rs.slen source'1)), year (Rs.sliceStr target'2 (4 : Int) (Rs.slen target'2)), year (Rs.sliceStr pivot'3 (4 : Int) (Rs.slen pivot'3)))
    if (((source_year > (0 : Int)) ∧ (target_year > (0 : Int))) ∧ (pivot_year > (0 : Int))) ∧ ((pivot_year < (Rs.imin source_year target_year)) ∨ (pivot_year > (Rs.imax source_year target_year))) then
      return false
  return !(((Rs.startsWith source'1 (Rs.pStr "NAD83(CSRS)")) && (Rs.startsWith target'2 (Rs.pStr "NAD83(CSRS)"))) && ((decide (pivot'3 = "NAD83")) || (decide (pivot'3 = "WGS 84"))))

@[nospecialize] def Gen.iso19111.factory.member_of_ensemble {α : Type} [Num α] (member : (Gen.iso19111.model.Crs α)) (ensemble : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let (some datum, some ensemble'1) := ((Gen.iso19111.equiv.geodetic_frame (α := α)) member, (Gen.iso19111.factory.ensemble_of (α := α)) ensemble)
    | return false
  return (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble'1).any (fun (candidate : (Gen.iso19111.model.Datum α)) => Gen.iso19111.model.GeodeticReferenceFrame.is_equivalent_to_datum (α := α) datum candidate)

@[nospecialize] def Gen.iso19111.factory.ensemble_step_applies {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  (let source_ensemble := ((Gen.iso19111.factory.ensemble_of (α := α)) source).isSome; let target_ensemble := ((Gen.iso19111.factory.ensemble_of (α := α)) target).isSome; let gda := fun (name : String) => (decide (name = "GDA94")) || (decide (name = "GDA2020")); ((((((!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Rs.bitOr (Rs.bitOr (Gen.iso19111.factory.GUARD_GEOG_ALTERNATIVE (α := α) : Int) (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)) (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)))) && (decide (source_ensemble ≠ target_ensemble))) && (!((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target))) && (!(source_ensemble && ((Gen.iso19111.factory.member_of_ensemble (α := α)) target source)))) && (!(target_ensemble && ((Gen.iso19111.factory.member_of_ensemble (α := α)) source target)))) && (!((gda (Gen.iso19111.model.Crs.name (α := α) source)) && (decide ((Gen.iso19111.model.Crs.name (α := α) target) = "WGS 84"))))) && (!((decide ((Gen.iso19111.model.Crs.name (α := α) source) = "WGS 84")) && (gda (Gen.iso19111.model.Crs.name (α := α) target)))))

@[nospecialize] def Gen.iso19111.factory.only_ensemble_null_operations {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : Bool :=
  ((!operations.isEmpty) && (operations.all (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Id.run do
          let Gen.iso19111.model.CoordinateOperation.Concatenated concatenated := operation
            | return false
          return (concatenated.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (Id.run do
                  let operation'2 := step.operation
                  let is_proj := (match operation'2 with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.identifiers (α := α) conversion | Gen.iso19111.model.CoordinateOperation.Transformation transformation => Gen.iso19111.model.Transformation.identifiers (α := α) transformation | Gen.iso19111.model.CoordinateOperation.Concatenated _ => #[]).any (fun (id' : Gen.iso19111.model.Identifier) => Rs.contains (Gen.iso19111.model.Identifier.code_space' (α := α) id') (Rs.pStr "PROJ"))
                  if ¬ (is_proj = true) then
                    return false
                  let (some source, some target) := (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation'2, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation'2)
                    | return false
                  return ((Gen.iso19111.factory.member_of_ensemble (α := α)) source target) || ((Gen.iso19111.factory.member_of_ensemble (α := α)) target source))))))))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_datums_by_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticReferenceFrame α))) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.objects_from_name (α := α) self name #["geodetic_datum"] Gen.iso19111.factory.NameMatch.Exact (0 : Int) (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) => Except.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic datum)) (Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory row.code))
  let found := t'1
  let mut out : (Array (Gen.iso19111.model.GeodeticReferenceFrame α)) := #[]
  for object in found do
    match object with
    | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic datum) =>
      out := out.push datum
    | _ =>
      pure ()
  return out

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_vertical_crs_by_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.VerticalCRS α))) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.objects_from_name (α := α) self name #["vertical_crs"] mode (0 : Int) (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) => Except.map (fun (crs : (Gen.iso19111.model.VerticalCRS α)) => Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Vertical crs)) (Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) factory row.code))
  let found := t'1
  let mut out : (Array (Gen.iso19111.model.VerticalCRS α)) := #[]
  for object in found do
    match object with
    | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Vertical crs) =>
      out := out.push crs
    | _ =>
      pure ()
  return out

end ProjModel
