-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.factory.operation_crs_name {α : Type} [Num α] (kind : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : String := Id.run do
  let mut source_qualifier : String := ""
  let mut target_qualifier : String := ""
  if (Gen.iso19111.model.Crs.name (α := α) source) = (Gen.iso19111.model.Crs.name (α := α) target) then
    source_qualifier := (Gen.iso19111.factory.crs_qualifier (α := α)) source
    target_qualifier := (Gen.iso19111.factory.crs_qualifier (α := α)) target
    if source_qualifier = target_qualifier then
      source_qualifier := ""
      target_qualifier := ""
  return kind ++ " from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ source_qualifier ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ target_qualifier

def Gen.iso19111.factory.geographic_geocentric {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Conversion α)) :=
  (let name := (Gen.iso19111.factory.operation_crs_name (α := α)) "Conversion" source target; Option.map (fun (conversion : (Gen.iso19111.model.Conversion α)) => Gen.iso19111.model.Conversion.with_endpoints (α := α) conversion source target) ((Gen.iso19111.model.Conversion.create_geographic_geocentric (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name)).toOption)

def Gen.iso19111.factory.geographic_geocentric_link {α : Type} [Num α] (from' : (Gen.iso19111.model.Crs α)) (to : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Conversion α)) := Id.run do
  if (Gen.iso19111.model.Crs.name (α := α) from') ≠ (Gen.iso19111.model.Crs.name (α := α) to) then
    return none
  let from_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) from').isSome
  let to_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) to).isSome
  if ((from_geographic = true) ∧ (((Gen.iso19111.factory.is_geocentric_crs (α := α)) to) = true)) ∨ ((((Gen.iso19111.factory.is_geocentric_crs (α := α)) from') = true) ∧ (to_geographic = true)) then
    return (Gen.iso19111.factory.geographic_geocentric (α := α)) from' to
  else
    return none

def Gen.iso19111.factory.append_geographic_geocentric_tail {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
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

def Gen.iso19111.factory.datum_identity {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (String × String)) := do
  let ensemble := match crs with | Gen.iso19111.model.Crs.Geographic geographic => Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geographic | Gen.iso19111.model.Crs.Geodetic geodetic => Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic | _ => none
  match ensemble.bind (fun (ensemble'1 : (Gen.iso19111.model.DatumEnsemble α)) => Rs.getO ensemble'1.identified.identifiers 0) with
  | some identifier =>
    return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
  | _ =>
    pure ()
  let t'2 ← (Gen.iso19111.equiv.geodetic_frame (α := α)) crs
  let frame := t'2
  match Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame) 0 with
  | some identifier =>
    return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
  | _ =>
    pure ()
  let name := Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame
  if ((name ≠ "unknown") ∧ (name ≠ "unnamed")) ∧ (¬ (name.isEmpty = true)) then
    match Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name #[Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame] Gen.iso19111.factory.NameMatch.Exact (2 : Int) with
    | .ok matches' =>
      let t'5 := matches'
      let part__6 := t'5
      if ((part__6.size = 1) ∧ ((match Rs.idx part__6 0 with | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic found) => true | _ => false) = true)) then
        let (found) := (match Rs.idx part__6 0 with | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic found) => (found) | _ => default : (Gen.iso19111.model.GeodeticReferenceFrame α))
        if (Gen.iso19111.model.GeodeticReferenceFrame.is_equivalent_to (α := α) frame found) = true then
          match Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) found) 0 with
          | some identifier =>
            return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
          | _ =>
            pure ()
      else
        match t'5 with
        | _ =>
          pure ()
    | _ =>
      pure ()
  let t'10 ← match crs with | Gen.iso19111.model.Crs.Geographic geographic => Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geographic | Gen.iso19111.model.Crs.Geodetic geodetic => Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic | _ => none
  let ensemble'11 := t'10
  let t'12 ← Rs.getO (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble'11) 0
  let identifier := t'12
  some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)

def Gen.iso19111.factory.member_of_ensemble {α : Type} [Num α] (member : (Gen.iso19111.model.Crs α)) (ensemble : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let (some datum, some ensemble'1) := ((Gen.iso19111.equiv.geodetic_frame (α := α)) member, (Gen.iso19111.factory.ensemble_of (α := α)) ensemble)
    | return false
  return (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble'1).any (fun (candidate : (Gen.iso19111.model.Datum α)) => Gen.iso19111.model.GeodeticReferenceFrame.is_equivalent_to_datum (α := α) datum candidate)

def Gen.iso19111.factory.ensemble_step_applies {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  (let source_ensemble := ((Gen.iso19111.factory.ensemble_of (α := α)) source).isSome; let target_ensemble := ((Gen.iso19111.factory.ensemble_of (α := α)) target).isSome; let gda := fun (name : String) => (decide (name = "GDA94")) || (decide (name = "GDA2020")); ((((((!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Rs.bitOr (Rs.bitOr (Gen.iso19111.factory.GUARD_GEOG_ALTERNATIVE (α := α) : Int) (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)) (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)))) && (decide (source_ensemble ≠ target_ensemble))) && (!((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target))) && (!(source_ensemble && ((Gen.iso19111.factory.member_of_ensemble (α := α)) target source)))) && (!(target_ensemble && ((Gen.iso19111.factory.member_of_ensemble (α := α)) source target)))) && (!((gda (Gen.iso19111.model.Crs.name (α := α) source)) && (decide ((Gen.iso19111.model.Crs.name (α := α) target) = "WGS 84"))))) && (!((decide ((Gen.iso19111.model.Crs.name (α := α) source) = "WGS 84")) && (gda (Gen.iso19111.model.Crs.name (α := α) target)))))

def Gen.iso19111.factory.only_ensemble_null_operations {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : Bool :=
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

def Gen.iso19111.factory.AuthorityObject.NamedAuthorityObject_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityObject α)) : String :=
  match self with | Gen.iso19111.factory.AuthorityObject.Ellipsoid object => Gen.iso19111.model.Ellipsoid.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic object) => Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical object) => Gen.iso19111.model.VerticalReferenceFrame.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering object) => Gen.iso19111.model.EngineeringDatum.name (α := α) object | Gen.iso19111.factory.AuthorityObject.DatumEnsemble object => Gen.iso19111.model.DatumEnsemble.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Crs object => Gen.iso19111.model.Crs.name (α := α) object | Gen.iso19111.factory.AuthorityObject.PrimeMeridian object => Gen.iso19111.model.PrimeMeridian.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Operation object => Gen.iso19111.model.CoordinateOperation.name (α := α) object | Gen.iso19111.factory.AuthorityObject.Extent _ | Gen.iso19111.factory.AuthorityObject.Unit _ => ""

def Gen.iso19111.factory.crs_with_same_datum {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (crs : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Array (String × String))) := do
  let some (datum_auth, datum_code) := (Gen.iso19111.factory.datum_identity (α := α)) crs db
    | return #[]
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) db "SELECT auth_name, code FROM geodetic_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0" #[datum_auth, datum_code]
  let mut list := t'1.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))))
  if list.isEmpty = true then
    let (auth, code) := (Gen.iso19111.factory.identity_of (α := α)) crs
    list := list.push (auth, code)
  return list

def Gen.iso19111.factory.pivot_allowed {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (pivot : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let (source'1, target'2, pivot'3) := (Gen.iso19111.model.Crs.name (α := α) source, Gen.iso19111.model.Crs.name (α := α) target, Gen.iso19111.model.Crs.name (α := α) pivot)
  if (((Rs.startsWith source'1 (Rs.pStr "ETRF")) = true) ∧ ((Rs.startsWith target'2 (Rs.pStr "ETRF")) = true)) ∧ ((Rs.startsWith pivot'3 (Rs.pStr "ITRF")) = true) then
    let year := fun (text : String) => (let value := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (String.ofList (Rs.takeWhileA (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.chars text)).toList)).toOption.getD (0 : Int); if (decide ((80 : Int) ≤ value) && decide (value ≤ (99 : Int))) = true then (value + (1900 : Int)) else value)
    let (source_year, target_year, pivot_year) := (year (Rs.sliceStr source'1 (4 : Int) (Rs.slen source'1)), year (Rs.sliceStr target'2 (4 : Int) (Rs.slen target'2)), year (Rs.sliceStr pivot'3 (4 : Int) (Rs.slen pivot'3)))
    if (((source_year > (0 : Int)) ∧ (target_year > (0 : Int))) ∧ (pivot_year > (0 : Int))) ∧ ((pivot_year < (Rs.imin source_year target_year)) ∨ (pivot_year > (Rs.imax source_year target_year))) then
      return false
  return !(((Rs.startsWith source'1 (Rs.pStr "NAD83(CSRS)")) && (Rs.startsWith target'2 (Rs.pStr "NAD83(CSRS)"))) && ((decide (pivot'3 = "NAD83")) || (decide (pivot'3 = "WGS 84"))))

end ProjModel
