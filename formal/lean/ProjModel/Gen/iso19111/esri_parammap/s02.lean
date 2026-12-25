-- Written by formal/extract from src/iso19111/esri_parammap.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.esri_parammap.s00
import ProjModel.Gen.iso19111.esri_parammap.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.esri_parammap.squared_eccentricity {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : α :=
  (let inverse_flattening := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid; let flattening := if ¬ Num.eq inverse_flattening (0.0 : α) then ((1.0 : α) / inverse_flattening) else (0.0 : α); flattening * ((2.0 : α) - flattening))

@[nospecialize] def Gen.iso19111.esri_parammap.spherical_or_ellipsoidal {α : Type} [Num α] (method : Gen.iso19111.parammap.MethodMap) (surface : Gen.iso19111.esri_parammap.ReferenceSurface) : Gen.iso19111.parammap.MethodMap := Id.run do
  let sphere := match surface with | Gen.iso19111.esri_parammap.ReferenceSurface.Sphere => true | _ => false
  let mut t'1 : Int := default
  match method.epsg_code with
  | 9834 | 9835 =>
    if sphere = true then
      t'1 := (9834 : Int)
    else
      t'1 := (9835 : Int)
  | 1027 | 9820 =>
    if sphere = true then
      t'1 := (1027 : Int)
    else
      t'1 := (9820 : Int)
  | 1028 | 1029 =>
    if sphere = true then
      t'1 := (1029 : Int)
    else
      t'1 := (1028 : Int)
  | _ =>
    return method
  let code := t'1
  return ((Gen.iso19111.parammap.method_by_code (α := α)) code).getD method

@[nospecialize] def Gen.iso19111.esri_parammap.import_esri_projection {α : Type} [Num α] (esri_name : String) (crs_name : String) (parameters : (Array (String × String))) (surface : Gen.iso19111.esri_parammap.ReferenceSurface) (choice : Gen.iso19111.esri_parammap.EsriRowChoice) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.esri_parammap.EsriImported α))) := do
  let candidates := (Gen.iso19111.esri_parammap.ESRI_METHODS (α := α) : (Array Gen.iso19111.esri_parammap.EsriMethod)).filter (fun (method : Gen.iso19111.esri_parammap.EsriMethod) => Rs.eqIgnoreCase method.esri_name esri_name)
  if candidates.isEmpty = true then
    return none
  let mut present := parameters.map (fun ((name, value) : (String × String)) => (name, value))
  let mut best_index : (Option Int) := none
  let mut best_hits := (-1 : Int)
  for (index, mapping) in candidates.mapIdx fun k x => ((k : Int), x) do
    let (t'1, t'2) := Gen.iso19111.esri_parammap.score_esri_row (α := α) mapping present
    present := t'2
    let some score := t'1
      | continue
    let dominated := (decide (choice = Gen.iso19111.esri_parammap.EsriRowChoice.Guessed)) && (decide (score.misses ≥ score.hits))
    if (score.hits > best_hits) ∧ (¬ (dominated = true)) then
      best_hits := score.hits
      best_index := some index
  let some mapping := Option.map (fun (index : Int) => Rs.idx candidates index) best_index
    | return none
  let mut alias : (Array (String × String)) := #[]
  for param in mapping.params do
    match (Gen.iso19111.esri_parammap.wkt2_link (α := α)) param with
    | some (esri, wkt2) =>
      let t'4 := Gen.iso19111.esri_parammap.set_alias (α := α) alias wkt2 esri
      alias := t'4
    | _ =>
      pure ()
  let mut method_name := mapping.wkt2_name
  if ((Rs.eqIgnoreCase esri_name "Krovak") = true) ∧ ((Rs.contains crs_name (Rs.pStr "_East_North")) = true) then
    method_name := "Krovak (North Orientated)"
  let some method := (Gen.iso19111.parammap.method_by_name (α := α)) method_name
    | return none
  let mut method := method
  if (Rs.eqIgnoreCase esri_name "Stereographic") = true then
    let at_pole := (Option.map (fun (latitude : α) => decide (Num.eq (Num.abs latitude) (90.0 : α))) (((Gen.iso19111.esri_parammap.param_text (α := α)) present "Latitude_Of_Origin").bind (fun (latitude : String) => (Rs.parseF (Rs.trim latitude) : Except Unit α).toOption))).getD false
    if at_pole = true then
      match (Gen.iso19111.parammap.method_by_code (α := α)) (9810 : Int) with
      | some polar =>
        method := polar
      | _ =>
        pure ()
  method := (Gen.iso19111.esri_parammap.spherical_or_ellipsoidal (α := α)) method surface
  if (method.epsg_code = (1028 : Int)) ∧ ((Rs.eqIgnoreCase esri_name "Plate_Carree") = true) then
    let t'6 := Gen.iso19111.esri_parammap.set_alias (α := α) alias "Latitude of 1st standard parallel" "Standard_Parallel_1"
    alias := t'6
    let t'8 := Gen.iso19111.esri_parammap.set_param (α := α) present "Standard_Parallel_1" "0"
    present := t'8
  else
    if (((decide ((method.epsg_code = (9812 : Int)) ∨ (method.epsg_code = (9815 : Int)))) = true) ∧ (¬ ((Rs.eqIgnoreCase esri_name "Rectified_Skew_Orthomorphic_Natural_Origin") = true))) ∧ (¬ ((Rs.eqIgnoreCase esri_name "Rectified_Skew_Orthomorphic_Center") = true)) then
      let t'10 := Gen.iso19111.esri_parammap.set_alias (α := α) alias "Angle from Rectified to Skew Grid" "Azimuth"
      alias := t'10
  let mut imported : (Array (Gen.iso19111.esri_parammap.EsriImportedParam α)) := #[]
  for param in method.params do
    let some esri := Option.map (fun ((_, esri) : (String × String)) => esri) (alias.reverse.find? (fun ((wkt2, _) : (String × String)) => decide (wkt2 = param.wkt2_name)))
      | continue
    let some text := ((Gen.iso19111.esri_parammap.param_text (α := α)) present esri).or ((Gen.iso19111.esri_parammap.equivalent_text (α := α)) present esri)
      | continue
    let t'11 ← (Gen.iso19111.esri_parammap.parse_esri_number (α := α)) text
    imported := imported.push ({ name := param.wkt2_name, epsg_code := param.epsg_code, value := t'11 } : (Gen.iso19111.esri_parammap.EsriImportedParam α))
  let conversion_name := if (Rs.eqIgnoreCase esri_name "Gauss_Kruger") = true then "unknown (Gauss Kruger)" else "unknown"
  return some ({ method_name := method.wkt2_name, epsg_code := method.epsg_code, conversion_name := conversion_name, parameters := imported } : (Gen.iso19111.esri_parammap.EsriImported α))

@[nospecialize] def Gen.iso19111.esri_parammap.measure_by_code {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : Int) : (Option (Gen.iso19111.model.Measure α)) := do
  let t'1 ← conversion.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) parameter.code).toOption = (some code)))
  let parameter := t'1
  match parameter.value with
  | Gen.iso19111.model.ParameterValue.Measure measure =>
    some measure
  | _ =>
    none

@[nospecialize] def Gen.iso19111.esri_parammap.numeric {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : Int) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : α :=
  (Option.map (fun (measure : (Gen.iso19111.model.Measure α)) => Gen.iso19111.model.Measure.convert_to (α := α) measure unit) ((Gen.iso19111.esri_parammap.measure_by_code (α := α)) conversion code)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.esri_parammap.si_value {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : Int) : α :=
  (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) ((Gen.iso19111.esri_parammap.measure_by_code (α := α)) conversion code)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.esri_parammap.rectified_angle_is_azimuth {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : Bool :=
  decide ((Num.abs (((Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8813 : Int)) - ((Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8814 : Int)))) < (1.0e-15 : α))

@[nospecialize] def Gen.iso19111.esri_parammap.esri_method {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (name : String) (epsg_code : Int) (target_name : (Option String)) : (Option Gen.iso19111.esri_parammap.EsriChoice) := do
  let t'1 ← (Gen.iso19111.esri_parammap.first_mapping (α := α)) name epsg_code
  let mapping := t'1
  let target_has := fun (text : String) => (Option.map (fun (target : String) => (Gen.iso19111.esri_parammap.contains_ci (α := α)) target text) target_name).getD false
  let choice := match mapping.epsg_code with | 1028 | 1029 => (if ((target_has "Plate Carree") = true) ∧ (Num.eq ((Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8801 : Int)) (0.0 : α)) then ({ name := "Plate_Carree", params := (Gen.iso19111.esri_parammap.PARAMS_PLATE_CARREE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice) else ({ name := "Equidistant_Cylindrical", params := (Gen.iso19111.esri_parammap.PARAMS_EQUIDISTANT_CYLINDRICAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice)) | 9807 => (if ((((Gen.iso19111.esri_parammap.contains_ci (α := α)) (Gen.iso19111.model.Conversion.name (α := α) conversion) "Gauss Kruger") = true) ∨ ((target_has "Gauss") = true)) ∨ ((target_has "GK_") = true) then ({ name := "Gauss_Kruger", params := (Gen.iso19111.esri_parammap.PARAMS_GAUSS_KRUGER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice) else ({ name := "Transverse_Mercator", params := (Gen.iso19111.esri_parammap.PARAMS_TRANSVERSE_MERCATOR (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice)) | 9812 => (if ((Gen.iso19111.esri_parammap.rectified_angle_is_azimuth (α := α)) conversion) = true then ({ name := "Hotine_Oblique_Mercator_Azimuth_Natural_Origin", params := (Gen.iso19111.esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_NATURAL_ORIGIN (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice) else ({ name := "Rectified_Skew_Orthomorphic_Natural_Origin", params := (Gen.iso19111.esri_parammap.PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_NATURAL_ORIGIN (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice)) | 9815 => (if ((Gen.iso19111.esri_parammap.rectified_angle_is_azimuth (α := α)) conversion) = true then ({ name := "Hotine_Oblique_Mercator_Azimuth_Center", params := (Gen.iso19111.esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_CENTER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice) else ({ name := "Rectified_Skew_Orthomorphic_Center", params := (Gen.iso19111.esri_parammap.PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_CENTER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriChoice)) | 9810 => (let ups := (Option.map (fun (target : String) => (decide (target = "WGS 84 / UPS North (E,N)")) || (decide (target = "WGS 84 / UPS South (E,N)"))) target_name).getD false; ({ name := if ups = true then "Polar_Stereographic_Variant_A" else "Stereographic", params := mapping.params } : Gen.iso19111.esri_parammap.EsriChoice)) | 9829 => ({ name := if ((Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8832 : Int)) > (0.0 : α) then "Stereographic_North_Pole" else "Stereographic_South_Pole", params := mapping.params } : Gen.iso19111.esri_parammap.EsriChoice) | 9834 | 9835 => ({ name := if (Num.abs (((Gen.iso19111.esri_parammap.numeric (α := α)) conversion (8823 : Int) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) - (30.0 : α))) < (1.0e-10 : α) then "Behrmann" else "Cylindrical_Equal_Area", params := mapping.params } : Gen.iso19111.esri_parammap.EsriChoice) | _ => ({ name := mapping.esri_name, params := mapping.params } : Gen.iso19111.esri_parammap.EsriChoice)
  some choice

@[nospecialize] def Gen.iso19111.esri_parammap.find_parameter {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (wkt2_name : String) (epsg_code : Int) : (Option (Gen.iso19111.model.Parameter α)) :=
  (let by_code := conversion.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (decide (epsg_code ≠ (0 : Int))) && (decide ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) parameter.code).toOption = (some epsg_code)))); by_code.or (conversion.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.buildop.names_match (α := α)) parameter.name wkt2_name)))

end ProjModel
