-- Written by formal/extract from src/iso19111/factory.rs, src/iso19111/identify.rs, src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.bound.s04
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.identify.s00
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.identify.s06
import ProjModel.Gen.iso19111.identify.s09
import ProjModel.Gen.iso19111.identify.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s13
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle (α : Type) [Num α] where
  iso19111_factory_AuthorityFactory_create_compound_crs_from_existing : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.CompoundCRS α)), (Array (Gen.iso19111.model.CompoundCRS α))
  iso19111_factory_AuthorityFactory_create_projected_crs_from_existing : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.ProjectedCRS α)), (Array (Gen.iso19111.model.ProjectedCRS α))
  iso19111_identify_identify_base : ∀ (base : (Gen.iso19111.model.GeodeticCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))), (Array ((Gen.iso19111.model.Crs α) × Int))
  iso19111_identify_identify_projected_general : ∀ (source : (Gen.iso19111.model.ProjectedCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))), (Array ((Gen.iso19111.model.ProjectedCRS α) × Int))
  iso19111_model_BoundCRS_identify_with : ∀ (self : (Gen.iso19111.model.BoundCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))), (Array ((Gen.iso19111.model.Crs α) × Int))
  iso19111_model_CompoundCRS_identify_with : ∀ (self : (Gen.iso19111.model.CompoundCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))), (Array ((Gen.iso19111.model.Crs α) × Int))
  iso19111_model_Crs_identify_with : ∀ (self : (Gen.iso19111.model.Crs α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))), (Array ((Gen.iso19111.model.Crs α) × Int))
  iso19111_model_ProjectedCRS_identify_with : ∀ (self : (Gen.iso19111.model.ProjectedCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))), (Array ((Gen.iso19111.model.Crs α) × Int))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.CompoundCRS α)) : (Array (Gen.iso19111.model.CompoundCRS α)) := Id.run do
  let components := Gen.iso19111.model.CompoundCRS.components' (α := α) crs
  if (Int.ofNat components.size) ≠ (2 : Int) then
    return #[]
  let horizontal := (rec' ()).iso19111_model_Crs_identify_with (Rs.idx components (0 : Int)) (some self)
  let vertical := (rec' ()).iso19111_model_Crs_identify_with (Rs.idx components (1 : Int)) (some self)
  if (horizontal.isEmpty = true) ∧ (vertical.isEmpty = true) then
    return #[]
  let mut sql := "SELECT auth_name, code FROM compound_crs WHERE deprecated = 0 AND "
  let mut params : (Array String) := #[]
  let mut add_and := false
  if ¬ (horizontal.isEmpty = true) then
    let (t'1, t'2) := Gen.iso19111.factory.auth_name_code_in (α := α) horizontal params "horiz_crs_"
    params := t'2
    sql := sql ++ t'1
    add_and := true
  if ¬ (vertical.isEmpty = true) then
    if add_and = true then
      sql := sql ++ " AND "
    let (t'3, t'4) := Gen.iso19111.factory.auth_name_code_in (α := α) vertical params "vertical_crs_"
    params := t'4
    sql := sql ++ t'3
    add_and := true
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    if add_and = true then
      sql := sql ++ " AND "
    sql := sql ++ "auth_name = ?"
    params := params.push self.authority
  let .ok rows := Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db sql params
    | return #[]
  return rows.filterMap (fun (row : (Array String)) => (Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Rs.idx row (0 : Int))) (Rs.idx row (1 : Int))).toOption)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_existing.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.ProjectedCRS α)) : (Array (Gen.iso19111.model.ProjectedCRS α)) := Id.run do
  let conversion := Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) crs
  let method := Gen.iso19111.model.Conversion.method' (α := α) conversion
  let method_code := (Gen.iso19111.factory.epsg_code_of_identifiers (α := α)) (Gen.iso19111.model.OperationMethod.identifiers (α := α) method)
  if method_code = (0 : Int) then
    return #[]
  let base := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs
  let mut candidates := (rec' ()).iso19111_model_Crs_identify_with (Gen.iso19111.model.Crs.Geodetic base) (some self)
  match base with
  | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
    match (Gen.iso19111.factory.geographic_with_other_axis_order (α := α)) geographic with
    | some other =>
      candidates := candidates ++ ((rec' ()).iso19111_model_Crs_identify_with (Gen.iso19111.model.Crs.Geographic other) (some self))
    | _ =>
      pure ()
  | _ =>
    pure ()
  let base_axis_unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) base)) (0 : Int))
  let some base_ellipsoid := Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) base
    | return #[]
  let semi_major := Gen.iso19111.model.Measure.value' (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) base_ellipsoid)
  let mut sql := "SELECT projected_crs.auth_name, projected_crs.code, projected_crs.name FROM projected_crs JOIN conversion_table conv ON projected_crs.conversion_auth_name = conv.auth_name AND projected_crs.conversion_code = conv.code JOIN geodetic_crs gcrs ON gcrs.auth_name = projected_crs.geodetic_crs_auth_name AND gcrs.code = projected_crs.geodetic_crs_code JOIN geodetic_datum datum ON datum.auth_name = gcrs.datum_auth_name AND datum.code = gcrs.datum_code JOIN ellipsoid ellps ON ellps.auth_name = datum.ellipsoid_auth_name AND ellps.code = datum.ellipsoid_code WHERE abs(ellps.semi_major_axis - ?) <= 1e-4 * ellps.semi_major_axis AND projected_crs.deprecated = 0 AND "
  let mut params := #[(Gen.iso19111.wkt.format_g (α := α)) semi_major (15 : Int)]
  if ¬ (candidates.isEmpty = true) then
    let (t'3, t'4) := Gen.iso19111.factory.auth_name_code_in (α := α) candidates params "projected_crs.geodetic_crs_"
    params := t'4
    sql := sql ++ t'3
    sql := sql ++ " AND "
  sql := sql ++ "conv.method_auth_name = 'EPSG' AND conv.method_code = ?"
  params := params.push (toString method_code)
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND projected_crs.auth_name = ?"
    params := params.push self.authority
  let mut has_lat_1st := false
  let mut lat_1st := (0.0 : α)
  let mut param_lat_1st := (0 : Int)
  let mut has_lat_2nd := false
  let mut lat_2nd := (0.0 : α)
  let mut param_lat_2nd := (0 : Int)
  for (index, parameter) in (Gen.iso19111.model.Conversion.parameters' (α := α) conversion).mapIdx fun k x => ((k : Int), x) do
    let i_param := index + (1 : Int)
    let param_code := (Gen.iso19111.factory.epsg_code_of_parameter (α := α)) parameter
    let Gen.iso19111.model.ParameterValue.Measure measure := Gen.iso19111.model.Parameter.value' (α := α) parameter
      | break
    if param_code ≤ (0 : Int) then
      break
    if (((Gen.iso19111.factory.same_unit (α := α)) (Gen.iso19111.model.Measure.unit' (α := α) measure) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) = true) ∧ (((Gen.iso19111.factory.same_unit (α := α)) (Gen.iso19111.model.Measure.unit' (α := α) measure) base_axis_unit) = true) then
      if method_code = (Gen.iso19111.factory.EPSG_METHOD_LCC_2SP (α := α) : Int) then
        if param_code = (Gen.iso19111.factory.EPSG_PARAMETER_LAT_1ST_STD_PARALLEL (α := α) : Int) then
          has_lat_1st := true
          lat_1st := Gen.iso19111.model.Measure.value' (α := α) measure
          param_lat_1st := i_param
          continue
        else
          if param_code = (Gen.iso19111.factory.EPSG_PARAMETER_LAT_2ND_STD_PARALLEL (α := α) : Int) then
            has_lat_2nd := true
            lat_2nd := Gen.iso19111.model.Measure.value' (α := α) measure
            param_lat_2nd := i_param
            continue
      sql := sql ++ (" AND conv.param" ++ (toString i_param) ++ "_code = ? AND conv.param" ++ (toString i_param) ++ "_auth_name = 'EPSG' AND conv.param" ++ (toString i_param) ++ "_value BETWEEN ? AND ?")
      params := params.push (toString param_code)
      params := params.push (Num.disp ((Gen.iso19111.model.Measure.value' (α := α) measure) - (1.0 : α)))
      params := params.push (Num.disp ((Gen.iso19111.model.Measure.value' (α := α) measure) + (1.0 : α)))
  if ((method_code = (Gen.iso19111.factory.EPSG_METHOD_LCC_2SP (α := α) : Int)) ∧ (has_lat_1st = true)) ∧ (has_lat_2nd = true) then
    sql := sql ++ (" AND conv.param" ++ (toString param_lat_1st) ++ "_code = ? AND conv.param" ++ (toString param_lat_1st) ++ "_auth_name = 'EPSG' AND conv.param" ++ (toString param_lat_2nd) ++ "_code = ? AND conv.param" ++ (toString param_lat_2nd) ++ "_auth_name = 'EPSG' AND ((")
    params := params.push (toString (Gen.iso19111.factory.EPSG_PARAMETER_LAT_1ST_STD_PARALLEL (α := α) : Int))
    params := params.push (toString (Gen.iso19111.factory.EPSG_PARAMETER_LAT_2ND_STD_PARALLEL (α := α) : Int))
    let (value_1, value_2) := (lat_1st, lat_2nd)
    let mut value_1 := value_1
    let mut value_2 := value_2
    for alternative in Rs.rangeI (0 : Int) (2 : Int) do
      if alternative = (1 : Int) then
        sql := sql ++ ") OR ("
        let t'6 := value_1
        value_1 := value_2
        value_2 := t'6
      sql := sql ++ ("conv.param" ++ (toString param_lat_1st) ++ "_value BETWEEN ? AND ? AND conv.param" ++ (toString param_lat_2nd) ++ "_value BETWEEN ? AND ?")
      params := params.push (Num.disp (value_1 - (1.0 : α)))
      params := params.push (Num.disp (value_1 + (1.0 : α)))
      params := params.push (Num.disp (value_2 - (1.0 : α)))
      params := params.push (Num.disp (value_2 + (1.0 : α)))
    sql := sql ++ "))"
  let mut res : (Array (Gen.iso19111.model.ProjectedCRS α)) := #[]
  let .ok rows := Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db sql params
    | return res
  for row in rows do
    if ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.model.ProjectedCRS.name (α := α) crs) (Rs.idx row (2 : Int))) = true then
      match Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Rs.idx row (0 : Int))) (Rs.idx row (1 : Int)) with
      | .ok found =>
        res := res.push found
      | _ =>
        pure ()
  if ¬ (res.isEmpty = true) then
    return res
  let mut params'7 : (Array String) := #[]
  let mut sql'8 := "SELECT auth_name, code FROM projected_crs WHERE deprecated = 0 AND conversion_auth_name IS NULL AND "
  if ¬ (candidates.isEmpty = true) then
    let (t'9, t'10) := Gen.iso19111.factory.auth_name_code_in (α := α) candidates params'7 "geodetic_crs_"
    params'7 := t'10
    sql'8 := sql'8 ++ t'9
    sql'8 := sql'8 ++ " AND "
  let semi_major_text := (Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) base_ellipsoid)) (10 : Int)
  sql'8 := sql'8 ++ "(text_definition LIKE ? ESCAPE '\\'"
  params'7 := params'7.push ("%," ++ semi_major_text ++ "%" ++ ((Gen.iso19111.factory.escape_like (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method)) ++ "%")
  let mapping := (Gen.iso19111.factory.projection_mapping (α := α)) method_code (Gen.iso19111.model.OperationMethod.name' (α := α) method)
  match mapping.bind (fun (mapping'11 : Gen.iso19111.parammap.MethodMap) => mapping'11.proj_name) with
  | some proj_name =>
    sql'8 := sql'8 ++ " OR (text_definition LIKE ? AND (text_definition LIKE ?"
    params'7 := params'7.push ("%proj=" ++ proj_name ++ "%")
    params'7 := params'7.push ("%=" ++ semi_major_text ++ "%")
    match (Gen.iso19111.projstring.look_for_proj_well_known_ellps (α := α)) base_ellipsoid with
    | some proj_ellps =>
      sql'8 := sql'8 ++ " OR text_definition LIKE ?"
      params'7 := params'7.push ("%=" ++ proj_ellps ++ "%")
    | _ =>
      pure ()
    sql'8 := sql'8 ++ "))"
  | _ =>
    pure ()
  match (Gen.iso19111.factory.wkt1_gdal_method_name (α := α)) method_code (Gen.iso19111.model.OperationMethod.name' (α := α) method) with
  | some gdal_name =>
    sql'8 := sql'8 ++ " OR text_definition LIKE ? ESCAPE '\\'"
    params'7 := params'7.push ("%," ++ semi_major_text ++ "%" ++ ((Gen.iso19111.factory.escape_like (α := α)) gdal_name) ++ "%")
  | _ =>
    pure ()
  match (Gen.iso19111.factory.esri_method (α := α)) conversion (Gen.iso19111.model.OperationMethod.name' (α := α) method) method_code with
  | some esri =>
    sql'8 := sql'8 ++ " OR text_definition LIKE ? ESCAPE '\\'"
    let mut pattern := "%," ++ semi_major_text ++ "%" ++ ((Gen.iso19111.factory.escape_like (α := α)) esri.name) ++ "%"
    let false_easting := (Gen.iso19111.model.Conversion.measure_of_code (α := α) conversion (Gen.iso19111.factory.EPSG_PARAMETER_FALSE_EASTING (α := α) : Int)).or (Gen.iso19111.model.Conversion.measure_of_code (α := α) conversion (Gen.iso19111.factory.EPSG_PARAMETER_EASTING_FALSE_ORIGIN (α := α) : Int))
    match false_easting with
    | some false_easting'12 =>
      pattern := pattern ++ ("PARAMETER[\"False\\_Easting\"," ++ ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.Measure.convert_to (α := α) false_easting'12 (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs)) (0 : Int)))) (10 : Int)) ++ "%")
    | _ =>
      pure ()
    let latitude := ((Gen.iso19111.factory.conversion_measure_by_name (α := α)) conversion "Latitude of natural origin").or ((Gen.iso19111.factory.conversion_measure_by_name (α := α)) conversion "Latitude of false origin")
    match latitude with
    | some latitude'15 =>
      let angular := if (match base with | Gen.iso19111.model.GeodeticCRS.Geographic _ => true | _ => false) = true then base_axis_unit else (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
      pattern := pattern ++ ("PARAMETER[\"Latitude\\_Of\\_Origin\"," ++ ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.Measure.convert_to (α := α) latitude'15 angular) (10 : Int)) ++ "%")
    | _ =>
      pure ()
    params'7 := params'7.push pattern
  | _ =>
    pure ()
  sql'8 := sql'8.push ')'
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql'8 := sql'8 ++ " AND auth_name = ?"
    params'7 := params'7.push self.authority
  let rows_without_conversion : (Array (Array String)) := (Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db sql'8 params'7).toOption.getD default
  if (Int.ofNat rows.size) ≤ (200 : Int) then
    for row in rows do
      match Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Rs.idx row (0 : Int))) (Rs.idx row (1 : Int)) with
      | .ok found =>
        res := res.push found
      | _ =>
        pure ()
  if (Int.ofNat rows_without_conversion.size) ≤ (200 : Int) then
    for row in rows_without_conversion do
      match Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Rs.idx row (0 : Int))) (Rs.idx row (1 : Int)) with
      | .ok found =>
        res := res.push found
      | _ =>
        pure ()
  return res

@[nospecialize] def Gen.iso19111.identify.identify_base.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (base : (Gen.iso19111.model.GeodeticCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  (let swapped := match base with | Gen.iso19111.model.GeodeticCRS.Geographic crs => (Gen.iso19111.identify.latitude_longitude_base (α := α)) crs | _ => none; match swapped with | some crs => (rec' ()).iso19111_model_Crs_identify_with (Gen.iso19111.model.Crs.Geographic crs) factory | none => (rec' ()).iso19111_model_Crs_identify_with (Gen.iso19111.model.Crs.Geodetic base) factory)

@[nospecialize] def Gen.iso19111.identify.identify_projected_general.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (source : (Gen.iso19111.model.ProjectedCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.ProjectedCRS α) × Int)) := Id.run do
  let some factory'1 := factory
    | return #[]
  let db := Gen.iso19111.factory.AuthorityFactory.database_context (α := α) factory'1
  let this_name := Gen.iso19111.model.ProjectedCRS.name (α := α) source
  let insignificant_name := (Gen.iso19111.identify.insignificant (α := α)) this_name
  let some base_ellipsoid := Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) source)
    | return #[]
  let semi_major := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) base_ellipsoid)
  let mut found_equivalent_name := false
  let mut has_non_matching_id := false
  let mut res : (Array ((Gen.iso19111.model.ProjectedCRS α) × Int)) := #[]
  if ((Gen.iso19111.identify.compatible_authority (α := α)) (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) source) factory'1) = true then
    for identifier in Gen.iso19111.model.ProjectedCRS.identifiers (α := α) source do
      if ¬ (((Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1).isEmpty = true) ∨ ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1))) then
        continue
      let looked := Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
      match looked with
      | .ok found =>
        let matched := Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with_database (α := α) source found Gen.iso19111.equiv.Equivalence.ExceptAxisOrder db
        res := res.push (found, if matched = true then (100 : Int) else (25 : Int))
        if matched = true then
          return res
      | _ =>
        pure ()
    has_non_matching_id := true
  else
    if ¬ (insignificant_name = true) then
      for approximate in #[false, true] do
        let mode := if approximate = true then Gen.iso19111.factory.NameMatch.Approximate else Gen.iso19111.factory.NameMatch.Exact
        let .ok objects := Gen.iso19111.factory.AuthorityFactory.create_projected_crs_by_name_matched (α := α) factory'1 this_name mode
          | break
        for (found, matched_name) in objects do
          let eq_name := (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) this_name matched_name
          found_equivalent_name := found_equivalent_name || eq_name
          let found_semi_major := Option.map (fun (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) => Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) found))
          let mut t'6 : Bool := (Option.map (fun (value : α) => decide ((Num.abs (semi_major - value)) ≤ ((1.0e-4 : α) * semi_major))) found_semi_major).getD false
          if t'6 then
            let (t'7, t'8) := Gen.iso19111.identify.add_projected_candidate (α := α) source db res found ({ name_equivalent := eq_name, non_matching_id := false } : Gen.iso19111.identify.CandidateFlags)
            res := t'8
            t'6 := decide (t'7 = (100 : Int))
          if t'6 = true then
            return res
        if ¬ (res.isEmpty = true) then
          break
  let t'10 := Gen.iso19111.identify.sort_projected_hits (α := α) this_name res
  res := t'10
  if (¬ (found_equivalent_name = true)) ∧ (((Option.map (fun ((_, confidence) : ((Gen.iso19111.model.ProjectedCRS α) × Int)) => decide (confidence < (50 : Int))) (Rs.getO res 0)).getD true) = true) then
    let mut already_known : (Array (String × String)) := #[]
    for (found, _) in res do
      match Rs.getO (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) found) 0 with
      | some identifier =>
        let t'12 := !(already_known.contains (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
        already_known := Rs.setPut (some (fun (a b : (String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Rs.cmpS a.2 b.2))) already_known (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)
      | _ =>
        pure ()
    for candidate in (rec' ()).iso19111_factory_AuthorityFactory_create_projected_crs_from_existing factory'1 source do
      match Rs.getO (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) candidate) 0 with
      | some identifier =>
        let key := (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)
        if (already_known.contains key) = true then
          continue
      | _ =>
        pure ()
      let (t'16, t'17) := Gen.iso19111.identify.add_projected_candidate (α := α) source db res candidate ({ name_equivalent := insignificant_name, non_matching_id := has_non_matching_id } : Gen.iso19111.identify.CandidateFlags)
      res := t'17
    let t'19 := Gen.iso19111.identify.sort_projected_hits (α := α) this_name res
    res := t'19
  if (Int.ofNat res.size) ≥ (2 : Int) then
    let highest := (Rs.idx res (0 : Int)).2
    res := res.filter (fun ((_, confidence) : ((Gen.iso19111.model.ProjectedCRS α) × Int)) => decide (confidence = highest))
  return res

@[nospecialize] def Gen.iso19111.model.BoundCRS.identify_with.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (self : (Gen.iso19111.model.BoundCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  let some factory'1 := factory
    | return #[]
  let db := Gen.iso19111.factory.AuthorityFactory.database_context (α := α) factory'1
  let hub := Gen.iso19111.model.BoundCRS.target_crs (α := α) self
  let wgs84 := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))
  let mut res : (Array ((Gen.iso19111.model.Crs α) × Int)) := #[]
  let mut res_match_transf : (Array ((Gen.iso19111.model.Crs α) × Int)) := #[]
  if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) hub wgs84 Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
    return res
  let transformation := Gen.iso19111.model.BoundCRS.transformation' (α := α) self
  let ref_transf := (Gen.iso19111.model.CoordinateOperation.normalize_for_visualization (α := α) transformation).getD transformation
  let ref_transf_text := (Gen.iso19111.identify.identify_proj_string (α := α)) ref_transf
  let ref_is_null_transform := ((Gen.iso19111.bound.hub_is_wgs84 (α := α)) hub) && (match transformation with | Gen.iso19111.model.CoordinateOperation.Transformation transf => (if ((match (Gen.iso19111.model.Transformation.towgs84_strict (α := α) transf).toOption.join, (some (Array.replicate (Int.toNat (7 : Int)) (0.0 : α))) with | some x, some y => (x.size == y.size && (x.zip y).all fun x => (decide (Num.eq x.1 x.2))) | none, none => true | _, _ => false) = true) then true else (match transformation with | _ => false)) | _ => (match transformation with | _ => false))
  for (candidate, confidence) in (rec' ()).iso19111_model_Crs_identify_with (Gen.iso19111.model.BoundCRS.source_crs (α := α) self) (some factory'1) do
    let geodetic := match candidate with | Gen.iso19111.model.Crs.Projected projected => some (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected) | Gen.iso19111.model.Crs.Geographic crs => some (Gen.iso19111.model.GeodeticCRS.Geographic crs) | Gen.iso19111.model.Crs.Geodetic crs => some crs | _ => none
    let some geodetic'3 := geodetic
      | continue
    let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1)
    let (t'4, t'5) := Gen.iso19111.factory.CoordinateOperationContext.set_spatial_criterion (α := α) context Gen.iso19111.factory.SpatialCriterion.PartialIntersection
    context := t'5
    let ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := (Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) ((Gen.iso19111.identify.to_crs (α := α)) geodetic'3) wgs84 context).toOption.getD default
    let mut found_op := false
    for op in ops do
      let op_normalized := (Gen.iso19111.model.CoordinateOperation.normalize_for_visualization (α := α) op).getD op
      let op_name := Gen.iso19111.model.CoordinateOperation.name (α := α) op
      if ((Rs.startsWith op_name (Rs.pStr (Gen.iso19111.identify.BALLPARK_GEOCENTRIC_TRANSLATION (α := α) : String))) = true) ∨ ((Rs.startsWith op_name (Rs.pStr (Gen.iso19111.identify.NULL_GEOGRAPHIC_OFFSET (α := α) : String))) = true) then
        if ref_is_null_transform = true then
          res := res.push ((Gen.iso19111.identify.to_bound (α := α)) candidate hub transformation, confidence)
          found_op := true
          break
        continue
      let op_text := (Gen.iso19111.identify.identify_proj_string (α := α)) op_normalized
      let same_text := match (ref_transf_text, op_text) with | (some reference, some text) => (if (reference = text) then true else (match (ref_transf_text, op_text) with | _ => false)) | _ => (match (ref_transf_text, op_text) with | _ => false)
      if (same_text = true) ∨ ((Gen.iso19111.model.CoordinateOperation.is_equivalent_to_with (α := α) op_normalized ref_transf Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
        match op with
        | Gen.iso19111.model.CoordinateOperation.Transformation transf =>
          res_match_transf := res_match_transf.push ((Gen.iso19111.identify.to_bound_with (α := α)) candidate hub (Gen.iso19111.model.CoordinateOperation.Transformation transf), confidence)
          found_op := true
          break
        | _ =>
          pure ()
        match op with
        | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
          let steps := Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated
          if (Int.ofNat steps.size) = (2 : Int) then
            let first := (Gen.iso19111.identify.effective_operation (α := α)) (Rs.idx steps (0 : Int))
            let first_is_longitude_rotation := match first with | Gen.iso19111.model.CoordinateOperation.Transformation transf => (if ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transf)) = "9601") then true else (match first with | _ => false)) | _ => (match first with | _ => false)
            let first_is_conversion := match first with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false
            let candidate_is_derived := match candidate with | Gen.iso19111.model.Crs.Projected _ | Gen.iso19111.model.Crs.DerivedProjected _ => true | _ => false
            if (first_is_longitude_rotation = true) ∨ ((candidate_is_derived = true) ∧ (first_is_conversion = true)) then
              match (Gen.iso19111.identify.effective_operation (α := α)) (Rs.idx steps (1 : Int)) with
              | Gen.iso19111.model.CoordinateOperation.Transformation transf =>
                if ¬ ((Rs.startsWith (Gen.iso19111.model.Transformation.name (α := α) transf) (Rs.pStr "Ballpark geo")) = true) then
                  res_match_transf := res_match_transf.push ((Gen.iso19111.identify.to_bound_with (α := α)) candidate hub (Gen.iso19111.model.CoordinateOperation.Transformation transf), confidence)
                  found_op := true
                  break
              | _ =>
                pure ()
        | _ =>
          pure ()
    if ¬ (found_op = true) then
      res := res.push ((Gen.iso19111.identify.to_bound (α := α)) candidate hub transformation, Rs.imin confidence (70 : Int))
  if res_match_transf.isEmpty = true then
    return res
  else
    return res_match_transf

@[nospecialize] def Gen.iso19111.model.CompoundCRS.identify_with.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (self : (Gen.iso19111.model.CompoundCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  let some factory'1 := factory
    | return #[]
  let db := Gen.iso19111.factory.AuthorityFactory.database_context (α := α) factory'1
  let this_name := Gen.iso19111.model.CompoundCRS.name (α := α) self
  let components := Gen.iso19111.model.CompoundCRS.components' (α := α) self
  let criterion := if (((Gen.iso19111.identify.has_implicit_cs (α := α)) (Rs.idx components (0 : Int))) = true) ∨ ((match Rs.idx components (0 : Int) with | Gen.iso19111.model.Crs.Projected projected => (if (((Gen.iso19111.identify.has_implicit_cs (α := α)) (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected))) = true) then true else (match Rs.idx components (0 : Int) with | _ => false)) | _ => (match Rs.idx components (0 : Int) with | _ => false)) = true) then Gen.iso19111.equiv.Equivalence.ExceptAxisOrder else Gen.iso19111.equiv.Equivalence.Equivalent
  let insignificant_name := (Gen.iso19111.identify.insignificant (α := α)) this_name
  let mut found_equivalent_name := false
  let mut res : (Array ((Gen.iso19111.model.CompoundCRS α) × Int)) := #[]
  if ((Gen.iso19111.identify.compatible_authority (α := α)) (Gen.iso19111.model.CompoundCRS.identifiers (α := α) self) factory'1) = true then
    for identifier in Gen.iso19111.model.CompoundCRS.identifiers (α := α) self do
      if ¬ (((Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1).isEmpty = true) ∨ ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1))) then
        continue
      let looked := Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
      match looked with
      | .ok found =>
        let matched := Gen.iso19111.model.CompoundCRS.is_equivalent_to_with (α := α) self found criterion
        return #[(Gen.iso19111.model.Crs.Compound found, if matched = true then (100 : Int) else (25 : Int))]
      | _ =>
        pure ()
  else
    if ¬ (insignificant_name = true) then
      for approximate in #[false, true] do
        let mode := if approximate = true then Gen.iso19111.factory.NameMatch.Approximate else Gen.iso19111.factory.NameMatch.Exact
        let .ok objects := Gen.iso19111.factory.AuthorityFactory.create_compound_crs_by_name (α := α) factory'1 this_name mode
          | break
        for found in objects do
          let equivalent_name_match := (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) this_name (Gen.iso19111.model.CompoundCRS.name (α := α) found)
          found_equivalent_name := found_equivalent_name || equivalent_name_match
          if (Gen.iso19111.model.CompoundCRS.is_equivalent_to_with (α := α) self found criterion) = true then
            if (Gen.iso19111.model.CompoundCRS.name (α := α) found) = this_name then
              return #[(Gen.iso19111.model.Crs.Compound found, (100 : Int))]
            let confidence := if equivalent_name_match = true then (90 : Int) else (70 : Int)
            res := res.push (found, confidence)
          else
            res := res.push (found, (25 : Int))
        if ¬ (res.isEmpty = true) then
          break
  let t'6 := Gen.iso19111.identify.sort_compound_hits (α := α) this_name res
  res := t'6
  if (((Gen.iso19111.model.CompoundCRS.identifiers (α := α) self).isEmpty = true) ∧ (¬ (found_equivalent_name = true))) ∧ (((Option.map (fun ((_, confidence) : ((Gen.iso19111.model.CompoundCRS α) × Int)) => decide (confidence < (50 : Int))) (Rs.getO res 0)).getD true) = true) then
    let mut already_known : (Array (String × String)) := #[]
    for (found, _) in res do
      match Rs.getO (Gen.iso19111.model.CompoundCRS.identifiers (α := α) found) 0 with
      | some identifier =>
        let t'8 := !(already_known.contains (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
        already_known := Rs.setPut (some (fun (a b : (String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Rs.cmpS a.2 b.2))) already_known (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)
      | _ =>
        pure ()
    for candidate in (rec' ()).iso19111_factory_AuthorityFactory_create_compound_crs_from_existing factory'1 self do
      match Rs.getO (Gen.iso19111.model.CompoundCRS.identifiers (α := α) candidate) 0 with
      | some identifier =>
        let key := (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)
        if (already_known.contains key) = true then
          continue
      | _ =>
        pure ()
      let confidence := if (Gen.iso19111.model.CompoundCRS.is_equivalent_to_with (α := α) self candidate criterion) = true then (if insignificant_name = true then (90 : Int) else (70 : Int)) else (25 : Int)
      res := res.push (candidate, confidence)
    let t'13 := Gen.iso19111.identify.sort_compound_hits (α := α) this_name res
    res := t'13
    if (((Int.ofNat res.size) = (1 : Int)) ∧ ((Rs.idx res (0 : Int)).2 = (90 : Int))) ∧ ((Gen.iso19111.model.CompoundCRS.name (α := α) (Rs.idx res (0 : Int)).1) = this_name) then
      res := Rs.setIdx res (0 : Int) ((Rs.idx res (0 : Int)).1, (100 : Int))
  if (((Gen.iso19111.model.CompoundCRS.identifiers (α := α) self).isEmpty = true) ∧ (res.isEmpty = true)) ∧ ((Int.ofNat components.size) = (2 : Int)) then
    let horizontal := (rec' ()).iso19111_model_Crs_identify_with (Rs.idx components (0 : Int)) (some factory'1)
    let vertical := (rec' ()).iso19111_model_Crs_identify_with (Rs.idx components (1 : Int)) (some factory'1)
    let t'14 := (horizontal, vertical)
    let (part__15, part__16) := t'14
    if ((part__15.size = 1)) ∧ ((part__16.size = 1)) then
      let horizontal_crs := (Rs.idx part__15 0).1
      let horizontal_confidence := (Rs.idx part__15 0).2
      let vertical_crs := (Rs.idx part__16 0).1
      let vertical_confidence := (Rs.idx part__16 0).2
      if (horizontal_confidence ≥ (70 : Int)) ∧ (vertical_confidence ≥ (70 : Int)) then
        let name := (Gen.iso19111.model.Crs.name (α := α) horizontal_crs) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical_crs)
        match (Gen.iso19111.model.CompoundCRS.create (α := α)) name #[horizontal_crs, vertical_crs] with
        | .ok new_crs =>
          let base := if this_name = name then (100 : Int) else (if ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) this_name name) = true then (90 : Int) else (70 : Int))
          res := res.push (new_crs, Rs.imin base (Rs.imin horizontal_confidence vertical_confidence))
        | _ =>
          pure ()
    else
      match t'14 with
      | _ =>
        pure ()
  if (Int.ofNat res.size) ≥ (2 : Int) then
    let highest := (Rs.idx res (0 : Int)).2
    res := res.filter (fun ((_, confidence) : ((Gen.iso19111.model.CompoundCRS α) × Int)) => decide (confidence = highest))
  return res.map (fun ((crs, confidence) : ((Gen.iso19111.model.CompoundCRS α) × Int)) => (Gen.iso19111.model.Crs.Compound crs, confidence))

@[nospecialize] def Gen.iso19111.model.Crs.identify_with.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (self : (Gen.iso19111.model.Crs α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.GeographicCRS.identify_with (α := α) crs factory | Gen.iso19111.model.Crs.Geodetic crs => Gen.iso19111.model.GeodeticCRS.identify_with (α := α) crs factory | Gen.iso19111.model.Crs.Projected crs => (rec' ()).iso19111_model_ProjectedCRS_identify_with crs factory | Gen.iso19111.model.Crs.Vertical crs => Gen.iso19111.model.VerticalCRS.identify_with (α := α) crs factory | Gen.iso19111.model.Crs.Compound crs => (rec' ()).iso19111_model_CompoundCRS_identify_with crs factory | Gen.iso19111.model.Crs.Bound crs => (rec' ()).iso19111_model_BoundCRS_identify_with crs factory | _ => #[]

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.identify_with.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α) (self : (Gen.iso19111.model.ProjectedCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  let base := ((rec' ()).iso19111_identify_identify_base) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) self) factory
  match (Gen.iso19111.identify.identify_utm_zone (α := α)) self base factory with
  | some found =>
    return found
  | _ =>
    pure ()
  return (((rec' ()).iso19111_identify_identify_projected_general) self factory).map (fun ((crs, confidence) : ((Gen.iso19111.model.ProjectedCRS α) × Int)) => (Gen.iso19111.model.Crs.Projected crs, confidence))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_factory_AuthorityFactory_create_compound_crs_from_existing := fun self crs => default
      iso19111_factory_AuthorityFactory_create_projected_crs_from_existing := fun self crs => default
      iso19111_identify_identify_base := fun base factory => default
      iso19111_identify_identify_projected_general := fun source factory => default
      iso19111_model_BoundCRS_identify_with := fun self factory => default
      iso19111_model_CompoundCRS_identify_with := fun self factory => default
      iso19111_model_Crs_identify_with := fun self factory => default
      iso19111_model_ProjectedCRS_identify_with := fun self factory => default
    }
  | n + 1 => fun _ => {
      iso19111_factory_AuthorityFactory_create_compound_crs_from_existing := fun self crs => Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) self crs
      iso19111_factory_AuthorityFactory_create_projected_crs_from_existing := fun self crs => Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_existing.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) self crs
      iso19111_identify_identify_base := fun base factory => Gen.iso19111.identify.identify_base.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) base factory
      iso19111_identify_identify_projected_general := fun source factory => Gen.iso19111.identify.identify_projected_general.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) source factory
      iso19111_model_BoundCRS_identify_with := fun self factory => Gen.iso19111.model.BoundCRS.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) self factory
      iso19111_model_CompoundCRS_identify_with := fun self factory => Gen.iso19111.model.CompoundCRS.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) self factory
      iso19111_model_Crs_identify_with := fun self factory => Gen.iso19111.model.Crs.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) self factory
      iso19111_model_ProjectedCRS_identify_with := fun self factory => Gen.iso19111.model.ProjectedCRS.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) self factory
    }

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.CompoundCRS α)) : (Array (Gen.iso19111.model.CompoundCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) self crs

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_existing {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.ProjectedCRS α)) : (Array (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_existing.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) self crs

@[nospecialize] def Gen.iso19111.identify.identify_base {α : Type} [Num α] (base : (Gen.iso19111.model.GeodeticCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  Gen.iso19111.identify.identify_base.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) base factory

@[nospecialize] def Gen.iso19111.identify.identify_projected_general {α : Type} [Num α] (source : (Gen.iso19111.model.ProjectedCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.ProjectedCRS α) × Int)) :=
  Gen.iso19111.identify.identify_projected_general.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) source factory

@[nospecialize] def Gen.iso19111.model.BoundCRS.identify_with {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  Gen.iso19111.model.BoundCRS.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) self factory

@[nospecialize] def Gen.iso19111.model.CompoundCRS.identify_with {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  Gen.iso19111.model.CompoundCRS.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) self factory

@[nospecialize] def Gen.iso19111.model.Crs.identify_with {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  Gen.iso19111.model.Crs.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) self factory

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.identify_with {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  Gen.iso19111.model.ProjectedCRS.identify_with.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel) self factory

end ProjModel
