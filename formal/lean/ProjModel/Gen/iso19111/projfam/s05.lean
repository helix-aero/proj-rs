-- Written by formal/extract from src/iso19111/projfam.rs, src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s01
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.proj_crs.s00
import ProjModel.Gen.iso19111.proj_crs.s01
import ProjModel.Gen.iso19111.proj_crs.s02
import ProjModel.Gen.iso19111.projfam.s00
import ProjModel.Gen.iso19111.projfam.s02
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s03
import ProjModel.Gen.iso19111.projstring.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.projfam.utm_projected.Cycle (α : Type) [Num α] where
  iso19111_projfam_utm_projected : ∀ (tokens : (Array (String × String))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_projstring_projected_from_proj_string : ∀ (tokens : (Array (String × String))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))

@[nospecialize] def Gen.iso19111.projfam.utm_projected.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.projfam.utm_projected.Cycle α) (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "Invalid zone number") (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) ((Gen.iso19111.projstring.token (α := α)) tokens "zone"))
  let zone := t'1
  let mut t'2 : (Gen.iso19111.model.Conversion α) := default
  if (tokens.any (fun ((key, _) : (String × String)) => decide (key = "south"))) = true then
    let t'3 ← (Gen.iso19111.model.Conversion.create_utm_south (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) zone
    t'2 := t'3
  else
    let t'4 ← (Gen.iso19111.model.Conversion.create_utm_north (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) zone
    t'2 := t'4
  let conversion := t'2
  let transverse := (tokens.filter (fun ((key, _) : (String × String)) => (decide (key ≠ "zone")) && (decide (key ≠ "south")))).map (fun ((key, value) : (String × String)) => if key = "proj" then (key, "tmerc") else (key, value))
  let t'5 ← ((rec' ()).iso19111_projstring_projected_from_proj_string) transverse
  let Gen.iso19111.model.Crs.Projected base := t'5
    | throw (Gen.iso19111.model.FactoryError.Invalid "+proj=utm is not projected")
  return Gen.iso19111.model.Crs.Projected ((Gen.iso19111.model.ProjectedCRS.create (α := α)) (Gen.iso19111.model.ProjectedCRS.name (α := α) base) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) base) conversion (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) base))

@[nospecialize] def Gen.iso19111.projstring.projected_from_proj_string.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.projfam.utm_projected.Cycle α) (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  if ((Gen.iso19111.projstring.token (α := α)) tokens "proj") = "utm" then
    return (← ((rec' ()).iso19111_projfam_utm_projected) tokens)
  let t'1 ← (Gen.iso19111.bound_import.build_unit (α := α)) tokens "units" "to_meter"
  let unit := t'1
  let t'2 ← (Gen.iso19111.bound_import.ellipsoidal_height_axis (α := α)) tokens
  let height := t'2
  let krovak_default := (match (Gen.iso19111.projstring.token (α := α)) tokens "proj" with | "krovak" | "mod_krovak" => true | _ => false) && (#["datum", "ellps", "a", "rf"].all (fun (key : String) => ((Gen.iso19111.projstring.token (α := α)) tokens key).isEmpty))
  let mut t'3 : (Gen.iso19111.model.GeodeticReferenceFrame α) := default
  if krovak_default = true then
    let t'4 ← (Gen.iso19111.projstring.named_ellipsoid_datum (α := α)) "bessel" none
    t'3 := t'4
  else
    let t'5 ← (Gen.iso19111.projstring.datum_from_proj (α := α)) tokens
    t'3 := t'5
  let datum := t'3
  let datum'6 := (Gen.iso19111.proj_crs.grid_datum (α := α)) datum tokens
  let pseudo := (Gen.iso19111.proj_crs.pseudo_mercator (α := α)) tokens
  let written_tmerc := decide (((Gen.iso19111.projstring.token (α := α)) tokens "proj") = "tmerc")
  let t'7 ← (Gen.iso19111.projstring.method_spelling (α := α)) ((Gen.iso19111.projstring.token (α := α)) tokens "proj") tokens (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum'6)
  let (proj, spelled) := t'7
  let proj'8 := proj
  let tokens'9 := spelled
  let lat_0 := ((Gen.iso19111.projstring.param_token (α := α)) tokens'9 "lat_0").bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)
  let lat_ts := ((Gen.iso19111.projstring.param_token (α := α)) tokens'9 "lat_ts").bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)
  let scale := ((Gen.iso19111.projstring.param_token (α := α)) tokens'9 "k").bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)
  if (((proj'8 = "stere") ∧ (((Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) lat_0).getD false) = true)) ∧ (((Option.map (fun ((ts, lat) : (α × α)) => decide ((Num.abs (ts - lat)) > (1.0e-10 : α))) (lat_ts.bind fun x => lat_0.map fun y => (x, y))).getD false) = true)) ∧ (((Option.map (fun (k : α) => decide ((Num.abs (k - (1.0 : α))) > (1.0e-10 : α))) scale).getD false) = true) then
    throw (Gen.iso19111.model.FactoryError.Format "lat_ts != lat_0 and k != 1 not supported for Polar Stereographic")
  let methods := ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).filter (fun (method : Gen.iso19111.parammap.MethodMap) => decide (method.proj_name = (some proj'8)))
  let covers := fun (method : Gen.iso19111.parammap.MethodMap) => tokens'9.all (fun ((key, _) : (String × String)) => ((Gen.iso19111.projstring.NON_METHOD_KEYS (α := α) : (Array String)).contains key) || (method.params.any (fun (param : Gen.iso19111.parammap.ParamMap) => (Option.map (fun (name : String) => (Gen.iso19111.projstring.same_param (α := α)) key name) param.proj_name).getD false)))
  let by_aux := methods.find? (fun (method : Gen.iso19111.parammap.MethodMap) => (Gen.iso19111.projstring.aux_selects (α := α)) method tokens'9)
  let pseudo_method := pseudo.bind (fun (_ : Gen.iso19111.proj_crs.PseudoMercator) => ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).find? (fun (method : Gen.iso19111.parammap.MethodMap) => decide (method.epsg_code = (1024 : Int))))
  let forced := ((pseudo_method.or by_aux).or ((((Gen.iso19111.projfam.spherical_method_code (α := α)) proj'8 (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum'6))).or ((Gen.iso19111.projstring.forced_method_code (α := α)) proj'8 tokens'9)).bind (fun (code : Int) => methods.find? (fun (method : Gen.iso19111.parammap.MethodMap) => decide (method.epsg_code = code))))).or (methods.find? (fun (method : Gen.iso19111.parammap.MethodMap) => (decide (proj'8 = "stere")) && (decide (method.wkt2_name = "Stereographic"))))
  let only := (let t'10 := methods; (let part__11 := t'10; if ((part__11.size = 1)) ∧ (let only := Rs.idx part__11 0; ((only.proj_aux.isSome = true) ∧ (((only.epsg_code ≠ (9838 : Int)) ∨ (((Gen.iso19111.projstring.aux_selects (α := α)) only tokens'9) = true)) ∨ ((Gen.iso19111.model.Ellipsoid.is_sphere (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum'6)) = true)))) then (let only := Rs.idx part__11 0; some only) else (match t'10 with | _ => none)))
  let some method := (forced.or only).or (methods.find? (fun (method : Gen.iso19111.parammap.MethodMap) => method.proj_aux.isNone && (covers method)))
    | if (((Gen.iso19111.projstring.token (α := α)) tokens'9 "type") = "crs") ∧ (((Gen.iso19111.projstring.is_pj_list_name (α := α)) proj'8) = true) then
        let t'12 ← (Gen.iso19111.projstring.derived_geographic_ob_tran (α := α)) tokens'9
        match t'12 with
        | some derived =>
          return derived
        | _ =>
          pure ()
        return (← (Gen.iso19111.projstring.proj_based_projected (α := α)) tokens'9)
      throw (Gen.iso19111.model.FactoryError.Invalid ("unsupported +proj=" ++ proj'8 ++ " for a CRS"))
  let web := decide (pseudo = (some Gen.iso19111.proj_crs.PseudoMercator.Web))
  let parameter_unit := if web = true then (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) else unit
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  for param in method.params do
    let key := param.proj_name.getD ""
    let mut t'13 : α := default
    match (Gen.iso19111.projstring.param_token (α := α)) tokens'9 key with
    | some text =>
      let read := if param.unit = Gen.iso19111.model.UnitKind.Angular then ((Gen.iso19111.projstring.angular_value (α := α)) text) else (Rs.parseF text : Except Unit α).toOption
      let t'14 ← Rs.okOr read (Gen.iso19111.model.FactoryError.Invalid ("+" ++ key ++ " is not a number: " ++ text))
      t'13 := t'14
    | none =>
      t'13 := (Gen.iso19111.projstring.parameter_default (α := α)) proj'8 param tokens'9
    let value := t'13
    let value'15 := match param.unit with | Gen.iso19111.model.UnitKind.Angular => (Gen.iso19111.model.ParameterValue.angle (α := α)) value | Gen.iso19111.model.UnitKind.Scale => (Gen.iso19111.model.ParameterValue.scale (α := α)) value | _ => Gen.iso19111.model.ParameterValue.Measure ({ value := value / (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) parameter_unit), unit := parameter_unit } : (Gen.iso19111.model.Measure α))
    let (code_space, code) := (Gen.iso19111.projstring.epsg_identifier (α := α)) param.epsg_code
    parameters := parameters.push ((Gen.iso19111.model.Conversion.parameter (α := α)) param.wkt2_name code_space code value'15)
  let (method_space, method_code) := (Gen.iso19111.projstring.epsg_identifier (α := α)) method.epsg_code
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method.wkt2_name method_space method_code parameters
  conversion := ({ conversion with identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown" } : (Gen.iso19111.model.Conversion α))
  if ((tokens'9.any (fun ((key, _) : (String × String)) => decide (key = "approx"))) = true) ∧ (written_tmerc = true) then
    conversion := ({ conversion with identified := ({ conversion.identified with proj_method_override := some (proj'8 ++ " approx") } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  let t'16 ← (Gen.iso19111.projstring.geographic_axis (α := α)) 'e' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let t'17 ← (Gen.iso19111.projstring.geographic_axis (α := α)) 'n' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let base : (Gen.iso19111.model.GeographicCRS α) := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown", datum := some datum'6, ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[t'16, t'17] ++ height.toArray } : (Gen.iso19111.model.EllipsoidalCS α)), implicit_cs := true } : (Gen.iso19111.model.GeographicCRS α))
  let name := (((Gen.iso19111.projstring.param_token (α := α)) tokens'9 "title").filter (fun (title : String) => !title.isEmpty)).getD "unknown"
  if proj'8 = "topocentric" then
    let t'18 ← (Gen.iso19111.projstring.topocentric_crs (α := α)) name base conversion unit
    return Gen.iso19111.model.Crs.Projected t'18
  let mut t'19 : (Gen.iso19111.model.CartesianCS α) := default
  match height with
  | none =>
    let t'21 ← (Gen.iso19111.projfam.projected_cs (α := α)) proj'8 tokens'9 unit
    t'19 := t'21
  | some height'22 =>
    let t'24 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) #[(Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" "east" unit, (Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" "north" unit, height'22]
    t'19 := t'24
  let coordinate_system := t'19
  if web = true then
    let units := (Gen.iso19111.projstring.token (α := α)) tokens'9 "units"
    let name'25 := if (units.isEmpty = true) ∨ (units = "m") then "WGS 84 / Pseudo-Mercator" else ("WGS 84 / Pseudo-Mercator (unit " ++ units ++ ")")
    let mut crs := (Gen.iso19111.model.ProjectedCRS.create (α := α)) name'25 (Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))) conversion coordinate_system
    crs := ({ crs with implicit_cs := true } : (Gen.iso19111.model.ProjectedCRS α))
    return Gen.iso19111.model.Crs.Projected crs
  let mut crs := (Gen.iso19111.model.ProjectedCRS.create (α := α)) name (Gen.iso19111.model.GeodeticCRS.Geographic base) conversion coordinate_system
  crs := ({ crs with implicit_cs := true } : (Gen.iso19111.model.ProjectedCRS α))
  return Gen.iso19111.model.Crs.Projected crs

@[nospecialize] def Gen.iso19111.projfam.utm_projected.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.projfam.utm_projected.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_projfam_utm_projected := fun tokens => default
      iso19111_projstring_projected_from_proj_string := fun tokens => default
    }
  | n + 1 => fun _ => {
      iso19111_projfam_utm_projected := fun tokens => Gen.iso19111.projfam.utm_projected.once (α := α) (Gen.iso19111.projfam.utm_projected.deep (α := α) n) tokens
      iso19111_projstring_projected_from_proj_string := fun tokens => Gen.iso19111.projstring.projected_from_proj_string.once (α := α) (Gen.iso19111.projfam.utm_projected.deep (α := α) n) tokens
    }

@[nospecialize] def Gen.iso19111.projfam.utm_projected {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.projfam.utm_projected.once (α := α) (Gen.iso19111.projfam.utm_projected.deep (α := α) Rs.loopFuel) tokens

@[nospecialize] def Gen.iso19111.projstring.projected_from_proj_string {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.projstring.projected_from_proj_string.once (α := α) (Gen.iso19111.projfam.utm_projected.deep (α := α) Rs.loopFuel) tokens

end ProjModel
