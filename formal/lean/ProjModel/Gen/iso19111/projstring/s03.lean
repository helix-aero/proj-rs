-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.projfam.s02
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.transform_export.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projstring.angular_text {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0
  let unit := Gen.iso19111.model.Axis.unit' (α := α) t'1
  let text := (Gen.iso19111.transform_export.unit_text (α := α)) unit
  if (decide (text ≠ "rad")) then some text else none

@[nospecialize] def Gen.iso19111.projstring.angular_unit_step {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) := do
  let t'1 ← (Gen.iso19111.projstring.angular_text (α := α)) geographic
  let xy_in := t'1
  match Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) (2 : Int) with
  | some height =>
    some ("+proj=unitconvert +xy_in=" ++ xy_in ++ " +z_in=" ++ ((Gen.iso19111.projstring.linear_out_name (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) height)) ++ " +xy_out=rad +z_out=m")
  | none =>
    some ("+proj=unitconvert +xy_in=" ++ xy_in ++ " +xy_out=rad")

@[nospecialize] def Gen.iso19111.projstring.angular_z_to_radians {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) :=
  (let height := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => (Gen.iso19111.projstring.linear_out_name (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) (2 : Int))).getD ((fun (_ : Unit) => "m") ()); Option.map (fun (unit : String) => "+proj=unitconvert +xy_in=" ++ unit ++ " +z_in=" ++ height ++ " +xy_out=rad +z_out=m") ((Gen.iso19111.projstring.angular_text (α := α)) geographic))

@[nospecialize] def Gen.iso19111.projstring.geocentric_steps {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.GeocentricCRS α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let some geographic := (Gen.iso19111.projstring.geographic_of (α := α)) source
    | throw (Gen.iso19111.model.FactoryError.Format "the source CRS is not geographic")
  let same_datum := match (Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic, Gen.iso19111.model.GeocentricCRS.datum' (α := α) target) with | (some left, some right) => (Gen.iso19111.projstring.same_ellipsoid_and_meridian (α := α)) left right | _ => false
  if ¬ (same_datum = true) then
    throw (Gen.iso19111.model.FactoryError.Format "the geocentric datum is not the source datum")
  let mut steps : (Array String) := #[]
  match (Gen.iso19111.projstring.geographic_axis_order (α := α)) geographic with
  | some order =>
    steps := steps.push ((Gen.iso19111.projstring.source_axis_swap (α := α)) order)
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.angular_z_to_radians (α := α)) geographic with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  let mut cart := "+proj=cart"
  match Gen.iso19111.model.GeocentricCRS.datum' (α := α) target with
  | some datum =>
    cart := cart.push ' '
    cart := cart ++ ((Gen.iso19111.projstring.ellipsoid_proj (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum))
    match (Gen.iso19111.projstring.prime_meridian_proj (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum) with
    | some clause =>
      cart := cart.push ' '
      cart := cart ++ clause
    | _ =>
      pure ()
  | _ =>
    pure ()
  steps := steps.push cart
  match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) target.coordinate_system) 0) with
  | some unit =>
    if ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit) = Gen.iso19111.model.UnitKind.Linear) ∧ ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) - (1.0 : α))) > (1.0e-10 : α)) then
      let out := (Gen.iso19111.projstring.linear_out_name (α := α)) unit
      steps := steps.push ("+proj=unitconvert +xy_in=m +z_in=m +xy_out=" ++ out ++ " +z_out=" ++ out)
  | _ =>
    pure ()
  return steps

@[nospecialize] def Gen.iso19111.projstring.angular_to_radians {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) :=
  Option.map (fun (unit : String) => "+proj=unitconvert +xy_in=" ++ unit ++ " +xy_out=rad") ((Gen.iso19111.projstring.angular_text (α := α)) geographic)

@[nospecialize] def Gen.iso19111.projstring.radians_to_angular {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) :=
  Option.map (fun (unit : String) => "+proj=unitconvert +xy_in=rad +xy_out=" ++ unit) ((Gen.iso19111.projstring.angular_text (α := α)) geographic)

@[nospecialize] def Gen.iso19111.projstring.geographic_steps {α : Type} [Num α] (source : (Gen.iso19111.model.GeographicCRS α)) (target : (Gen.iso19111.model.GeographicCRS α)) : (Array String) := Id.run do
  let mut steps : (Array String) := #[]
  match (Gen.iso19111.projstring.geographic_axis_order (α := α)) source with
  | some order =>
    steps := steps.push ((Gen.iso19111.projstring.source_axis_swap (α := α)) order)
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.angular_to_radians (α := α)) source with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.radians_to_angular (α := α)) target with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.geographic_axis_order (α := α)) target with
  | some order =>
    steps := steps.push ("+proj=axisswap +order=" ++ order)
  | _ =>
    pure ()
  return steps

@[nospecialize] def Gen.iso19111.projstring.trailing_axis_order {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) : (Option String) :=
  (let method := ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected)))).toOption.bind (Gen.iso19111.parammap.method_by_code (α := α))).filter (fun (method : Gen.iso19111.parammap.MethodMap) => (Option.map (fun (aux : String) => Rs.startsWith aux (Rs.pStr "axis=")) method.proj_aux).getD false); match method with | some method'1 => (let axes := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected); let west_second := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "west")) (Rs.getO axes (1 : Int))).getD false; if ((decide ((method'1.epsg_code = (9826 : Int)) ∨ (method'1.epsg_code = (9828 : Int)))) && west_second) then some "2,1" else none) | _ => (Gen.iso19111.projstring.projected_axis_order (α := α)) projected)

@[nospecialize] def Gen.iso19111.projstring.standard_parallel_of_scale {α : Type} [Num α] (k_text : String) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Except Gen.iso19111.model.FactoryError α) := do
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "invalid value for k/k_0") (Rs.parseF k_text : Except Unit α)
  let k := t'1
  if ¬ ((decide ((0.0 : α) ≤ k) && decide (k ≤ (1.0 : α))) = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "k/k_0 should be in [0,1]")
  let es := (Gen.iso19111.esri_parammap.squared_eccentricity (α := α)) ellipsoid
  if (es < (0.0 : α)) ∨ (Num.eq es (1.0 : α)) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Invalid flattening")
  return Rs.toDegrees (Num.acos (k * (Num.sqrt (((1.0 : α) - es) / ((1.0 : α) - ((k * k) * es))))))

@[nospecialize] def Gen.iso19111.projstring.method_spelling {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Except Gen.iso19111.model.FactoryError (String × (Array (String × String)))) := do
  let mut tokens'1 := tokens
  let mut proj'2 := proj
  if proj'2 = "etmerc" then
    proj'2 := "tmerc"
  if proj'2 = "somerc" then
    proj'2 := "omerc"
    let oblique := #["alpha", "gamma", "lonc"].any (fun (key : String) => ((Gen.iso19111.projstring.param_token (α := α)) tokens'1 key).isSome)
    if ¬ (oblique = true) then
      tokens'1 := tokens'1.push ("alpha", "90")
      tokens'1 := tokens'1.push ("gamma", "90")
      match Option.map (fun (x__ : String) => x__) ((Gen.iso19111.projstring.param_token (α := α)) tokens'1 "lon_0") with
      | some lon_0 =>
        tokens'1 := tokens'1.push ("lonc", lon_0)
      | _ =>
        pure ()
  if (proj'2 = "cea") ∧ (((Gen.iso19111.projstring.param_token (α := α)) tokens'1 "lat_ts").isNone = true) then
    match (Gen.iso19111.projstring.param_token (α := α)) tokens'1 "k" with
    | some k_text =>
      let t'3 ← (Gen.iso19111.projstring.standard_parallel_of_scale (α := α)) k_text ellipsoid
      let lat_ts := t'3
      tokens'1 := tokens'1.filter (fun ((key, _) : (String × String)) => !((Gen.iso19111.projstring.is_scale_key (α := α)) key))
      tokens'1 := tokens'1.push ("lat_ts", Num.disp lat_ts)
    | _ =>
      pure ()
  return (proj'2, tokens'1)

@[nospecialize] def Gen.iso19111.projstring.parameter_default {α : Type} [Num α] (proj : String) (param : Gen.iso19111.parammap.ParamMap) (tokens : (Array (String × String))) : α := Id.run do
  match (Gen.iso19111.projfam.default_value (α := α)) proj param with
  | some value =>
    return value
  | _ =>
    pure ()
  if (proj = "omerc") ∧ (param.proj_name = (some "gamma")) then
    return (((Gen.iso19111.projstring.param_token (α := α)) tokens "alpha").bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)).getD (0.0 : α)
  if (match proj with | "krovak" | "mod_krovak" => true | _ => false) = true then
    match param.epsg_code with
    | 8811 =>
      return (49.5 : α)
    | 8833 =>
      return (24.833333333333333 : α)
    | 1036 =>
      return (30.28813975277777776 : α)
    | 8818 =>
      return (78.5 : α)
    | 8819 =>
      return (0.9999 : α)
    | _ =>
      pure ()
  if param.unit = Gen.iso19111.model.UnitKind.Scale then
    return (1.0 : α)
  else
    return (0.0 : α)

end ProjModel
