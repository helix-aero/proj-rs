-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s01
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.proj_crs.s01
import ProjModel.Gen.iso19111.proj_crs.s02
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.projections.conversions.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projstring.guess_body_in {α : Type} [Num α] (semi_major : α) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : String := Id.run do
  if (Num.abs (semi_major - (Gen.iso19111.wkt_import.EARTH_RADIUS (α := α) : α))) < ((Gen.iso19111.wkt_import.BODY_RELATIVE (α := α) : α) * (Gen.iso19111.wkt_import.EARTH_RADIUS (α := α) : α)) then
    return "Earth"
  return (db.bind (fun (db'1 : (Gen.iso19111.factory.DatabaseContext α)) => (Gen.iso19111.factory.AuthorityFactory.identify_body_from_semi_major_axis (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'1 "") semi_major (Gen.iso19111.wkt_import.BODY_RELATIVE (α := α) : α)).toOption)).getD "Non-Earth body"

@[nospecialize] def Gen.iso19111.projstring.guess_body {α : Type} [Num α] (semi_major : α) : String :=
  (Gen.iso19111.projstring.guess_body_in (α := α)) semi_major none

@[nospecialize] def Gen.iso19111.projstring.identified_ellipsoid {α : Type} [Num α] (major : α) (shape : (Gen.iso19111.projstring.Shape α)) : (Gen.iso19111.model.Ellipsoid α) := Id.run do
  let entry := match shape with | Gen.iso19111.projstring.Shape.Flattened inverse => (Gen.iso19111.projstring.well_known_ellps_entry (α := α)) major (some inverse) none | Gen.iso19111.projstring.Shape.TwoAxis minor => (Gen.iso19111.projstring.well_known_ellps_entry (α := α)) major none (some minor)
  let name : String := (let t'1 := Option.map (fun ((_, name, _, _, _) : (String × String × α × α × Bool)) => name) entry; match t'1 with | some name => (if ((Rs.startsWith name (Rs.pStr "GRS 1980")) = true) then "GRS 1980" else (match t'1 with | some name => name | none => "unknown" | _ => default)) | _ => (match t'1 with | some name => name | none => "unknown" | _ => default))
  let mut ellipsoid := match shape with | Gen.iso19111.projstring.Shape.Flattened inverse => (Gen.iso19111.model.Ellipsoid.create_flattened_sphere (α := α)) name major inverse | Gen.iso19111.projstring.Shape.TwoAxis minor => (Gen.iso19111.model.Ellipsoid.create_two_axis (α := α)) name major minor
  ellipsoid := ({ ellipsoid with body := (Gen.iso19111.projstring.guess_body (α := α)) major } : (Gen.iso19111.model.Ellipsoid α))
  return ellipsoid

@[nospecialize] def Gen.iso19111.projstring.sphere {α : Type} [Num α] (name : String) (radius : α) : (Gen.iso19111.model.Ellipsoid α) := Id.run do
  let mut ellipsoid := (Gen.iso19111.model.Ellipsoid.create_flattened_sphere (α := α)) name radius (0.0 : α)
  ellipsoid := ({ ellipsoid with body := (Gen.iso19111.projstring.guess_body (α := α)) radius } : (Gen.iso19111.model.Ellipsoid α))
  return ellipsoid

@[nospecialize] def Gen.iso19111.projstring.datum_from_proj {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  let t'1 ← (Gen.iso19111.projstring.prime_meridian_from_proj (α := α)) tokens
  let meridian := t'1
  let radius := (Gen.iso19111.projstring.token (α := α)) tokens "R"
  if ¬ (radius.isEmpty = true) then
    let t'2 ← (Gen.iso19111.projstring.parse_proj_number (α := α)) radius "Invalid R value"
    let radius'3 := t'2
    return (Gen.iso19111.projstring.frame_from_ellipsoid (α := α)) ((Gen.iso19111.projstring.sphere (α := α)) "unknown" radius'3) meridian
  let datum := (Gen.iso19111.projstring.token (α := α)) tokens "datum"
  let ellps := (Gen.iso19111.projstring.token (α := α)) tokens "ellps"
  let a_text := (Gen.iso19111.projstring.token (α := α)) tokens "a"
  let b_text := (Gen.iso19111.projstring.token (α := α)) tokens "b"
  let rf_text := (Gen.iso19111.projstring.token (α := α)) tokens "rf"
  let f_text := (Gen.iso19111.projstring.token (α := α)) tokens "f"
  let e_text := (Gen.iso19111.projstring.token (α := α)) tokens "e"
  let es_text := (Gen.iso19111.projstring.token (α := α)) tokens "es"
  let numeric := #[a_text, b_text, rf_text, f_text, e_text, es_text].any (fun (text : String) => !text.isEmpty)
  let mut a := (-1.0 : α)
  let mut b := (-1.0 : α)
  let mut rf := (-1.0 : α)
  if (¬ (datum.isEmpty = true)) ∨ (¬ (ellps.isEmpty = true)) then
    let mut t'4 : (Gen.iso19111.model.GeodeticReferenceFrame α) := default
    if datum.isEmpty = true then
      let t'5 ← (Gen.iso19111.projstring.named_ellipsoid_datum (α := α)) ellps meridian
      t'4 := t'5
    else
      let t'6 ← (Gen.iso19111.projstring.named_datum (α := α)) datum meridian
      t'4 := t'6
    let base := t'4
    if ¬ (numeric = true) then
      return base
    let base_ellipsoid := Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) base
    a := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) base_ellipsoid)
    let mut own_shape := #[b_text, rf_text, f_text, e_text, es_text].any (fun (text : String) => !text.isEmpty)
    if (((Gen.iso19111.projstring.token (α := α)) tokens "proj") = "ortho") ∧ (f_text = "0") then
      own_shape := false
    if own_shape = true then
      pure ()
    else
      if ¬ (datum.isEmpty = true) then
        rf := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) base_ellipsoid
      else
        match Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) base_ellipsoid with
        | some minor =>
          b := Gen.iso19111.model.Measure.si_value (α := α) minor
        | _ =>
          rf := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) base_ellipsoid
  if ¬ (a_text.isEmpty = true) then
    let t'9 ← (Gen.iso19111.projstring.parse_proj_number (α := α)) a_text "Invalid a value"
    a := t'9
  if (a > (0.0 : α)) ∧ ((b > (0.0 : α)) ∨ (¬ (b_text.isEmpty = true))) then
    if ¬ (b_text.isEmpty = true) then
      let t'10 ← (Gen.iso19111.projstring.parse_proj_number (α := α)) b_text "Invalid b value"
      b := t'10
    return (Gen.iso19111.projstring.frame_from_ellipsoid (α := α)) ((Gen.iso19111.projstring.identified_ellipsoid (α := α)) a (Gen.iso19111.projstring.Shape.TwoAxis b)) meridian
  if (a > (0.0 : α)) ∧ ((rf ≥ (0.0 : α)) ∨ (¬ (rf_text.isEmpty = true))) then
    if ¬ (rf_text.isEmpty = true) then
      let t'11 ← (Gen.iso19111.projstring.parse_proj_number (α := α)) rf_text "Invalid rf value"
      rf := t'11
    return (Gen.iso19111.projstring.frame_from_ellipsoid (α := α)) ((Gen.iso19111.projstring.identified_ellipsoid (α := α)) a (Gen.iso19111.projstring.Shape.Flattened rf)) meridian
  if (a > (0.0 : α)) ∧ (¬ (f_text.isEmpty = true)) then
    let t'12 ← (Gen.iso19111.projstring.parse_proj_number (α := α)) f_text "Invalid f value"
    let f := t'12
    return (Gen.iso19111.projstring.frame_from_ellipsoid (α := α)) ((Gen.iso19111.projstring.identified_ellipsoid (α := α)) a (Gen.iso19111.projstring.Shape.Flattened ((Gen.iso19111.projstring.inverse_flattening_of (α := α)) f))) meridian
  if (a > (0.0 : α)) ∧ (¬ (e_text.isEmpty = true)) then
    let t'13 ← (Gen.iso19111.projstring.parse_proj_number (α := α)) e_text "Invalid e value"
    let e := t'13
    let f := (1.0 : α) - (Num.cos (Num.asin e))
    return (Gen.iso19111.projstring.frame_from_ellipsoid (α := α)) ((Gen.iso19111.projstring.identified_ellipsoid (α := α)) a (Gen.iso19111.projstring.Shape.Flattened ((Gen.iso19111.projstring.inverse_flattening_of (α := α)) f))) meridian
  if (a > (0.0 : α)) ∧ (¬ (es_text.isEmpty = true)) then
    let t'14 ← (Gen.iso19111.projstring.parse_proj_number (α := α)) es_text "Invalid es value"
    let es := t'14
    let f := (1.0 : α) - (Num.sqrt ((1.0 : α) - es))
    return (Gen.iso19111.projstring.frame_from_ellipsoid (α := α)) ((Gen.iso19111.projstring.identified_ellipsoid (α := α)) a (Gen.iso19111.projstring.Shape.Flattened ((Gen.iso19111.projstring.inverse_flattening_of (α := α)) f))) meridian
  if ((((a > (0.0 : α)) ∧ (b_text.isEmpty = true)) ∧ (rf_text.isEmpty = true)) ∧ (e_text.isEmpty = true)) ∧ (es_text.isEmpty = true) then
    return (Gen.iso19111.projstring.frame_from_ellipsoid (α := α)) ((Gen.iso19111.projstring.sphere (α := α)) "unknown" a) meridian
  for (text, key) in #[(b_text, "b"), (rf_text, "rf"), (f_text, "f"), (e_text, "e"), (es_text, "es")] do
    if (¬ (text.isEmpty = true)) ∧ (a_text.isEmpty = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid (key ++ " found, but a missing"))
  return (Gen.iso19111.projstring.override_meridian (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 (α := α)) meridian

@[nospecialize] def Gen.iso19111.projstring.spherical_from_proj_string {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← (Gen.iso19111.projstring.datum_from_proj (α := α)) tokens
  let datum := (Gen.iso19111.proj_crs.titled_datum (α := α)) t'1 tokens
  let degree := Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  return Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.proj_crs.title_or_unknown (α := α)) tokens), datum := some datum, ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Planetocentric longitude" "V" "east" degree, (Gen.iso19111.model.Axis.new (α := α)) "Planetocentric latitude" "U" "north" degree] } : (Gen.iso19111.model.SphericalCS α)) } : (Gen.iso19111.model.SphericalGeodeticCRS α)))

@[nospecialize] def Gen.iso19111.projstring.geographic_from_proj_string {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  if (tokens.any (fun ((key, _) : (String × String)) => decide (key = "geoc"))) = true then
    return (← (Gen.iso19111.projstring.spherical_from_proj_string (α := α)) tokens)
  let t'1 ← (Gen.iso19111.projstring.datum_from_proj (α := α)) tokens
  let datum := (Gen.iso19111.proj_crs.titled_datum (α := α)) t'1 tokens
  let axis := (Gen.iso19111.projstring.token (α := α)) tokens "axis"
  let mut t'2 : (Array (Gen.iso19111.model.Axis α)) := default
  if axis.isEmpty = true then
    let t'3 ← (Gen.iso19111.projstring.geographic_axis (α := α)) 'e' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    let t'4 ← (Gen.iso19111.projstring.geographic_axis (α := α)) 'n' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    t'2 := #[t'3, t'4]
  else
    if (Rs.slen axis) = (3 : Int) then
      let mut letters := Rs.chars axis
      let t'5 := Rs.getO letters 0
      letters := Rs.slice letters 1 (Int.ofNat letters.size)
      let first := t'5.getD 'e'
      let t'6 := Rs.getO letters 0
      letters := Rs.slice letters 1 (Int.ofNat letters.size)
      let second := t'6.getD 'n'
      let t'7 ← (Gen.iso19111.projstring.geographic_axis (α := α)) first (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
      let t'8 ← (Gen.iso19111.projstring.geographic_axis (α := α)) second (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
      t'2 := #[t'7, t'8]
    else
      throw (Gen.iso19111.model.FactoryError.Invalid ("Unhandled axis=" ++ axis))
  let mut axes := t'2
  let t'9 ← (Gen.iso19111.bound_import.ellipsoidal_height_axis (α := α)) tokens
  axes := axes ++ t'9.toArray
  return Gen.iso19111.model.Crs.Geographic ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.proj_crs.title_or_unknown (α := α)) tokens), datum := some datum, ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.EllipsoidalCS α)), implicit_cs := true } : (Gen.iso19111.model.GeographicCRS α))

@[nospecialize] def Gen.iso19111.projstring.pole_text {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : (Option String) := do
  match conversion.identified.extension_proj4.or (Gen.iso19111.model.Conversion.pole_rotation_proj_string (α := α) conversion) with
  | some text =>
    return (← some text)
  | _ =>
    pure ()
  let name := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)
  let t'1 ← Rs.stripPrefix name (Rs.pStr "PROJ ob_tran ")
  let rest := t'1
  if ¬ (((Gen.iso19111.projstring.geographic_ob_tran (α := α)) name) = true) then
    return (← none)
  let mut text := "+proj=ob_tran"
  for word in Rs.words rest do
    text := text ++ (" +" ++ word)
  for parameter in Gen.iso19111.model.Conversion.parameters' (α := α) conversion do
    match Gen.iso19111.model.Parameter.value' (α := α) parameter with
    | Gen.iso19111.model.ParameterValue.Measure measure =>
      text := text ++ (" +" ++ (Gen.iso19111.model.Parameter.name' (α := α) parameter) ++ "=" ++ (Num.disp (Gen.iso19111.model.Measure.value' (α := α) measure)))
    | _ =>
      pure ()
  some text

@[nospecialize] def Gen.iso19111.projstring.derived_geographic_steps {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (derived : (Gen.iso19111.niche.DerivedCRS α)) : (Except Gen.iso19111.model.FactoryError (Option (Array String))) := do
  if (Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) ≠ Gen.iso19111.niche.DerivedKind.Geographic then
    return none
  let some geographic := (Gen.iso19111.projstring.geographic_of (α := α)) source
    | throw (Gen.iso19111.model.FactoryError.Format "the source CRS is not geographic")
  let some (Gen.iso19111.model.GeodeticCRS.Geographic base) := Gen.iso19111.niche.DerivedCRS.geodetic_base (α := α) derived
    | return none
  let conversion := Gen.iso19111.niche.DerivedCRS.deriving_conversion (α := α) derived
  let pole_rotation := ((Gen.iso19111.projstring.pole_text (α := α)) conversion).or (if (Rs.startsWith (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) (Rs.pStr "PROJ ob_tran")) then some (Gen.iso19111.model.Conversion.export_to_proj_string (α := α) conversion).toOption else none).join
  let some pole_rotation'3 := pole_rotation
    | let t'2 ← Gen.iso19111.model.Conversion.export_to_proj_string (α := α) conversion
      return some #[t'2]
  let mut steps : (Array String) := #[]
  match (Gen.iso19111.projstring.geographic_axis_order (α := α)) geographic with
  | some order =>
    steps := steps.push ("+proj=axisswap +order=" ++ order)
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.angular_unit_step (α := α)) geographic with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  let mut pole := (Gen.iso19111.projstring.normalize_ob_tran (α := α)) pole_rotation'3
  let t'5 := Gen.iso19111.projstring.append_ellipsoid_and_meridian (α := α) pole geographic base
  pole := t'5
  steps := steps.push pole
  steps := steps.push "+proj=unitconvert +xy_in=rad +xy_out=deg"
  match Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) derived with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal cs =>
    match (Gen.iso19111.projstring.axis_order_text (α := α)) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) cs) with
    | some order =>
      steps := steps.push ("+proj=axisswap +order=" ++ order)
    | _ =>
      pure ()
  | _ =>
    pure ()
  return some steps

@[nospecialize] def Gen.iso19111.projstring.spherical_source_projection {α : Type} [Num α] (spherical : (Gen.iso19111.model.SphericalGeodeticCRS α)) (projected : (Gen.iso19111.model.ProjectedCRS α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let base := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected
  if ¬ ((match base with | Gen.iso19111.model.GeodeticCRS.Spherical _ => true | _ => false) = true) then
    throw (Gen.iso19111.model.FactoryError.Format "the projected CRS base is not spherical")
  let t'1 ← (Gen.iso19111.projstring.inverted_spherical_steps (α := α)) spherical
  let mut steps := t'1
  let t'2 ← Gen.iso19111.model.ProjectedCRS.conversion_proj_string (α := α) projected
  let mut projection := t'2
  match Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) base with
  | some ellipsoid =>
    projection := projection.push ' '
    projection := projection ++ ((Gen.iso19111.projstring.ellipsoid_proj (α := α)) ellipsoid)
  | _ =>
    pure ()
  match (Gen.iso19111.model.GeodeticCRS.datum (α := α) base).bind (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.projstring.prime_meridian_proj (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame)) with
  | some clause =>
    projection := projection.push ' '
    projection := projection ++ clause
  | _ =>
    pure ()
  steps := steps.push projection
  match (Gen.iso19111.projstring.projected_unit_step (α := α)) projected with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.trailing_axis_order (α := α)) projected with
  | some order =>
    steps := steps.push ("+proj=axisswap +order=" ++ order)
  | _ =>
    pure ()
  return steps

@[nospecialize] def Gen.iso19111.projstring.topocentric_steps {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (projected : (Gen.iso19111.model.ProjectedCRS α)) : (Except Gen.iso19111.model.FactoryError (Option (Array String))) := do
  let conversion := Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected
  let method := Gen.iso19111.model.Conversion.method' (α := α) conversion
  let code := if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then (Gen.iso19111.model.OperationMethod.code' (α := α) method) else ""
  let ellipsoid := Option.map (Gen.iso19111.projstring.ellipsoid_proj (α := α)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected))
  let mut topocentric := "+proj=topocentric"
  let mut steps : (Array String) := #[]
  match code with
  | "9836" =>
    let t'2 ← Gen.iso19111.model.Conversion.export_to_proj_string (α := α) conversion
    topocentric := t'2
  | "9837" =>
    let some geographic := (Gen.iso19111.projstring.geographic_of (α := α)) source
      | throw (Gen.iso19111.model.FactoryError.Format "Export of Geographic/Topocentric conversion to a PROJ string requires an input geographic CRS")
    match (Gen.iso19111.projstring.geographic_axis_order (α := α)) geographic with
    | some order =>
      steps := steps.push ("+proj=axisswap +order=" ++ order)
    | _ =>
      pure ()
    let degrees := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide (((Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis))) = (some "deg"))) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0)).getD false
    if degrees = true then
      let height := if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (3 : Int) then " +z_in=m" else ""
      let height_out := if height.isEmpty = true then "" else " +z_out=m"
      steps := steps.push ("+proj=unitconvert +xy_in=deg" ++ height ++ " +xy_out=rad" ++ height_out)
    let mut cart := "+proj=cart"
    match ellipsoid with
    | some ellipsoid'4 =>
      cart := cart.push ' '
      cart := cart ++ ellipsoid'4
    | _ =>
      pure ()
    steps := steps.push cart
    for (key, parameter, unit) in #[("lat_0", (8834 : Int), Gen.iso19111.model.UnitOfMeasure.degree (α := α)), ("lon_0", (8835 : Int), Gen.iso19111.model.UnitOfMeasure.degree (α := α)), ("h_0", (8836 : Int), Gen.iso19111.model.UnitOfMeasure.metre (α := α))] do
      let value := (Option.map (fun (measure : (Gen.iso19111.model.Measure α)) => Gen.iso19111.model.Measure.convert_to (α := α) measure unit) (Gen.iso19111.model.Conversion.measure_of_code (α := α) conversion parameter)).getD (0.0 : α)
      topocentric := topocentric ++ (" +" ++ key ++ "=" ++ ((Gen.iso19111.pipeline.proj_number (α := α)) value))
  | _ =>
    return none
  match ellipsoid with
  | some ellipsoid'8 =>
    topocentric := topocentric.push ' '
    topocentric := topocentric ++ ellipsoid'8
  | _ =>
    pure ()
  steps := steps.push topocentric
  return some steps

@[nospecialize] def Gen.iso19111.projstring.projection_steps {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  match target with
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric) =>
    return (← (Gen.iso19111.projstring.geocentric_steps (α := α)) source geocentric)
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.geographic_of (α := α)) target with
  | some target_geographic =>
    let some source_geographic := (Gen.iso19111.projstring.geographic_of (α := α)) source
      | throw (Gen.iso19111.model.FactoryError.Format "the source CRS is not geographic")
    return (Gen.iso19111.projstring.geographic_steps (α := α)) source_geographic target_geographic
  | _ =>
    pure ()
  match target with
  | Gen.iso19111.model.Crs.Derived derived =>
    let t'4 ← (Gen.iso19111.projstring.derived_geographic_steps (α := α)) source derived
    match t'4 with
    | some steps =>
      return steps
    | _ =>
      pure ()
  | _ =>
    pure ()
  let Gen.iso19111.model.Crs.Projected projected := target
    | throw (Gen.iso19111.model.FactoryError.Format "this operation is not a projection of the source CRS")
  let t'7 ← (Gen.iso19111.projstring.topocentric_steps (α := α)) source projected
  match t'7 with
  | some steps =>
    return steps
  | _ =>
    pure ()
  match source with
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical) =>
    return (← (Gen.iso19111.projstring.spherical_source_projection (α := α)) spherical projected)
  | _ =>
    pure ()
  let some geographic := (Gen.iso19111.projstring.geographic_of (α := α)) source
    | throw (Gen.iso19111.model.FactoryError.Format "the source CRS is not geographic")
  let mut t'10 : (Gen.iso19111.model.GeographicCRS α) := default
  match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected with
  | Gen.iso19111.model.GeodeticCRS.Geographic base =>
    t'10 := base
  | Gen.iso19111.model.GeodeticCRS.Spherical _ =>
    t'10 := geographic
  | Gen.iso19111.model.GeodeticCRS.Geocentric _ =>
    throw (Gen.iso19111.model.FactoryError.Format "the projected CRS base is not geographic")
  let base := t'10
  let mut steps : (Array String) := #[]
  match (Gen.iso19111.projstring.geographic_axis_order (α := α)) geographic with
  | some order =>
    steps := steps.push ((Gen.iso19111.projstring.source_axis_swap (α := α)) order)
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.angular_unit_step (α := α)) geographic with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.ob_tran_geographic_step (α := α)) projected geographic base with
  | some ob_tran =>
    steps := steps.push ob_tran
    steps := steps.push "+proj=unitconvert +xy_in=rad +xy_out=deg"
    steps := steps.push "+proj=axisswap +order=2,1"
    return steps
  | _ =>
    pure ()
  if ((Gen.iso19111.projstring.same_meridian_angle (α := α)) geographic base) = true then
    match (Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) base, ((Gen.iso19111.projstring.meridian_of (α := α)) base).bind (Gen.iso19111.projstring.prime_meridian_proj (α := α))) with
    | (some ellipsoid, some clause) =>
      steps := steps.push ("+inv +proj=longlat " ++ ((Gen.iso19111.projstring.ellipsoid_proj (α := α)) ellipsoid) ++ " " ++ clause)
    | _ =>
      pure ()
  if (Gen.iso19111.model.Conversion.is_popular_visualisation_mercator (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected)) = true then
    steps := steps.push "+proj=webmerc +ellps=WGS84"
  else
    let t'14 ← Gen.iso19111.model.ProjectedCRS.conversion_proj_string (α := α) projected
    let mut projection := t'14
    let t'16 := Gen.iso19111.projstring.append_ellipsoid (α := α) projection base
    projection := t'16
    let t'18 := Gen.iso19111.projstring.append_meridian (α := α) projection base
    projection := t'18
    steps := steps.push projection
  match (Gen.iso19111.projstring.projected_unit_step (α := α)) projected with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.trailing_axis_order (α := α)) projected with
  | some order =>
    steps := steps.push ("+proj=axisswap +order=" ++ order)
  | _ =>
    pure ()
  return steps

@[nospecialize] def Gen.iso19111.projstring.derived_pole_step {α : Type} [Num α] (derived : (Gen.iso19111.niche.DerivedCRS α)) : (Option String) := do
  let some (Gen.iso19111.model.GeodeticCRS.Geographic base) := Gen.iso19111.niche.DerivedCRS.geodetic_base (α := α) derived
    | return (← none)
  let conversion := Gen.iso19111.niche.DerivedCRS.deriving_conversion (α := α) derived
  let t'2 ← (Gen.iso19111.projstring.pole_text (α := α)) conversion
  let pole := t'2
  let mut pole'3 := (Gen.iso19111.projstring.normalize_ob_tran (α := α)) pole
  let t'5 := Gen.iso19111.projstring.append_ellipsoid_and_meridian (α := α) pole'3 base base
  pole'3 := t'5
  some pole'3

@[nospecialize] def Gen.iso19111.projstring.operation_proj_string {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← (Gen.iso19111.projstring.projection_steps (α := α)) source target
  let steps := t'1
  let inverted_swap := steps.any (fun (step : String) => Rs.startsWith step (Rs.pStr "+inv +proj=axisswap"))
  if (((Gen.iso19111.projstring.geographic_of (α := α)) target).isSome = true) ∨ (inverted_swap = true) then
    let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
    for step in steps do
      let t'3 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter step
      formatter := t'3
    return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
  return (Gen.iso19111.projstring.pipeline (α := α)) steps

@[nospecialize] def Gen.iso19111.projstring.derived_geographic_proj {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : (Except Gen.iso19111.model.FactoryError String) := do
  if (Gen.iso19111.niche.DerivedCRS.kind (α := α) crs) ≠ Gen.iso19111.niche.DerivedKind.Geographic then
    throw (Gen.iso19111.model.FactoryError.Format "this CRS kind has no PROJ string export")
  let some step := (Gen.iso19111.model.Conversion.pole_rotation_proj_string (α := α) (Gen.iso19111.niche.DerivedCRS.deriving_conversion (α := α) crs)).or (Gen.iso19111.model.Conversion.export_to_proj_string (α := α) (Gen.iso19111.niche.DerivedCRS.deriving_conversion (α := α) crs)).toOption
    | throw (Gen.iso19111.model.FactoryError.Format "DerivedGeographicCRS cannot be exported to PROJ string")
  let t'1 ← Rs.okOr (Gen.iso19111.niche.DerivedCRS.geodetic_base (α := α) crs) (Gen.iso19111.model.FactoryError.Format "DerivedGeographicCRS cannot be exported to PROJ string")
  let base := t'1
  let mut text := step
  let datum := (Gen.iso19111.projstring.crs_datum_clause (α := α)) base extras
  if ¬ (datum.isEmpty = true) then
    text := text.push ' '
    text := text ++ datum
  text := text ++ " +no_defs +type=crs"
  return text

@[nospecialize] def Gen.iso19111.projstring.proj_based_shell {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let t'1 ← (Gen.iso19111.projstring.datum_from_proj (α := α)) tokens
  let datum := (Gen.iso19111.proj_crs.grid_datum (α := α)) t'1 tokens
  let t'2 ← (Gen.iso19111.bound_import.build_unit (α := α)) tokens "units" "to_meter"
  let unit := t'2
  let (method_name, parameters) := (Gen.iso19111.projstring.proj_based_method (α := α)) tokens
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method_name "" "" parameters
  conversion := ({ conversion with identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown" } : (Gen.iso19111.model.Conversion α))
  let name := (((Gen.iso19111.projstring.param_token (α := α)) tokens "title").filter (fun (title : String) => !title.isEmpty)).getD "unknown"
  let t'3 ← (Gen.iso19111.projstring.geographic_axis (α := α)) 'e' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let t'4 ← (Gen.iso19111.projstring.geographic_axis (α := α)) 'n' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let base : (Gen.iso19111.model.GeographicCRS α) := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown", datum := some datum, ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[t'3, t'4] } : (Gen.iso19111.model.EllipsoidalCS α)), implicit_cs := true } : (Gen.iso19111.model.GeographicCRS α))
  return (Gen.iso19111.model.ProjectedCRS.create (α := α)) name (Gen.iso19111.model.GeodeticCRS.Geographic base) conversion ((Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) unit)

@[nospecialize] def Gen.iso19111.projstring.derived_geographic_ob_tran {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let t'1 ← (Gen.iso19111.projstring.proj_based_shell (α := α)) tokens
  let mut shell := t'1
  if ¬ (((Gen.iso19111.projstring.geographic_ob_tran (α := α)) shell.conversion.method.name) = true) then
    return none
  let Gen.iso19111.model.GeodeticCRS.Geographic base := shell.base
    | return none
  shell := ({ shell with conversion := ({ shell.conversion with identified := ({ shell.conversion.identified with extension_proj4 := some ((Gen.iso19111.projstring.operation_body (α := α)) tokens) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α)) } : (Gen.iso19111.model.ProjectedCRS α))
  let coordinate_system := Gen.iso19111.model.CoordinateSystem.Ellipsoidal base.coordinate_system
  Except.map (fun (derived : (Gen.iso19111.niche.DerivedCRS α)) => some (Gen.iso19111.model.Crs.Derived derived)) ((Gen.iso19111.niche.DerivedCRS.create (α := α)) "unknown" (Gen.iso19111.model.Crs.Geographic base) shell.conversion coordinate_system)

@[nospecialize] def Gen.iso19111.projstring.proj_based_projected {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← (Gen.iso19111.projstring.proj_based_shell (α := α)) tokens
  let mut crs := t'1
  if ((Gen.iso19111.projstring.geographic_ob_tran (α := α)) crs.conversion.method.name) = true then
    crs := ({ crs with conversion := ({ crs.conversion with identified := ({ crs.conversion.identified with extension_proj4 := some ((Gen.iso19111.projstring.operation_body (α := α)) tokens) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α)) } : (Gen.iso19111.model.ProjectedCRS α))
  return Gen.iso19111.model.Crs.Projected crs

@[nospecialize] def Gen.iso19111.projstring.geocentric_from_pipeline {α : Type} [Num α] (steps : (Array Gen.iso19111.projstring.PipeStep)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let tokens := (Gen.iso19111.projstring.step_tokens (α := α)) (Rs.idx steps (0 : Int))
  let t'1 ← (Gen.iso19111.projstring.datum_from_proj (α := α)) tokens
  let datum := t'1
  let mut unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  if (Int.ofNat steps.size) = (2 : Int) then
    let xy_in := (Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps (1 : Int)) "xy_in"
    let xy_out := (Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps (1 : Int)) "xy_out"
    let z_in := (Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps (1 : Int)) "z_in"
    let z_out := (Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps (1 : Int)) "z_out"
    if (((xy_in ≠ "m") ∨ (z_in ≠ "m")) ∨ (xy_out.isEmpty = true)) ∨ (xy_out ≠ z_out) then
      throw (Gen.iso19111.model.FactoryError.Invalid "unhandled values for xy_in, z_in, xy_out or z_out")
    let t'2 ← (Gen.iso19111.projstring.unit_from_xy_out (α := α)) xy_out
    unit := t'2
  return Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown", datum := some datum, ensemble := none, coordinate_system := (Gen.iso19111.model.CartesianCS.create_geocentric (α := α)) unit } : (Gen.iso19111.model.GeocentricCRS α)))

@[nospecialize] def Gen.iso19111.projstring.geographic_from_pipeline {α : Type} [Num α] (steps : (Array Gen.iso19111.projstring.PipeStep)) (i_unit : (Option Int)) (i_swap : (Option Int)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let step := Rs.idx steps (0 : Int)
  let tokens := (Gen.iso19111.projstring.step_tokens (α := α)) step
  let t'1 ← (Gen.iso19111.projstring.datum_from_proj (α := α)) tokens
  let datum := (Gen.iso19111.proj_crs.titled_datum (α := α)) t'1 tokens
  let t'2 ← (Gen.iso19111.projstring.angular_unit (α := α)) steps (0 : Int) i_unit
  let unit := t'2
  let t'3 ← (Gen.iso19111.projstring.swap_order (α := α)) steps i_swap
  let order := t'3
  let t'4 ← (Gen.iso19111.projstring.axis_pair (α := α)) order unit Gen.iso19111.projstring.AxisKind.Geographic
  let axes := t'4
  if (step.params.any (fun ((key, _) : (String × String)) => decide (key = "geoc"))) = true then
    return Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.proj_crs.title_or_unknown (α := α)) tokens), datum := some datum, ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α)) } : (Gen.iso19111.model.SphericalGeodeticCRS α)))
  return Gen.iso19111.model.Crs.Geographic ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.proj_crs.title_or_unknown (α := α)) tokens), datum := some datum, ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.EllipsoidalCS α)), implicit_cs := true } : (Gen.iso19111.model.GeographicCRS α))

end ProjModel
