-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.projections.conversions.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projstring.geodetic_member {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble).findSome? (fun (member : (Gen.iso19111.model.Datum α)) => match member with | Gen.iso19111.model.Datum.Geodetic frame => some frame | _ => none)

@[nospecialize] def Gen.iso19111.projstring.meridian_of {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.PrimeMeridian α)) := do
  match Gen.iso19111.model.GeographicCRS.datum' (α := α) crs with
  | some datum =>
    return (← some (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum))
  | _ =>
    pure ()
  let t'3 ← Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs
  Option.map (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α)) ((Gen.iso19111.projstring.geodetic_member (α := α)) t'3)

@[nospecialize] def Gen.iso19111.projstring.prime_meridian_named {α : Type} [Num α] (name : String) (degrees : α) : (Gen.iso19111.model.PrimeMeridian α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, longitude := ({ value := degrees, unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α))

@[nospecialize] def Gen.iso19111.projstring.meridian_for {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (meridian : (Option (Gen.iso19111.model.PrimeMeridian α))) : (Gen.iso19111.model.PrimeMeridian α) :=
  (let t'1 := meridian; match t'1 with | some meridian'2 => meridian'2 | none => (if ((Gen.iso19111.model.Ellipsoid.celestial_body (α := α) ellipsoid) ≠ "Earth") then ((Gen.iso19111.projstring.prime_meridian_named (α := α)) "Reference meridian" (0.0 : α)) else (match t'1 with | none => Gen.iso19111.model.PrimeMeridian.greenwich (α := α) | _ => default)) | _ => (match t'1 with | none => Gen.iso19111.model.PrimeMeridian.greenwich (α := α) | _ => default))

@[nospecialize] def Gen.iso19111.projstring.frame_from_ellipsoid {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (meridian : (Option (Gen.iso19111.model.PrimeMeridian α))) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (let name := if (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid) = "unknown" then "unknown" else ("Unknown based on " ++ (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid) ++ " ellipsoid"); let meridian'1 := (Gen.iso19111.projstring.meridian_for (α := α)) ellipsoid meridian; (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) name ellipsoid meridian'1)

@[nospecialize] def Gen.iso19111.projstring.meridian_or_greenwich {α : Type} [Num α] (meridian : (Option (Gen.iso19111.model.PrimeMeridian α))) : (Gen.iso19111.model.PrimeMeridian α) :=
  meridian.getD (Gen.iso19111.model.PrimeMeridian.greenwich (α := α))

@[nospecialize] def Gen.iso19111.projstring.override_meridian {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (meridian : (Option (Gen.iso19111.model.PrimeMeridian α))) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  match meridian with | none => frame | some meridian'1 => (let ellipsoid := Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame; (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) ("Unknown based on " ++ (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid) ++ " ellipsoid") ellipsoid meridian'1)

@[nospecialize] def Gen.iso19111.projstring.named_datum {α : Type} [Num α] (datum : String) (meridian : (Option (Gen.iso19111.model.PrimeMeridian α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  let mut t'1 : (Gen.iso19111.model.GeodeticReferenceFrame α) := default
  match datum with
  | "WGS84" =>
    t'1 := Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 (α := α)
  | "NAD83" =>
    t'1 := Gen.iso19111.model.GeodeticReferenceFrame.epsg_6269 (α := α)
  | "NAD27" =>
    t'1 := Gen.iso19111.model.GeodeticReferenceFrame.epsg_6267 (α := α)
  | other =>
    let t'6 ← Rs.okOr ((Gen.iso19111.projstring.DATUM_DESCS (α := α) : (Array (Gen.iso19111.projstring.DatumDesc α))).find? (fun (desc : (Gen.iso19111.projstring.DatumDesc α)) => decide (desc.proj_name = other))) (Gen.iso19111.model.FactoryError.Invalid ("unknown datum " ++ other))
    let desc := t'6
    let mut ellipsoid := (Gen.iso19111.model.Ellipsoid.create_flattened_sphere (α := α)) desc.ellipsoid_name desc.a desc.inverse_flattening
    ellipsoid := ({ ellipsoid with identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) desc.ellipsoid_name) "EPSG" desc.ellipsoid_code } : (Gen.iso19111.model.Ellipsoid α))
    let mut frame := (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) desc.datum_name ellipsoid ((Gen.iso19111.projstring.meridian_or_greenwich (α := α)) meridian)
    frame := ({ frame with identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) desc.datum_name) "EPSG" desc.datum_code } : (Gen.iso19111.model.GeodeticReferenceFrame α))
    return frame
  let frame := t'1
  return (Gen.iso19111.projstring.override_meridian (α := α)) frame meridian

@[nospecialize] def Gen.iso19111.projstring.named_ellipsoid_datum {α : Type} [Num α] (ellps : String) (meridian : (Option (Gen.iso19111.model.PrimeMeridian α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  let mut t'1 : (String × (Gen.iso19111.model.Ellipsoid α)) := default
  match ellps with
  | "WGS84" =>
    t'1 := ("WGS 84", Gen.iso19111.model.Ellipsoid.wgs84 (α := α))
  | "GRS80" =>
    t'1 := ("GRS 1980", Gen.iso19111.model.Ellipsoid.grs80 (α := α))
  | _ =>
    let t'5 ← Rs.okOr ((Gen.ellipsoid.PJ_ELLPS (α := α) : (Array (String × String × α × α × Bool))).find? (fun ((id', _, _, _, _) : (String × String × α × α × Bool)) => decide (id' = ellps))) (Gen.iso19111.model.FactoryError.Invalid ("unknown ellipsoid " ++ ellps))
    let (_, name, major, second, is_inverse) := t'5
    let ellipsoid := if is_inverse = true then ((Gen.iso19111.model.Ellipsoid.create_flattened_sphere (α := α)) name major second) else ((Gen.iso19111.model.Ellipsoid.create_two_axis (α := α)) name major second)
    t'1 := (name, ellipsoid)
  let (name, ellipsoid) := t'1
  return (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) ("Unknown based on " ++ name ++ " ellipsoid") ellipsoid ((Gen.iso19111.projstring.meridian_or_greenwich (α := α)) meridian)

@[nospecialize] def Gen.iso19111.projstring.prime_meridian_from_proj {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.PrimeMeridian α))) := do
  let text := (Gen.iso19111.projstring.token (α := α)) tokens "pm"
  if text.isEmpty = true then
    return none
  match (Gen.iso19111.projstring.angular_value (α := α)) text with
  | some degrees =>
    return some ((Gen.iso19111.projstring.prime_meridian_named (α := α)) "unknown" degrees)
  | _ =>
    pure ()
  if text = "paris" then
    return some (Gen.iso19111.model.PrimeMeridian.paris (α := α))
  let t'1 ← Rs.okOr ((Gen.iso19111.projstring.PRIME_MERIDIANS (α := α) : (Array (String × α))).find? (fun ((id', _) : (String × α)) => decide (id' = text))) (Gen.iso19111.model.FactoryError.Invalid ("unknown pm " ++ text))
  let (_, degrees) := t'1
  let mut name := text
  if (Rs.getStr name (0 : Int) (1 : Int)).isSome then
    name := Rs.sliceStr name 0 (0 : Int) ++ (Rs.upper (Rs.sliceStr name (0 : Int) (1 : Int))) ++ Rs.sliceStr name (1 : Int) (Rs.slen name)
  return some ((Gen.iso19111.projstring.prime_meridian_named (α := α)) name degrees)

@[nospecialize] def Gen.iso19111.projstring.named_methods {α : Type} [Num α] (proj : String) : (Array Gen.iso19111.parammap.MethodMap) :=
  (let name := match proj with | "etmerc" | "utm" => "tmerc" | "somerc" => "omerc" | other => other; ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).filter (fun (method : Gen.iso19111.parammap.MethodMap) => decide (method.proj_name = (some name))))

@[nospecialize] def Gen.iso19111.projstring.ProjKind.of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (proj : String) : (Option Gen.iso19111.projstring.ProjKind) :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical _) => some Gen.iso19111.projstring.ProjKind.Geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => some Gen.iso19111.projstring.ProjKind.Geocentric | Gen.iso19111.model.Crs.Projected _ => some (Gen.iso19111.projstring.ProjKind.Projected ((Gen.iso19111.projstring.named_methods (α := α)) proj).isEmpty) | _ => none

@[nospecialize] def Gen.iso19111.projstring.extend_identified {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (bare : String) : (Gen.iso19111.model.Identified α) := Id.run do
  let mut identified := identified
  let PREFIX : String := "PROJ CRS string: "
  if ¬ ((Rs.contains identified.remarks (Rs.pStr PREFIX)) = true) then
    identified := ({ identified with remarks := if identified.remarks.isEmpty = true then (PREFIX ++ bare) else (PREFIX ++ bare ++ ". " ++ identified.remarks) } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with extension_proj4 := some bare } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.projstring.method_keys {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Array String) := Id.run do
  let methods := (Gen.iso19111.projstring.named_methods (α := α)) proj
  let mut keys := methods.flatMap (fun (method : Gen.iso19111.parammap.MethodMap) => method.params.filterMap (fun (param : Gen.iso19111.parammap.ParamMap) => param.proj_name))
  for aux in methods.filterMap (fun (method : Gen.iso19111.parammap.MethodMap) => method.proj_aux) do
    let t'1 := Rs.splitOnce aux (Rs.pChar '=')
    match t'1 with
    | some (key, value) =>
      if (((Gen.iso19111.projstring.param_token (α := α)) tokens key) = (some value)) then
        keys := keys.push key
      else
        match t'1 with
        | some _ =>
          pure ()
        | none =>
          if (((Gen.iso19111.projstring.param_token (α := α)) tokens aux).isSome = true) then
            keys := keys.push aux
          else
            match t'1 with
            | none =>
              pure ()
            | _ =>
              return default
        | _ =>
          match t'1 with
          | none =>
            pure ()
          | _ =>
            return default
    | _ =>
      match t'1 with
      | some _ =>
        pure ()
      | none =>
        if (((Gen.iso19111.projstring.param_token (α := α)) tokens aux).isSome = true) then
          keys := keys.push aux
        else
          match t'1 with
          | none =>
            pure ()
          | _ =>
            return default
      | _ =>
        match t'1 with
        | none =>
          pure ()
        | _ =>
          return default
  return keys

@[nospecialize] def Gen.iso19111.projstring.recognized {α : Type} [Num α] (proj : String) (kind : Gen.iso19111.projstring.ProjKind) (key : String) (tokens : (Array (String × String))) : Bool := Id.run do
  let t'1 := key
  match t'1 with
  | "wktext" =>
    return false
  | "geoid_crs" =>
    return ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoidgrids").isSome
  | "approx" =>
    if ((match proj with | "tmerc" | "utm" => true | _ => false) = true) then
      return true
    else
      match t'1 with
      | _ =>
        pure ()
  | _ =>
    match t'1 with
    | _ =>
      pure ()
  if ((Gen.engine.GLOBAL_KEYS (α := α) : (Array String)).contains key) = true then
    return true
  match kind with
  | Gen.iso19111.projstring.ProjKind.Projected true =>
    return true
  | Gen.iso19111.projstring.ProjKind.Projected false =>
    return ((((Gen.iso19111.projstring.method_keys (α := α)) proj tokens).contains key) || (((Gen.iso19111.projstring.selector_keys (α := α)) proj tokens).contains key)) || ((((Gen.iso19111.projstring.named_methods (α := α)) proj).filterMap (fun (method : Gen.iso19111.parammap.MethodMap) => method.proj_aux)).any (fun (aux : String) => decide (((Option.map (fun ((name, _) : (String × String)) => name) (Rs.splitOnce aux (Rs.pChar '='))).getD aux) = key)))
  | Gen.iso19111.projstring.ProjKind.Geographic | Gen.iso19111.projstring.ProjKind.Geocentric =>
    return false

@[nospecialize] def Gen.iso19111.projstring.extension_tokens {α : Type} [Num α] (kind : (Option Gen.iso19111.projstring.ProjKind)) (proj : String) (tokens : (Array (String × String))) : (Array (String × String)) := Id.run do
  let some kind'1 := kind
    | return tokens
  let mut keys_seen : (Array String) := #[]
  let mut t'3 : (Array (String × String)) := default
  if True then
    let mut kept_c : (Array (String × String)) := #[]
    for item_c in tokens do
      let (key, _) := item_c
      let key'4 := key
      if key'4 = "proj" then
        if True then
          if true = true then
            kept_c := kept_c.push item_c
          continue
      if ((match key'4 with | "title" | "inv" => true | _ => false) = true) ∨ ((keys_seen.contains key'4) = true) then
        if True then
          if false = true then
            kept_c := kept_c.push item_c
          continue
      keys_seen := keys_seen.push key'4
      if ((Gen.iso19111.projstring.recognized (α := α)) proj kind'1 key'4 tokens) = true then
        kept_c := kept_c.push item_c
    t'3 := kept_c
  return t'3

@[nospecialize] def Gen.iso19111.projstring.attach_proj_extension {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (proj : String) (tokens : (Array (String × String))) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut crs := crs
  let kept := (Gen.iso19111.projstring.proj_first (α := α)) ((Gen.iso19111.projstring.extension_tokens (α := α)) ((Gen.iso19111.projstring.ProjKind.of (α := α)) crs proj) proj tokens)
  let bare := Rs.replace ((Gen.iso19111.projstring.cleaned_proj_string (α := α)) kept) (Rs.pStr " +type=crs") ""
  match crs with
  | Gen.iso19111.model.Crs.Projected projected =>
    let mut projected := projected
    let t'3 := Gen.iso19111.projstring.extend_identified (α := α) projected.identified bare
    projected := ({ projected with identified := t'3 } : (Gen.iso19111.model.ProjectedCRS α))
    crs := Gen.iso19111.model.Crs.Projected projected
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let mut geographic := geographic
    let t'6 := Gen.iso19111.projstring.extend_identified (α := α) geographic.identified bare
    geographic := ({ geographic with identified := t'6 } : (Gen.iso19111.model.GeographicCRS α))
    crs := Gen.iso19111.model.Crs.Geographic geographic
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric) =>
    let mut geocentric := geocentric
    let t'9 := Gen.iso19111.projstring.extend_identified (α := α) geocentric.identified bare
    geocentric := ({ geocentric with identified := t'9 } : (Gen.iso19111.model.GeocentricCRS α))
    crs := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric)
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical) =>
    let mut spherical := spherical
    let t'12 := Gen.iso19111.projstring.extend_identified (α := α) spherical.identified bare
    spherical := ({ spherical with identified := t'12 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
    crs := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical)
  | _ =>
    pure ()
  return crs

@[nospecialize] def Gen.iso19111.projstring.projected_keys {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Array String) := Id.run do
  let mut keys := (Gen.iso19111.projstring.common_keys (α := α)) tokens
  keys := keys ++ #["to_meter", "axis", "geoc"]
  keys := keys ++ ((Gen.iso19111.projstring.height_keys (α := α)) tokens)
  keys := keys ++ ((Gen.iso19111.projstring.selector_keys (α := α)) proj tokens)
  if proj = "utm" then
    keys := keys ++ #["zone", "south"]
  else
    keys := keys ++ ((Gen.iso19111.projstring.method_keys (α := α)) proj tokens)
  return keys

@[nospecialize] def Gen.iso19111.projstring.ProjKind.read_keys {α : Type} [Num α] (self : Gen.iso19111.projstring.ProjKind) (proj : String) (tokens : (Array (String × String))) : (Array String) :=
  match self with | Gen.iso19111.projstring.ProjKind.Geographic => (Gen.iso19111.projstring.geographic_keys (α := α)) tokens | Gen.iso19111.projstring.ProjKind.Geocentric => (Gen.iso19111.projstring.common_keys (α := α)) tokens | Gen.iso19111.projstring.ProjKind.Projected _ => (Gen.iso19111.projstring.projected_keys (α := α)) proj tokens

@[nospecialize] def Gen.iso19111.projstring.has_unused_parameters {α : Type} [Num α] (proj : String) (kind : Gen.iso19111.projstring.ProjKind) (tokens : (Array (String × String))) (read : (Array String)) : Bool := Id.run do
  let mut keys_seen : (Array String) := #[]
  let mut read_seen : (Array String) := #[]
  for (key, _) in tokens do
    let key'1 := key
    if ((match key'1 with | "proj" | "title" | "inv" => true | _ => false) = true) ∨ ((keys_seen.contains key'1) = true) then
      continue
    keys_seen := keys_seen.push key'1
    if (key'1 = "no_defs") ∨ (¬ (((Gen.iso19111.projstring.recognized (α := α)) proj kind key'1 tokens) = true)) then
      continue
    let some name := read.find? (fun (name : String) => (Gen.iso19111.projstring.same_param (α := α)) key'1 name)
      | return true
    if (read_seen.contains name) = true then
      return true
    read_seen := read_seen.push name
  return false

@[nospecialize] def Gen.iso19111.projstring.keeps_proj_string {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (proj : String) (tokens : (Array (String × String))) : Bool := Id.run do
  let some kind := (Gen.iso19111.projstring.ProjKind.of (α := α)) crs proj
    | return false
  if (kind = Gen.iso19111.projstring.ProjKind.Geographic) ∧ (((Option.map (fun (v : α) => decide (¬ Num.eq v (0.0 : α))) ((Gen.iso19111.projstring.number_token (α := α)) tokens "lon_0")).getD false) = true) then
    return true
  let read := Gen.iso19111.projstring.ProjKind.read_keys (α := α) kind proj tokens
  return (Gen.iso19111.projstring.has_unused_parameters (α := α)) proj kind tokens read

@[nospecialize] def Gen.iso19111.projstring.geographic_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 => some crs'1 | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'2) => some crs'2 | _ => none

@[nospecialize] def Gen.iso19111.projstring.prime_meridian_radians_params {α : Type} [Num α] (radians : α) : (Option (String × String)) := Id.run do
  if Num.eq radians (0.0 : α) then
    return none
  match (Gen.iso19111.projstring.well_known_pm_name (α := α)) radians with
  | some name =>
    return some ("pm", name)
  | _ =>
    pure ()
  return some ("pm", (Gen.iso19111.pipeline.proj_number (α := α)) (radians / (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))))

@[nospecialize] def Gen.iso19111.projstring.prime_meridian_params {α : Type} [Num α] (meridian : (Gen.iso19111.model.PrimeMeridian α)) : (Option (String × String)) :=
  (Gen.iso19111.projstring.prime_meridian_radians_params (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) meridian))

@[nospecialize] def Gen.iso19111.projstring.spherical_omits_geoc {α : Type} [Num α] (spherical : (Gen.iso19111.model.SphericalGeodeticCRS α)) : Bool :=
  (Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.model.Ellipsoid.is_sphere (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame)) && ((Gen.iso19111.projstring.prime_meridian_params (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame)).isNone) spherical.datum).getD false

@[nospecialize] def Gen.iso19111.projstring.ellipsoid_params {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Array (String × String)) := Id.run do
  let metres := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid)
  let inverse := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid
  let flattening := if (decide (¬ Num.eq inverse (0.0 : α))) then some inverse else none
  let minor := Option.map (Gen.iso19111.model.Measure.si_value (α := α)) (Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) ellipsoid)
  match (Gen.iso19111.projstring.well_known_ellps (α := α)) metres flattening minor with
  | some name =>
    return #[("ellps", name)]
  | _ =>
    pure ()
  if (Gen.iso19111.model.Ellipsoid.is_sphere (α := α) ellipsoid) = true then
    return #[("R", (Gen.iso19111.pipeline.proj_number (α := α)) metres)]
  else
    match (flattening, Gen.iso19111.model.Ellipsoid.declared_inverse_flattening (α := α) ellipsoid) with
    | (some inverse'1, some _) =>
      return #[("a", (Gen.iso19111.pipeline.proj_number (α := α)) metres), ("rf", (Gen.iso19111.pipeline.proj_number (α := α)) inverse'1)]
    | _ =>
      match minor with
      | some minor'2 =>
        return #[("a", (Gen.iso19111.pipeline.proj_number (α := α)) metres), ("b", (Gen.iso19111.pipeline.proj_number (α := α)) minor'2)]
      | _ =>
        return #[("R", (Gen.iso19111.pipeline.proj_number (α := α)) metres)]

@[nospecialize] def Gen.iso19111.projstring.ellipsoid_of {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.Ellipsoid α)) := do
  match Gen.iso19111.model.GeographicCRS.datum' (α := α) crs with
  | some datum =>
    return (← some (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum))
  | _ =>
    pure ()
  let t'3 ← Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs
  Option.map (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α)) ((Gen.iso19111.projstring.geodetic_member (α := α)) t'3)

@[nospecialize] def Gen.iso19111.projstring.angular_unit_step {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) := do
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)
  let mut t'1 : String := default
  let t'2 ← Rs.getO axes 0
  let t'3 ← (Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) t'2))
  match t'3 with
  | "deg" =>
    t'1 := "deg"
  | "grad" =>
    t'1 := "grad"
  | _ =>
    return (← none)
  let xy_in := t'1
  match Rs.getO axes (2 : Int) with
  | some height =>
    some ("+proj=unitconvert +xy_in=" ++ xy_in ++ " +z_in=" ++ ((Gen.iso19111.projstring.linear_out_name (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) height)) ++ " +xy_out=rad +z_out=m")
  | none =>
    some ("+proj=unitconvert +xy_in=" ++ xy_in ++ " +xy_out=rad")

@[nospecialize] def Gen.iso19111.projstring.ellipsoid_proj {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : String :=
  Rs.join (((Gen.iso19111.projstring.ellipsoid_params (α := α)) ellipsoid).map (fun ((key, value) : (String × String)) => "+" ++ key ++ "=" ++ value)) " "

@[nospecialize] def Gen.iso19111.projstring.append_ellipsoid {α : Type} [Num α] (projection : String) (base : (Gen.iso19111.model.GeographicCRS α)) : String := Id.run do
  let mut projection := projection
  match Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) base with
  | some ellipsoid =>
    projection := projection.push ' '
    projection := projection ++ ((Gen.iso19111.projstring.ellipsoid_proj (α := α)) ellipsoid)
  | _ =>
    pure ()
  return projection

@[nospecialize] def Gen.iso19111.projstring.prime_meridian_proj {α : Type} [Num α] (meridian : (Gen.iso19111.model.PrimeMeridian α)) : (Option String) :=
  Option.map (fun ((key, value) : (String × String)) => "+" ++ key ++ "=" ++ value) ((Gen.iso19111.projstring.prime_meridian_params (α := α)) meridian)

@[nospecialize] def Gen.iso19111.projstring.append_meridian {α : Type} [Num α] (projection : String) (base : (Gen.iso19111.model.GeographicCRS α)) : String := Id.run do
  let mut projection := projection
  match ((Gen.iso19111.projstring.meridian_of (α := α)) base).bind (Gen.iso19111.projstring.prime_meridian_proj (α := α)) with
  | some clause =>
    projection := projection.push ' '
    projection := projection ++ clause
  | _ =>
    pure ()
  return projection

@[nospecialize] def Gen.iso19111.projstring.same_meridian_angle {α : Type} [Num α] (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) : Bool :=
  (let left'1 := (Option.map (fun (meridian : (Gen.iso19111.model.PrimeMeridian α)) => Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) meridian)) ((Gen.iso19111.projstring.meridian_of (α := α)) left)).getD (0.0 : α); let right'2 := (Option.map (fun (meridian : (Gen.iso19111.model.PrimeMeridian α)) => Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) meridian)) ((Gen.iso19111.projstring.meridian_of (α := α)) right)).getD (0.0 : α); decide ((Num.abs (left'1 - right'2)) ≤ (1.0e-9 : α)))

@[nospecialize] def Gen.iso19111.projstring.append_ellipsoid_and_meridian {α : Type} [Num α] (projection : String) (source : (Gen.iso19111.model.GeographicCRS α)) (base : (Gen.iso19111.model.GeographicCRS α)) : String := Id.run do
  let mut projection := projection
  let t'2 := Gen.iso19111.projstring.append_ellipsoid (α := α) projection base
  projection := t'2
  if ¬ (((Gen.iso19111.projstring.same_meridian_angle (α := α)) source base) = true) then
    let t'4 := Gen.iso19111.projstring.append_meridian (α := α) projection base
    projection := t'4
  return projection

@[nospecialize] def Gen.iso19111.projstring.geographic_axis_order {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option String) :=
  (Gen.iso19111.projstring.axis_order_text (α := α)) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs))

@[nospecialize] def Gen.iso19111.projstring.normalize_ob_tran {α : Type} [Num α] (text : String) : String := Id.run do
  let mut head : (Array String) := #[]
  let mut over := false
  let mut rest : (Array String) := #[]
  for token in Rs.words text do
    let t'1 := token
    match t'1 with
    | "+over" =>
      over := true
    | "+proj=ob_tran" =>
      head := head.push token
    | _ =>
      if ((Rs.startsWith token (Rs.pStr "+o_proj=")) = true) then
        head := head.push token
      else
        match t'1 with
        | _ =>
          let normalized := ((Rs.splitOnce token (Rs.pChar '=')).bind (fun ((key, value) : (String × String)) => Option.map (fun (number : α) => key ++ "=" ++ ((Gen.iso19111.pipeline.proj_number (α := α)) number)) (Rs.parseF value : Except Unit α).toOption)).getD token
          rest := rest.push normalized
  if over = true then
    head := head.push "+over"
  head := head ++ rest
  return Rs.join head " "

@[nospecialize] def Gen.iso19111.projstring.angular_z_to_radians {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0
  let t'2 ← (Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) t'1))
  match t'2 with
  | "deg" =>
    some "+proj=unitconvert +xy_in=deg +z_in=m +xy_out=rad +z_out=m"
  | "grad" =>
    some "+proj=unitconvert +xy_in=grad +z_in=m +xy_out=rad +z_out=m"
  | _ =>
    none

@[nospecialize] def Gen.iso19111.projstring.same_ellipsoid_and_meridian {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) : Bool :=
  (let major := decide ((Num.abs ((Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left))) - (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right))))) ≤ (1.0e-6 : α)); let flattening := decide ((Num.abs ((Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left)) - (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right)))) ≤ (1.0e-8 : α)); let meridian := decide ((Num.abs ((Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) left))) - (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) right))))) ≤ (1.0e-12 : α)); (major && flattening) && meridian)

@[nospecialize] def Gen.iso19111.projstring.geocentric_steps {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.GeocentricCRS α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let some geographic := (Gen.iso19111.projstring.geographic_of (α := α)) source
    | throw (Gen.iso19111.model.FactoryError.Format "the source CRS is not geographic")
  let same_datum := match (Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic, Gen.iso19111.model.GeocentricCRS.datum' (α := α) target) with | (some left, some right) => (Gen.iso19111.projstring.same_ellipsoid_and_meridian (α := α)) left right | _ => false
  if ¬ (same_datum = true) then
    throw (Gen.iso19111.model.FactoryError.Format "the geocentric datum is not the source datum")
  let mut steps : (Array String) := #[]
  match (Gen.iso19111.projstring.geographic_axis_order (α := α)) geographic with
  | some order =>
    steps := steps.push ("+proj=axisswap +order=" ++ order)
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

@[nospecialize] def Gen.iso19111.projstring.angular_to_radians {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0
  let t'2 ← (Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) t'1))
  match t'2 with
  | "deg" =>
    some "+proj=unitconvert +xy_in=deg +xy_out=rad"
  | "grad" =>
    some "+proj=unitconvert +xy_in=grad +xy_out=rad"
  | _ =>
    none

@[nospecialize] def Gen.iso19111.projstring.radians_to_angular {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Option String) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0
  let t'2 ← (Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) t'1))
  match t'2 with
  | "deg" =>
    some "+proj=unitconvert +xy_in=rad +xy_out=deg"
  | "grad" =>
    some "+proj=unitconvert +xy_in=rad +xy_out=grad"
  | _ =>
    none

@[nospecialize] def Gen.iso19111.projstring.geographic_steps {α : Type} [Num α] (source : (Gen.iso19111.model.GeographicCRS α)) (target : (Gen.iso19111.model.GeographicCRS α)) : (Array String) := Id.run do
  let mut steps : (Array String) := #[]
  match (Gen.iso19111.projstring.geographic_axis_order (α := α)) source with
  | some order =>
    steps := steps.push ("+proj=axisswap +order=" ++ order)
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

@[nospecialize] def Gen.iso19111.projstring.ob_tran_geographic_step {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) (source : (Gen.iso19111.model.GeographicCRS α)) (base : (Gen.iso19111.model.GeographicCRS α)) : (Option String) := do
  let name := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected))
  let PREFIXES : (Array String) := #["PROJ ob_tran o_proj=longlat", "PROJ ob_tran o_proj=lonlat", "PROJ ob_tran o_proj=latlong", "PROJ ob_tran o_proj=latlon"]
  if ¬ ((PREFIXES.any (fun (prefix' : String) => Rs.startsWith name (Rs.pStr prefix'))) = true) then
    return (← none)
  let t'1 ← projected.conversion.identified.extension_proj4
  let mut text := t'1
  let t'3 := Gen.iso19111.projstring.append_ellipsoid_and_meridian (α := α) text source base
  text := t'3
  some text

@[nospecialize] def Gen.iso19111.projstring.projected_unit_step {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) : (Option String) := do
  let axes := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs)
  let t'1 ← Rs.getO axes 0
  let unit := Gen.iso19111.model.Axis.unit' (α := α) t'1
  let height := Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO axes (2 : Int))
  let metric := fun (unit'2 : (Gen.iso19111.model.UnitOfMeasure α)) => (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit'2) = Gen.iso19111.model.UnitKind.Linear)) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit'2) - (1.0 : α))) ≤ (1.0e-10 : α)))
  if ((metric unit) = true) ∧ (((Option.map metric height).getD true) = true) then
    return (← none)
  let xy_out := (Gen.iso19111.projstring.linear_out_name (α := α)) unit
  match height with
  | some height'3 =>
    some ("+proj=unitconvert +xy_in=m +z_in=m +xy_out=" ++ xy_out ++ " +z_out=" ++ ((Gen.iso19111.projstring.linear_out_name (α := α)) height'3))
  | none =>
    some ("+proj=unitconvert +xy_in=m +xy_out=" ++ xy_out)

@[nospecialize] def Gen.iso19111.projstring.inverted_spherical_steps {α : Type} [Num α] (spherical : (Gen.iso19111.model.SphericalGeodeticCRS α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let axes := Gen.iso19111.model.SphericalCS.axes' (α := α) spherical.coordinate_system
  let some first := Rs.getO axes 0
    | throw (Gen.iso19111.model.FactoryError.Format "a spherical CRS has no axis")
  let mut t'1 : String := default
  match (Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) first)) with
  | some "deg" =>
    t'1 := "+proj=unitconvert +xy_in=deg +xy_out=rad"
  | some "grad" =>
    t'1 := "+proj=unitconvert +xy_in=grad +xy_out=rad"
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Format "a spherical CRS is exported only in degrees or grads")
  let to_radians := t'1
  let mut steps : (Array String) := #[]
  match (Gen.iso19111.projstring.axis_order_text (α := α)) axes with
  | some order =>
    steps := steps.push ((Gen.iso19111.projstring.source_axis_swap (α := α)) order)
  | _ =>
    pure ()
  steps := steps.push to_radians
  if ¬ (((Gen.iso19111.projstring.spherical_omits_geoc (α := α)) spherical) = true) then
    let some frame := spherical.datum
      | throw (Gen.iso19111.model.FactoryError.Format "a spherical CRS has no datum")
    let mut geoc := "+inv +proj=geoc " ++ ((Gen.iso19111.projstring.ellipsoid_proj (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame))
    match (Gen.iso19111.projstring.prime_meridian_proj (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame) with
    | some clause =>
      geoc := geoc.push ' '
      geoc := geoc ++ clause
    | _ =>
      pure ()
    steps := steps.push geoc
  return steps

@[nospecialize] def Gen.iso19111.projstring.projected_axis_order {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) : (Option String) :=
  (Gen.iso19111.projstring.axes_order (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs))

@[nospecialize] def Gen.iso19111.projstring.trailing_axis_order {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) : (Option String) :=
  (let writes_axis := (Option.map (fun (method : Gen.iso19111.parammap.MethodMap) => (Option.map (fun (aux : String) => Rs.startsWith aux (Rs.pStr "axis=")) method.proj_aux).getD false) ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected)))).toOption.bind (Gen.iso19111.parammap.method_by_code (α := α)))).getD false; if writes_axis = true then none else ((Gen.iso19111.projstring.projected_axis_order (α := α)) projected))

@[nospecialize] def Gen.iso19111.projstring.base_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.Crs.Bound bound => bound.source | other => other

@[nospecialize] def Gen.iso19111.projstring.proj_extension {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option String) := Id.run do
  let mut t'1 : (Gen.iso19111.model.Identified α) := default
  match (Gen.iso19111.projstring.base_of (α := α)) crs with
  | Gen.iso19111.model.Crs.Geographic crs'2 =>
    t'1 := crs'2.identified
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'3) =>
    t'1 := crs'3.identified
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs'4) =>
    t'1 := crs'4.identified
  | Gen.iso19111.model.Crs.Projected crs'5 =>
    t'1 := crs'5.identified
  | _ =>
    return none
  let identified := t'1
  return identified.extension_proj4

@[nospecialize] def Gen.iso19111.projstring.has_proj_extension {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : Bool :=
  ((Gen.iso19111.projstring.proj_extension (α := α)) source).isSome || ((Gen.iso19111.projstring.proj_extension (α := α)) target).isSome

@[nospecialize] def Gen.iso19111.projstring.datum_code_token {α : Type} [Num α] (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option String) := do
  match ((Gen.iso19111.projstring.epsg_code (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum)).bind (Gen.iso19111.projstring.proj_datum_name (α := α)) with
  | some token =>
    return (← some token)
  | _ =>
    pure ()
  let t'1 ← (Gen.iso19111.projstring.well_known_ellps (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum))) (if (decide (¬ Num.eq (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum)) (0.0 : α))) then some (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum)) else none) (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) (Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum)))
  let ellps := t'1
  if (Num.abs (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum)))) ≥ (1.0e-12 : α) then
    return (← none)
  Option.map (fun ((_, _, token) : (String × String × String)) => token) (#[("World Geodetic System 1984", "WGS84", "WGS84"), ("North American Datum 1927", "clrk66", "NAD27"), ("North American Datum 1983", "GRS80", "NAD83")].find? (fun ((name, shape, _) : (String × String × String)) => (decide (shape = ellps)) && ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) name)))

@[nospecialize] def Gen.iso19111.projstring.ensemble_as_datum_token {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) : (Option String) := do
  let t'1 ← Gen.iso19111.model.DatumEnsemble.as_datum (α := α) ensemble
  match t'1 with
  | Gen.iso19111.model.Datum.Geodetic frame =>
    (Gen.iso19111.projstring.datum_code_token (α := α)) frame
  | _ =>
    none

@[nospecialize] def Gen.iso19111.projstring.ensemble_code_token {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) : (Option String) :=
  ((Gen.iso19111.projstring.epsg_code (α := α)) (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble)).bind (Gen.iso19111.projstring.proj_datum_name (α := α))

@[nospecialize] def Gen.iso19111.projstring.extension_proj {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) : (Option String) := do
  let t'1 ← identified.extension_proj4
  let text := Rs.replace t'1 (Rs.pStr " +type=crs") ""
  if (!text.isEmpty) then some (text ++ " +type=crs") else none

@[nospecialize] def Gen.iso19111.projstring.datum_token {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option String) :=
  (((Gen.iso19111.model.GeographicCRS.datum' (α := α) crs).bind (Gen.iso19111.projstring.datum_code_token (α := α))).or ((Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs).bind (Gen.iso19111.projstring.ensemble_code_token (α := α)))).or ((Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs).bind (Gen.iso19111.projstring.ensemble_as_datum_token (α := α)))

@[nospecialize] def Gen.iso19111.projstring.geographic_proj {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : String := Id.run do
  match (Gen.iso19111.projstring.extension_proj (α := α)) crs.identified with
  | some text =>
    return text
  | _ =>
    pure ()
  let mut parts := #["+proj=longlat"]
  let legacy_wgs84 := (extras.legacy_crs_to_crs && (!(Gen.iso19111.projstring.ProjExtras.has_shift (α := α) extras))) && (decide (((Gen.iso19111.projstring.datum_token (α := α)) crs) = (some "WGS84")))
  let t'1 := (Gen.iso19111.projstring.ProjExtras.datum_token_of (α := α) extras ((Gen.iso19111.projstring.datum_token (α := α)) crs)).filter (fun (_ : String) => !(Gen.iso19111.projstring.ProjExtras.has_shift (α := α) extras))
  if (legacy_wgs84 = true) then
    parts := parts.push "+ellps=WGS84"
  else
    match t'1 with
    | some token =>
      parts := parts.push ("+datum=" ++ token)
    | none =>
      match (Gen.iso19111.projstring.ellipsoid_of (α := α)) crs with
      | some ellipsoid =>
        parts := parts.push ((Gen.iso19111.projstring.ellipsoid_proj (α := α)) ellipsoid)
      | _ =>
        pure ()
      match (Gen.iso19111.projstring.meridian_of (α := α)) crs with
      | some meridian =>
        match (Gen.iso19111.projstring.prime_meridian_proj (α := α)) meridian with
        | some clause =>
          parts := parts.push clause
        | _ =>
          pure ()
      | _ =>
        pure ()
    | _ =>
      return default
  match extras.towgs84 with
  | some values =>
    parts := parts.push ((Gen.iso19111.projstring.towgs84_clause (α := α)) values)
  | _ =>
    pure ()
  match extras.nadgrids with
  | some grids =>
    parts := parts.push ("+nadgrids=" ++ grids)
  | _ =>
    pure ()
  if crs.identified.over = true then
    parts := parts.push "+over"
  parts := parts.push "+no_defs"
  parts := parts.push "+type=crs"
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.projstring.crs_datum_clause {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : String := Id.run do
  match (crs, Gen.iso19111.projstring.ProjExtras.has_shift (α := α) extras) with
  | (Gen.iso19111.model.GeodeticCRS.Geographic geographic, false) =>
    match Gen.iso19111.projstring.ProjExtras.datum_token_of (α := α) extras ((Gen.iso19111.projstring.datum_token (α := α)) geographic) with
    | some token =>
      return "+datum=" ++ token
    | _ =>
      pure ()
  | _ =>
    pure ()
  let mut parts : (Array String) := #[]
  match Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) crs with
  | some ellipsoid =>
    parts := parts.push ((Gen.iso19111.projstring.ellipsoid_proj (α := α)) ellipsoid)
  | _ =>
    pure ()
  match Gen.iso19111.model.GeodeticCRS.prime_meridian (α := α) crs with
  | some meridian =>
    match (Gen.iso19111.projstring.prime_meridian_proj (α := α)) meridian with
    | some clause =>
      parts := parts.push clause
    | _ =>
      pure ()
  | _ =>
    pure ()
  match extras.towgs84 with
  | some values =>
    parts := parts.push ((Gen.iso19111.projstring.towgs84_clause (α := α)) values)
  | _ =>
    pure ()
  match extras.nadgrids with
  | some grids =>
    parts := parts.push ("+nadgrids=" ++ grids)
  | _ =>
    pure ()
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.projstring.vertical_proj {α : Type} [Num α] (crs : (Gen.iso19111.model.VerticalCRS α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : String := Id.run do
  let mut parts : (Array String) := #[]
  match extras.geoid_grid with
  | some grid =>
    parts := parts.push ("+geoidgrids=" ++ grid)
    if ¬ (extras.geoid_crs.isEmpty = true) then
      parts := parts.push ("+geoid_crs=" ++ extras.geoid_crs)
  | _ =>
    pure ()
  let unit := Gen.iso19111.model.Axis.unit' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) crs))
  parts := parts.push (match (Gen.iso19111.projstring.proj_unit_name (α := α)) unit with | some name => "+vunits=" ++ name | none => "+vto_meter=" ++ ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) (15 : Int)))
  parts := parts.push "+no_defs"
  parts := parts.push "+type=crs"
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.projstring.has_north_east_axes {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) : Bool :=
  (let part__1 := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected); if ((part__1.size = 2)) ∧ (let first := Rs.idx part__1 0; let second := Rs.idx part__1 1; (((Gen.iso19111.model.Axis.direction' (α := α) first) = "north") ∧ ((Gen.iso19111.model.Axis.direction' (α := α) second) = "east"))) then (let first := Rs.idx part__1 0; let second := Rs.idx part__1 1; true) else (match Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected) with | _ => false))

@[nospecialize] def Gen.iso19111.projstring.aux_selects {α : Type} [Num α] (method : Gen.iso19111.parammap.MethodMap) (tokens : (Array (String × String))) : Bool :=
  match method.proj_aux with | none => false | some aux => (match Rs.splitOnce aux (Rs.pChar '=') with | some (key, value) => decide (((Gen.iso19111.projstring.param_token (α := α)) tokens key) = (some value)) | none => ((Gen.iso19111.projstring.param_token (α := α)) tokens aux).isSome)

@[nospecialize] def Gen.iso19111.projstring.topocentric_crs {α : Type} [Num α] (name : String) (base : (Gen.iso19111.model.GeographicCRS α)) (conversion : (Gen.iso19111.model.Conversion α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let geocentric := Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := base.identified, datum := base.datum, ensemble := none, coordinate_system := (Gen.iso19111.model.CartesianCS.create_geocentric (α := α)) unit } : (Gen.iso19111.model.GeocentricCRS α))
  let t'1 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) #[(Gen.iso19111.model.Axis.new (α := α)) "topocentric East" "U" "east" unit, (Gen.iso19111.model.Axis.new (α := α)) "topocentric North" "V" "north" unit, (Gen.iso19111.model.Axis.new (α := α)) "topocentric Up" "W" "up" unit]
  let coordinate_system := t'1
  return (Gen.iso19111.model.ProjectedCRS.create (α := α)) name geocentric conversion coordinate_system

@[nospecialize] def Gen.iso19111.projstring.apply_projected_swap {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (step : Gen.iso19111.projstring.PipeStep) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let mut crs := crs
  let t'1 ← (Gen.iso19111.projstring.swap_order (α := α)) #[step] (some (0 : Int))
  let order := t'1
  let Gen.iso19111.model.Crs.Projected projected := crs
    | return crs
  let mut projected := projected
  let unit := (Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO projected.coordinate_system.axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  let t'3 ← (Gen.iso19111.projstring.axis_pair (α := α)) order unit Gen.iso19111.projstring.AxisKind.Projected
  let t'4 ← (Gen.iso19111.model.CartesianCS.create (α := α)) t'3
  projected := ({ projected with coordinate_system := t'4 } : (Gen.iso19111.model.ProjectedCRS α))
  crs := Gen.iso19111.model.Crs.Projected projected
  return crs

@[nospecialize] def Gen.iso19111.projstring.apply_projected_unit {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (step : Gen.iso19111.projstring.PipeStep) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let mut crs := crs
  let xy_in := (Gen.iso19111.projstring.step_value (α := α)) step "xy_in"
  let xy_out := (Gen.iso19111.projstring.step_value (α := α)) step "xy_out"
  if (xy_in ≠ "m") ∨ (xy_out.isEmpty = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "unhandled values for xy_in and/or xy_out")
  let t'1 ← (Gen.iso19111.projstring.unit_from_xy_out (α := α)) xy_out
  let unit := t'1
  let Gen.iso19111.model.Crs.Projected projected := crs
    | return crs
  let mut projected := projected
  for t'4 in Rs.rangeI 0 (Int.ofNat projected.coordinate_system.axes.size) do
    let t'7 := t'4
    if (Rs.idx projected.coordinate_system.axes t'7).unit.kind = Gen.iso19111.model.UnitKind.Linear then
      projected := ({ projected with coordinate_system := ({ projected.coordinate_system with axes := Rs.setIdx projected.coordinate_system.axes t'7 ({ (Rs.idx projected.coordinate_system.axes t'7) with unit := unit } : (Gen.iso19111.model.Axis α)) } : (Gen.iso19111.model.CartesianCS α)) } : (Gen.iso19111.model.ProjectedCRS α))
      crs := Gen.iso19111.model.Crs.Projected projected
  return crs

@[nospecialize] def Gen.iso19111.projstring.look_for_proj_well_known_ellps {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Option String) :=
  (let inverse := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid; let flattening := if (decide (¬ Num.eq inverse (0.0 : α))) then some inverse else none; let minor := Option.map (Gen.iso19111.model.Measure.si_value (α := α)) (Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) ellipsoid); (Gen.iso19111.projstring.well_known_ellps (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid)) flattening minor)

end ProjModel
