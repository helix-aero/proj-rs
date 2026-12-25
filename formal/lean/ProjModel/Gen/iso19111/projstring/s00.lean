-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.dms
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.errno
import ProjModel.Gen.proj_words

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projstring.token {α : Type} [Num α] (tokens : (Array (String × String))) (key : String) : String :=
  (Option.map (fun ((_, value) : (String × String)) => value) (tokens.find? (fun ((name, _) : (String × String)) => decide (name = key)))).getD ""

inductive Gen.iso19111.projstring.Shape (α : Type) where
  | Flattened (f0 : α)
  | TwoAxis (f0 : α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.projstring.well_known_ellps_entry {α : Type} [Num α] (major : α) (inverse : (Option α)) (minor : (Option α)) : (Option (String × String × α × α × Bool)) :=
  (let inverse'1 := inverse.filter (fun (value : α) => decide (¬ Num.eq value (0.0 : α))); let minor'2 := minor.or (Option.map (fun (value : α) => major * ((1.0 : α) - ((1.0 : α) / value))) inverse'1); let inverse'3 := inverse'1.or (Option.map (fun (b : α) => major / (major - b)) (minor'2.filter (fun (b : α) => decide (¬ Num.eq b major)))); ((Gen.ellipsoid.PJ_ELLPS (α := α) : (Array (String × String × α × α × Bool))).find? (fun ((_, _, table_major, second, is_inverse) : (String × String × α × α × Bool)) => (Id.run do
          if (Num.abs (major - table_major)) ≥ ((1.0e-10 : α) * (Num.abs table_major)) then
            return false
          if is_inverse = true then
            return (Option.map (fun (value : α) => decide ((Num.abs (value - second)) < ((1.0e-10 : α) * (Num.abs second)))) inverse'3).getD false
          else
            return (Option.map (fun (value : α) => decide ((Num.abs (value - second)) < ((1.0e-10 : α) * (Num.abs second)))) minor'2).getD false))))

@[nospecialize] def Gen.iso19111.projstring.inverse_flattening_of {α : Type} [Num α] (flattening : α) : α :=
  if Num.eq flattening (0.0 : α) then (0.0 : α) else ((1.0 : α) / flattening)

structure Gen.iso19111.projstring.DatumDesc (α : Type) where
  proj_name : String
  datum_name : String
  datum_code : String
  ellipsoid_name : String
  ellipsoid_code : String
  a : α
  inverse_flattening : α
deriving Inhabited

@[nospecialize] def Gen.iso19111.projstring.DATUM_DESCS {α : Type} [Num α] : (Array (Gen.iso19111.projstring.DatumDesc α)) :=
  #[({ proj_name := "GGRS87", datum_name := "Greek Geodetic Reference System 1987", datum_code := "6121", ellipsoid_name := "GRS 1980", ellipsoid_code := "7019", a := (6378137.0 : α), inverse_flattening := (298.257222101 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "potsdam", datum_name := "Deutsches Hauptdreiecksnetz", datum_code := "6314", ellipsoid_name := "Bessel 1841", ellipsoid_code := "7004", a := (6377397.155 : α), inverse_flattening := (299.1528128 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "carthage", datum_name := "Carthage", datum_code := "6223", ellipsoid_name := "Clarke 1880 (IGN)", ellipsoid_code := "7011", a := (6378249.2 : α), inverse_flattening := (293.4660213 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "hermannskogel", datum_name := "Militar-Geographische Institut", datum_code := "6312", ellipsoid_name := "Bessel 1841", ellipsoid_code := "7004", a := (6377397.155 : α), inverse_flattening := (299.1528128 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "ire65", datum_name := "TM65", datum_code := "6299", ellipsoid_name := "Airy Modified 1849", ellipsoid_code := "7002", a := (6377340.189 : α), inverse_flattening := (299.3249646 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "nzgd49", datum_name := "New Zealand Geodetic Datum 1949", datum_code := "6272", ellipsoid_name := "International 1924", ellipsoid_code := "7022", a := (6378388.0 : α), inverse_flattening := (297.0 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "OSGB36", datum_name := "OSGB 1936", datum_code := "6277", ellipsoid_name := "Airy 1830", ellipsoid_code := "7001", a := (6377563.396 : α), inverse_flattening := (299.3249646 : α) } : (Gen.iso19111.projstring.DatumDesc α))]

@[nospecialize] def Gen.iso19111.projstring.PRIME_MERIDIANS {α : Type} [Num α] : (Array (String × α)) :=
  #[("greenwich", (0.0 : α)), ("lisbon", -(((9.0 : α) + ((7.0 : α) / (60.0 : α))) + ((54.862 : α) / (3600.0 : α)))), ("paris", ((2.0 : α) + ((20.0 : α) / (60.0 : α))) + ((14.025 : α) / (3600.0 : α))), ("bogota", -(((74.0 : α) + ((4.0 : α) / (60.0 : α))) + ((51.3 : α) / (3600.0 : α)))), ("madrid", -(((3.0 : α) + ((41.0 : α) / (60.0 : α))) + ((16.58 : α) / (3600.0 : α)))), ("rome", ((12.0 : α) + ((27.0 : α) / (60.0 : α))) + ((8.4 : α) / (3600.0 : α))),
    ("bern", ((7.0 : α) + ((26.0 : α) / (60.0 : α))) + ((22.5 : α) / (3600.0 : α))), ("jakarta", ((106.0 : α) + ((48.0 : α) / (60.0 : α))) + ((27.79 : α) / (3600.0 : α))), ("ferro", (-17.0 : α) - ((40.0 : α) / (60.0 : α))), ("brussels", ((4.0 : α) + ((22.0 : α) / (60.0 : α))) + ((4.71 : α) / (3600.0 : α))), ("stockholm", ((18.0 : α) + ((3.0 : α) / (60.0 : α))) + ((29.8 : α) / (3600.0 : α))), ("athens", ((23.0 : α) + ((42.0 : α) / (60.0 : α))) + ((58.815 : α) / (3600.0 : α))),
    ("oslo", ((10.0 : α) + ((43.0 : α) / (60.0 : α))) + ((22.5 : α) / (3600.0 : α))), ("copenhagen", ((12.0 : α) + ((34.0 : α) / (60.0 : α))) + ((40.35 : α) / (3600.0 : α)))]

@[nospecialize] def Gen.iso19111.projstring.angular_value {α : Type} [Num α] (text : String) : (Option α) :=
  (let (radians, read) := (Gen.dms.dmstor_with_end (α := α)) (Rs.bytes text); if ((Num.isFinite radians) && (decide (read = (Rs.slen text)))) then some (Rs.toDegrees radians) else none)

inductive Gen.iso19111.projstring.ProjKind where
  | Geographic
  | Geocentric
  | Projected (proj_based : Bool)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.projstring.KNOWN_PROJ_FLAGS {α : Type} [Num α] : (Array String) :=
  #["no_defs", "wktext", "approx", "over", "czech", "guam",
    "R_A", "no_rot", "no_uoff", "no_off", "south", "geoc"]

@[nospecialize] def Gen.iso19111.projstring.cleaned_proj_string {α : Type} [Num α] (tokens : (Array (String × String))) : String := Id.run do
  let mut parts : (Array String) := #[]
  for (key, value) in tokens do
    if (value.isEmpty = true) ∧ (¬ (((Gen.iso19111.projstring.KNOWN_PROJ_FLAGS (α := α) : (Array String)).contains key) = true)) then
      continue
    if value.isEmpty = true then
      parts := parts.push ("+" ++ key)
    else
      parts := parts.push ("+" ++ key ++ "=" ++ value)
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.projstring.is_scale_key {α : Type} [Num α] (key : String) : Bool :=
  (decide (key = "k")) || (decide (key = "k_0"))

@[nospecialize] def Gen.iso19111.projstring.same_param {α : Type} [Num α] (given' : String) (proj_name : String) : Bool :=
  (decide (given' = proj_name)) || (((Gen.iso19111.projstring.is_scale_key (α := α)) given') && ((Gen.iso19111.projstring.is_scale_key (α := α)) proj_name))

@[nospecialize] def Gen.iso19111.projstring.param_token {α : Type} [Num α] (tokens : (Array (String × String))) (key : String) : (Option String) :=
  Option.map (fun ((_, value) : (String × String)) => value) (tokens.find? (fun ((name, _) : (String × String)) => (Gen.iso19111.projstring.same_param (α := α)) name key))

@[nospecialize] def Gen.iso19111.projstring.number_token {α : Type} [Num α] (tokens : (Array (String × String))) (key : String) : (Option α) :=
  ((Gen.iso19111.projstring.param_token (α := α)) tokens key).bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)

@[nospecialize] def Gen.iso19111.projstring.selector_keys {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Array String) :=
  match proj with | "tmerc" => #["approx"] | "lcc" => #["lat_0", "lat_1", "lat_2", "k"] | "aeqd" => #["guam"] | "geos" => #["sweep"] | "omerc" => #["no_rot", "no_uoff", "no_off", "lat_1", "lon_1", "lat_2",
    "lon_2", "alpha", "gamma"] | "somerc" => #["alpha", "gamma", "lonc", "lon_0", "k"] | "krovak" | "mod_krovak" => #["axis", "czech"] | "merc" => #["a", "b", "lat_ts", "k", "R_C"] | "stere" => (let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) ((Gen.iso19111.projstring.number_token (α := α)) tokens "lat_0")).getD false; if polar = true then #["lat_0", "lat_ts", "k"] else #["lat_0", "k"]) | "utm" => #["zone", "south"] | "ortho" => #["k", "alpha"] | "cea" => #["k", "lat_ts"] | _ => #[]

@[nospecialize] def Gen.iso19111.projstring.proj_first {α : Type} [Num α] (tokens : (Array (String × String))) : (Array (String × String)) := Id.run do
  let mut tokens := tokens
  match (tokens.findIdx? (fun ((key, _) : (String × String)) => decide (key = "proj"))).map Int.ofNat with
  | some position =>
    let t'1 := position
    let t'2 := Rs.idx tokens t'1
    tokens := tokens.eraseIdxIfInBounds t'1.toNat
    let proj := t'2
    tokens := Rs.slice tokens 0 (0 : Int) ++ #[proj] ++ Rs.slice tokens (0 : Int) (Int.ofNat tokens.size)
  | _ =>
    pure ()
  return tokens

@[nospecialize] def Gen.iso19111.projstring.common_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) := Id.run do
  let mut keys := #["ellps", "datum", "R", "a", "b", "rf",
    "f", "es", "e", "pm", "nadgrids", "towgs84",
    "units", "type", "geoidgrids"]
  if ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoidgrids").isSome = true then
    keys := keys.push "geoid_crs"
  return keys

@[nospecialize] def Gen.iso19111.projstring.height_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) :=
  if ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoc").isSome = true then #[] else #["vunits", "vto_meter"]

@[nospecialize] def Gen.iso19111.projstring.geographic_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) := Id.run do
  let mut keys := (Gen.iso19111.projstring.common_keys (α := α)) tokens
  keys := keys ++ #["axis", "geoc", "lon_0"]
  keys := keys ++ ((Gen.iso19111.projstring.height_keys (α := α)) tokens)
  return keys

@[nospecialize] def Gen.iso19111.projstring.well_known_pm_name {α : Type} [Num α] (radians : α) : (Option String) :=
  Option.map (fun ((name, _) : (String × α)) => name) ((Gen.iso19111.projstring.PRIME_MERIDIANS (α := α) : (Array (String × α))).find? (fun ((_, degrees) : (String × α)) => decide ((Num.abs (radians - (Rs.toRadians degrees))) < (1.0e-10 : α))))

@[nospecialize] def Gen.iso19111.projstring.well_known_ellps {α : Type} [Num α] (major : α) (inverse : (Option α)) (minor : (Option α)) : (Option String) :=
  Option.map (fun ((id', _, _, _, _) : (String × String × α × α × Bool)) => id') ((Gen.iso19111.projstring.well_known_ellps_entry (α := α)) major inverse minor)

@[nospecialize] def Gen.iso19111.projstring.axis_slot {α : Type} [Num α] (direction : String) : (Option String) :=
  match direction with | "east" => some "1" | "west" => some "-1" | "north" => some "2" | "south" => some "-2" | _ => none

@[nospecialize] def Gen.iso19111.projstring.geographic_ob_tran {α : Type} [Num α] (method_name : String) : Bool :=
  (let PREFIXES : (Array String) := #["PROJ ob_tran o_proj=longlat", "PROJ ob_tran o_proj=lonlat", "PROJ ob_tran o_proj=latlong", "PROJ ob_tran o_proj=latlon"]; PREFIXES.any (fun (prefix' : String) => Rs.startsWith method_name (Rs.pStr prefix')))

@[nospecialize] def Gen.iso19111.projstring.source_axis_swap {α : Type} [Num α] (order : String) : String :=
  if (match order with | "2,1" | "1,-2" => true | _ => false) = true then ("+proj=axisswap +order=" ++ order) else ("+inv +proj=axisswap +order=" ++ order)

@[nospecialize] def Gen.iso19111.projstring.pipeline {α : Type} [Num α] (steps : (Array String)) : String := Id.run do
  let t'1 := steps
  let part__2 := t'1
  if ((part__2.size = 1)) then
    let single := Rs.idx part__2 0
    return single
  else
    match t'1 with
    | _ =>
      pure ()
  let body := Rs.join (steps.map (fun (step : String) => "+step " ++ step)) " "
  return "+proj=pipeline " ++ body

structure Gen.iso19111.projstring.ProjExtras (α : Type) where
  geoid_grid : (Option String)
  geoid_crs : String
  towgs84 : (Option (Array α))
  nadgrids : (Option String)
  legacy_crs_to_crs : Bool
deriving Inhabited

@[nospecialize] def Gen.iso19111.projstring.proj_datum_name {α : Type} [Num α] (code : String) : (Option String) :=
  match code with | "6326" => some "WGS84" | "6267" => some "NAD27" | "6269" => some "NAD83" | _ => none

@[nospecialize] def Gen.iso19111.projstring.ProjExtras.datum_token_of {α : Type} [Num α] (self : (Gen.iso19111.projstring.ProjExtras α)) (token : (Option String)) : (Option String) :=
  token.filter (fun (token'1 : String) => !(self.legacy_crs_to_crs && (decide (token'1 = "NAD83"))))

@[nospecialize] def Gen.iso19111.projstring.ProjExtras.has_shift {α : Type} [Num α] (self : (Gen.iso19111.projstring.ProjExtras α)) : Bool :=
  self.towgs84.isSome || self.nadgrids.isSome

@[nospecialize] def Gen.iso19111.projstring.is_degree_radian_convert {α : Type} [Num α] (step : (Array (String × String))) : Bool :=
  (((decide (((Gen.iso19111.projstring.token (α := α)) step "proj") = "unitconvert")) && (decide (((Gen.iso19111.projstring.token (α := α)) step "xy_in") = "deg"))) && (decide (((Gen.iso19111.projstring.token (α := α)) step "xy_out") = "rad"))) && (step.all (fun ((key, _) : (String × String)) => match key with | "proj" | "xy_in" | "xy_out" => true | _ => false))

@[nospecialize] def Gen.iso19111.projstring.is_south_west_swap {α : Type} [Num α] (step : (Array (String × String))) : Bool :=
  ((decide (((Gen.iso19111.projstring.token (α := α)) step "proj") = "axisswap")) && (decide (((Gen.iso19111.projstring.token (α := α)) step "order") = "-2,-1"))) && (step.all (fun ((key, _) : (String × String)) => match key with | "proj" | "order" => true | _ => false))

@[nospecialize] def Gen.iso19111.projstring.NON_METHOD_KEYS {α : Type} [Num α] : (Array String) :=
  #["proj", "datum", "ellps", "a", "b", "rf",
    "f", "R", "towgs84", "units", "no_defs", "type",
    "axis", "title", "to_meter", "vunits", "vto_meter", "nadgrids",
    "geoidgrids", "geoid_crs", "wktext", "approx", "pm", "geoc",
    "over"]

@[nospecialize] def Gen.iso19111.projstring.PROJ_BASED_SKIP {α : Type} [Num α] : (Array String) :=
  #["proj", "wktext", "no_defs", "datum", "ellps", "a",
    "b", "R", "f", "rf", "towgs84", "nadgrids",
    "geoidgrids", "units", "to_meter", "vunits", "vto_meter", "type"]

@[nospecialize] def Gen.iso19111.projstring.operation_body {α : Type} [Num α] (tokens : (Array (String × String))) : String := Id.run do
  let mut parts : (Array String) := #[]
  for (key, value) in (Gen.iso19111.projstring.proj_first (α := α)) tokens do
    if (key ≠ "proj") ∧ ((((Gen.iso19111.projstring.PROJ_BASED_SKIP (α := α) : (Array String)).contains key) = true) ∨ (key = "pm")) then
      continue
    if value.isEmpty = true then
      parts := parts.push ("+" ++ key)
    else
      parts := parts.push ("+" ++ key ++ "=" ++ value)
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.projstring.epsg_identifier {α : Type} [Num α] (code : Int) : (String × String) :=
  if code = (0 : Int) then ("", "") else ("EPSG", toString code)

@[nospecialize] def Gen.iso19111.projstring.forced_method_code {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Option Int) := Id.run do
  let present := fun (key : String) => ((Gen.iso19111.projstring.param_token (α := α)) tokens key).isSome
  let number := fun (key : String) => ((Gen.iso19111.projstring.param_token (α := α)) tokens key).bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)
  let k := number "k"
  let t'1 := proj
  match t'1 with
  | "lcc" =>
    if (((¬ ((present "lat_2") = true)) ∧ ((present "lat_0") = true)) ∧ ((present "lat_1") = true)) then
      return some (if (match (number "lat_0"), (number "lat_1") with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true then (9801 : Int) else (1102 : Int))
    else
      match t'1 with
      | "lcc" =>
        if (((Option.map (fun (k'4 : α) => decide (¬ Num.eq k'4 (1.0 : α))) k).getD false) = true) then
          return some (1051 : Int)
        else
          match t'1 with
          | "lcc" =>
            return some (9802 : Int)
          | "omerc" =>
            if ((present "no_rot") = true) then
              return none
            else
              match t'1 with
              | "omerc" =>
                if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
                  return some (9812 : Int)
                else
                  match t'1 with
                  | "omerc" =>
                    if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                      return none
                    else
                      match t'1 with
                      | "omerc" =>
                        return some (9815 : Int)
                      | "merc" =>
                        if ((present "lat_ts") = true) then
                          return some (9805 : Int)
                        else
                          match t'1 with
                          | "merc" =>
                            return some (9804 : Int)
                          | "stere" =>
                            let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                            if ¬ (polar = true) then
                              return none
                            if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'13 : α) => decide ((Num.abs (k'13 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                              return some (9829 : Int)
                            else
                              return some (9810 : Int)
                          | "krovak" | "mod_krovak" =>
                            let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                            let czech := present "czech"
                            return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                          | _ =>
                            return none
                      | _ =>
                        match t'1 with
                        | "merc" =>
                          return some (9804 : Int)
                        | "stere" =>
                          let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                          if ¬ (polar = true) then
                            return none
                          if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'18 : α) => decide ((Num.abs (k'18 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                            return some (9829 : Int)
                          else
                            return some (9810 : Int)
                        | "krovak" | "mod_krovak" =>
                          let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                          let czech := present "czech"
                          return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                        | _ =>
                          return none
                  | _ =>
                    match t'1 with
                    | "omerc" =>
                      return some (9815 : Int)
                    | "merc" =>
                      if ((present "lat_ts") = true) then
                        return some (9805 : Int)
                      else
                        match t'1 with
                        | "merc" =>
                          return some (9804 : Int)
                        | "stere" =>
                          let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                          if ¬ (polar = true) then
                            return none
                          if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'25 : α) => decide ((Num.abs (k'25 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                            return some (9829 : Int)
                          else
                            return some (9810 : Int)
                        | "krovak" | "mod_krovak" =>
                          let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                          let czech := present "czech"
                          return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                        | _ =>
                          return none
                    | _ =>
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'30 : α) => decide ((Num.abs (k'30 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
              | _ =>
                match t'1 with
                | "omerc" =>
                  if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                    return none
                  else
                    match t'1 with
                    | "omerc" =>
                      return some (9815 : Int)
                    | "merc" =>
                      if ((present "lat_ts") = true) then
                        return some (9805 : Int)
                      else
                        match t'1 with
                        | "merc" =>
                          return some (9804 : Int)
                        | "stere" =>
                          let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                          if ¬ (polar = true) then
                            return none
                          if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'38 : α) => decide ((Num.abs (k'38 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                            return some (9829 : Int)
                          else
                            return some (9810 : Int)
                        | "krovak" | "mod_krovak" =>
                          let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                          let czech := present "czech"
                          return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                        | _ =>
                          return none
                    | _ =>
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'43 : α) => decide ((Num.abs (k'43 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                | _ =>
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'50 : α) => decide ((Num.abs (k'50 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'55 : α) => decide ((Num.abs (k'55 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
          | _ =>
            match t'1 with
            | "omerc" =>
              if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
                return some (9812 : Int)
              else
                match t'1 with
                | "omerc" =>
                  if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                    return none
                  else
                    match t'1 with
                    | "omerc" =>
                      return some (9815 : Int)
                    | "merc" =>
                      if ((present "lat_ts") = true) then
                        return some (9805 : Int)
                      else
                        match t'1 with
                        | "merc" =>
                          return some (9804 : Int)
                        | "stere" =>
                          let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                          if ¬ (polar = true) then
                            return none
                          if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'64 : α) => decide ((Num.abs (k'64 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                            return some (9829 : Int)
                          else
                            return some (9810 : Int)
                        | "krovak" | "mod_krovak" =>
                          let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                          let czech := present "czech"
                          return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                        | _ =>
                          return none
                    | _ =>
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'69 : α) => decide ((Num.abs (k'69 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                | _ =>
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'76 : α) => decide ((Num.abs (k'76 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'81 : α) => decide ((Num.abs (k'81 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
            | _ =>
              match t'1 with
              | "omerc" =>
                if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                  return none
                else
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'89 : α) => decide ((Num.abs (k'89 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'94 : α) => decide ((Num.abs (k'94 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
              | _ =>
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'101 : α) => decide ((Num.abs (k'101 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'106 : α) => decide ((Num.abs (k'106 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
      | _ =>
        match t'1 with
        | "lcc" =>
          return some (9802 : Int)
        | "omerc" =>
          if ((present "no_rot") = true) then
            return none
          else
            match t'1 with
            | "omerc" =>
              if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
                return some (9812 : Int)
              else
                match t'1 with
                | "omerc" =>
                  if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                    return none
                  else
                    match t'1 with
                    | "omerc" =>
                      return some (9815 : Int)
                    | "merc" =>
                      if ((present "lat_ts") = true) then
                        return some (9805 : Int)
                      else
                        match t'1 with
                        | "merc" =>
                          return some (9804 : Int)
                        | "stere" =>
                          let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                          if ¬ (polar = true) then
                            return none
                          if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'117 : α) => decide ((Num.abs (k'117 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                            return some (9829 : Int)
                          else
                            return some (9810 : Int)
                        | "krovak" | "mod_krovak" =>
                          let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                          let czech := present "czech"
                          return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                        | _ =>
                          return none
                    | _ =>
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'122 : α) => decide ((Num.abs (k'122 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                | _ =>
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'129 : α) => decide ((Num.abs (k'129 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'134 : α) => decide ((Num.abs (k'134 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
            | _ =>
              match t'1 with
              | "omerc" =>
                if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                  return none
                else
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'142 : α) => decide ((Num.abs (k'142 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'147 : α) => decide ((Num.abs (k'147 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
              | _ =>
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'154 : α) => decide ((Num.abs (k'154 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'159 : α) => decide ((Num.abs (k'159 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
        | _ =>
          match t'1 with
          | "omerc" =>
            if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
              return some (9812 : Int)
            else
              match t'1 with
              | "omerc" =>
                if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                  return none
                else
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'168 : α) => decide ((Num.abs (k'168 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'173 : α) => decide ((Num.abs (k'173 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
              | _ =>
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'180 : α) => decide ((Num.abs (k'180 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'185 : α) => decide ((Num.abs (k'185 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
          | _ =>
            match t'1 with
            | "omerc" =>
              if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                return none
              else
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'193 : α) => decide ((Num.abs (k'193 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'198 : α) => decide ((Num.abs (k'198 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
            | _ =>
              match t'1 with
              | "omerc" =>
                return some (9815 : Int)
              | "merc" =>
                if ((present "lat_ts") = true) then
                  return some (9805 : Int)
                else
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'205 : α) => decide ((Num.abs (k'205 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
              | _ =>
                match t'1 with
                | "merc" =>
                  return some (9804 : Int)
                | "stere" =>
                  let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                  if ¬ (polar = true) then
                    return none
                  if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'210 : α) => decide ((Num.abs (k'210 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                    return some (9829 : Int)
                  else
                    return some (9810 : Int)
                | "krovak" | "mod_krovak" =>
                  let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                  let czech := present "czech"
                  return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                | _ =>
                  return none
  | _ =>
    match t'1 with
    | "lcc" =>
      if (((Option.map (fun (k'214 : α) => decide (¬ Num.eq k'214 (1.0 : α))) k).getD false) = true) then
        return some (1051 : Int)
      else
        match t'1 with
        | "lcc" =>
          return some (9802 : Int)
        | "omerc" =>
          if ((present "no_rot") = true) then
            return none
          else
            match t'1 with
            | "omerc" =>
              if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
                return some (9812 : Int)
              else
                match t'1 with
                | "omerc" =>
                  if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                    return none
                  else
                    match t'1 with
                    | "omerc" =>
                      return some (9815 : Int)
                    | "merc" =>
                      if ((present "lat_ts") = true) then
                        return some (9805 : Int)
                      else
                        match t'1 with
                        | "merc" =>
                          return some (9804 : Int)
                        | "stere" =>
                          let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                          if ¬ (polar = true) then
                            return none
                          if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'223 : α) => decide ((Num.abs (k'223 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                            return some (9829 : Int)
                          else
                            return some (9810 : Int)
                        | "krovak" | "mod_krovak" =>
                          let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                          let czech := present "czech"
                          return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                        | _ =>
                          return none
                    | _ =>
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'228 : α) => decide ((Num.abs (k'228 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                | _ =>
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'235 : α) => decide ((Num.abs (k'235 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'240 : α) => decide ((Num.abs (k'240 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
            | _ =>
              match t'1 with
              | "omerc" =>
                if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                  return none
                else
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'248 : α) => decide ((Num.abs (k'248 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'253 : α) => decide ((Num.abs (k'253 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
              | _ =>
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'260 : α) => decide ((Num.abs (k'260 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'265 : α) => decide ((Num.abs (k'265 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
        | _ =>
          match t'1 with
          | "omerc" =>
            if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
              return some (9812 : Int)
            else
              match t'1 with
              | "omerc" =>
                if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                  return none
                else
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'274 : α) => decide ((Num.abs (k'274 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'279 : α) => decide ((Num.abs (k'279 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
              | _ =>
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'286 : α) => decide ((Num.abs (k'286 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'291 : α) => decide ((Num.abs (k'291 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
          | _ =>
            match t'1 with
            | "omerc" =>
              if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                return none
              else
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'299 : α) => decide ((Num.abs (k'299 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'304 : α) => decide ((Num.abs (k'304 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
            | _ =>
              match t'1 with
              | "omerc" =>
                return some (9815 : Int)
              | "merc" =>
                if ((present "lat_ts") = true) then
                  return some (9805 : Int)
                else
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'311 : α) => decide ((Num.abs (k'311 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
              | _ =>
                match t'1 with
                | "merc" =>
                  return some (9804 : Int)
                | "stere" =>
                  let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                  if ¬ (polar = true) then
                    return none
                  if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'316 : α) => decide ((Num.abs (k'316 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                    return some (9829 : Int)
                  else
                    return some (9810 : Int)
                | "krovak" | "mod_krovak" =>
                  let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                  let czech := present "czech"
                  return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                | _ =>
                  return none
    | _ =>
      match t'1 with
      | "lcc" =>
        return some (9802 : Int)
      | "omerc" =>
        if ((present "no_rot") = true) then
          return none
        else
          match t'1 with
          | "omerc" =>
            if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
              return some (9812 : Int)
            else
              match t'1 with
              | "omerc" =>
                if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                  return none
                else
                  match t'1 with
                  | "omerc" =>
                    return some (9815 : Int)
                  | "merc" =>
                    if ((present "lat_ts") = true) then
                      return some (9805 : Int)
                    else
                      match t'1 with
                      | "merc" =>
                        return some (9804 : Int)
                      | "stere" =>
                        let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                        if ¬ (polar = true) then
                          return none
                        if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'327 : α) => decide ((Num.abs (k'327 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                          return some (9829 : Int)
                        else
                          return some (9810 : Int)
                      | "krovak" | "mod_krovak" =>
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      | _ =>
                        return none
                  | _ =>
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'332 : α) => decide ((Num.abs (k'332 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
              | _ =>
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'339 : α) => decide ((Num.abs (k'339 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'344 : α) => decide ((Num.abs (k'344 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
          | _ =>
            match t'1 with
            | "omerc" =>
              if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                return none
              else
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'352 : α) => decide ((Num.abs (k'352 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'357 : α) => decide ((Num.abs (k'357 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
            | _ =>
              match t'1 with
              | "omerc" =>
                return some (9815 : Int)
              | "merc" =>
                if ((present "lat_ts") = true) then
                  return some (9805 : Int)
                else
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'364 : α) => decide ((Num.abs (k'364 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
              | _ =>
                match t'1 with
                | "merc" =>
                  return some (9804 : Int)
                | "stere" =>
                  let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                  if ¬ (polar = true) then
                    return none
                  if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'369 : α) => decide ((Num.abs (k'369 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                    return some (9829 : Int)
                  else
                    return some (9810 : Int)
                | "krovak" | "mod_krovak" =>
                  let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                  let czech := present "czech"
                  return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                | _ =>
                  return none
      | _ =>
        match t'1 with
        | "omerc" =>
          if (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
            return some (9812 : Int)
          else
            match t'1 with
            | "omerc" =>
              if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
                return none
              else
                match t'1 with
                | "omerc" =>
                  return some (9815 : Int)
                | "merc" =>
                  if ((present "lat_ts") = true) then
                    return some (9805 : Int)
                  else
                    match t'1 with
                    | "merc" =>
                      return some (9804 : Int)
                    | "stere" =>
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'378 : α) => decide ((Num.abs (k'378 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    | "krovak" | "mod_krovak" =>
                      let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                      let czech := present "czech"
                      return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                    | _ =>
                      return none
                | _ =>
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'383 : α) => decide ((Num.abs (k'383 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
            | _ =>
              match t'1 with
              | "omerc" =>
                return some (9815 : Int)
              | "merc" =>
                if ((present "lat_ts") = true) then
                  return some (9805 : Int)
                else
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'390 : α) => decide ((Num.abs (k'390 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
              | _ =>
                match t'1 with
                | "merc" =>
                  return some (9804 : Int)
                | "stere" =>
                  let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                  if ¬ (polar = true) then
                    return none
                  if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'395 : α) => decide ((Num.abs (k'395 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                    return some (9829 : Int)
                  else
                    return some (9810 : Int)
                | "krovak" | "mod_krovak" =>
                  let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                  let czech := present "czech"
                  return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                | _ =>
                  return none
        | _ =>
          match t'1 with
          | "omerc" =>
            if (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
              return none
            else
              match t'1 with
              | "omerc" =>
                return some (9815 : Int)
              | "merc" =>
                if ((present "lat_ts") = true) then
                  return some (9805 : Int)
                else
                  match t'1 with
                  | "merc" =>
                    return some (9804 : Int)
                  | "stere" =>
                    let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                    if ¬ (polar = true) then
                      return none
                    if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'403 : α) => decide ((Num.abs (k'403 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                      return some (9829 : Int)
                    else
                      return some (9810 : Int)
                  | "krovak" | "mod_krovak" =>
                    let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                    let czech := present "czech"
                    return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                  | _ =>
                    return none
              | _ =>
                match t'1 with
                | "merc" =>
                  return some (9804 : Int)
                | "stere" =>
                  let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                  if ¬ (polar = true) then
                    return none
                  if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'408 : α) => decide ((Num.abs (k'408 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                    return some (9829 : Int)
                  else
                    return some (9810 : Int)
                | "krovak" | "mod_krovak" =>
                  let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                  let czech := present "czech"
                  return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                | _ =>
                  return none
          | _ =>
            match t'1 with
            | "omerc" =>
              return some (9815 : Int)
            | "merc" =>
              if ((present "lat_ts") = true) then
                return some (9805 : Int)
              else
                match t'1 with
                | "merc" =>
                  return some (9804 : Int)
                | "stere" =>
                  let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                  if ¬ (polar = true) then
                    return none
                  if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'415 : α) => decide ((Num.abs (k'415 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                    return some (9829 : Int)
                  else
                    return some (9810 : Int)
                | "krovak" | "mod_krovak" =>
                  let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                  let czech := present "czech"
                  return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                | _ =>
                  return none
            | _ =>
              match t'1 with
              | "merc" =>
                return some (9804 : Int)
              | "stere" =>
                let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                if ¬ (polar = true) then
                  return none
                if ((present "lat_ts") = true) ∧ (((Option.map (fun (k'420 : α) => decide ((Num.abs (k'420 - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                  return some (9829 : Int)
                else
                  return some (9810 : Int)
              | "krovak" | "mod_krovak" =>
                let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                let czech := present "czech"
                return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
              | _ =>
                return none

@[nospecialize] def Gen.iso19111.projstring.PJ_LIST_NAMES {α : Type} [Num α] : (Array String) :=
  #["adams_hemi", "adams_ws1", "adams_ws2", "aea", "aeqd", "affine",
    "airy", "aitoff", "alsk", "apian", "august", "axisswap",
    "bacon", "bertin1953", "bipc", "boggs", "bonne", "calcofi",
    "cart", "cass", "cc", "ccon", "cea", "chamb",
    "collg", "col_urban", "comill", "crast", "defmodel", "deformation",
    "denoy", "dsea", "airocean", "eck1", "eck2", "eck3",
    "eck4", "eck5", "eck6", "eqearth", "eqc", "eqdc",
    "euler", "etmerc", "fahey", "fouc", "fouc_s", "gall",
    "geoc", "geocent", "geogoffset", "geos", "gins8", "gn_sinu",
    "gnom", "goode", "gridshift", "gs48", "gs50", "guyou",
    "hammer", "hatano", "healpix", "rhealpix", "helmert", "hgridshift",
    "horner", "hourglass", "igh", "igh_o", "imoll", "imoll_o",
    "imw_p", "interrupted", "isea", "ivea", "kav5", "kav7",
    "krovak", "labrd", "laea", "lagrng", "larr", "lask",
    "lonlat", "latlon", "latlong", "longlat", "lcc", "lcca",
    "leac", "lee_os", "loxim", "lsat", "mbt_s", "mbt_fps",
    "mbtfpp", "mbtfpq", "mbtfps", "merc", "mil_os", "mill",
    "misrsom", "mod_krovak", "moll", "molobadekas", "molodensky", "murd1",
    "murd2", "murd3", "natearth", "natearth2", "nell", "nell_h",
    "nicol", "nsper", "nzmg", "noop", "ob_tran", "ocea",
    "oea", "omerc", "ortel", "ortho", "pconic", "patterson",
    "peirce_q", "pipeline", "poly", "pop", "push", "putp1",
    "putp2", "putp3", "putp3p", "putp4p", "putp5", "putp5p",
    "putp6", "putp6p", "qua_aut", "qsc", "robin", "rouss",
    "rpoly", "s2", "sch", "set", "sinu", "som",
    "somerc", "spilhaus", "stere", "sterea", "gstmerc", "tcc",
    "tcea", "times", "tinshift", "tissot", "tmerc", "tmerczoned",
    "tobmerc", "topocentric", "tpeqd", "tpers", "tsea", "unitconvert",
    "ups", "urm5", "urmfps", "utm", "vandg", "vandg2",
    "vandg3", "vandg4", "vertoffset", "vitk1", "vgridshift", "wag1",
    "wag2", "wag3", "wag4", "wag5", "wag6", "wag7",
    "webmerc", "weren", "wink1", "wink2", "wintri", "xyzgridshift"]

@[nospecialize] def Gen.iso19111.projstring.is_pj_list_name {α : Type} [Num α] (proj : String) : Bool :=
  (Gen.iso19111.projstring.PJ_LIST_NAMES (α := α) : (Array String)).contains proj

structure Gen.iso19111.projstring.PipelineProj where
  proj : Int
  anchor : Int
  unit : (Option Int)
  unit2 : (Option Int)
  swap : (Option Int)
  swap2 : (Option Int)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.projstring.UNSUPPORTED_PIPELINE_CRS {α : Type} [Num α] : String :=
  "unsupported +proj=pipeline for a CRS"

structure Gen.iso19111.projstring.PipeStep where
  name : String
  inverted : Bool
  params : (Array (String × String))
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.projstring.step_tokens {α : Type} [Num α] (step : Gen.iso19111.projstring.PipeStep) : (Array (String × String)) := Id.run do
  let mut tokens := #[("proj", step.name)]
  tokens := tokens ++ step.params
  return tokens

@[nospecialize] def Gen.iso19111.projstring.step_value {α : Type} [Num α] (step : Gen.iso19111.projstring.PipeStep) (key : String) : String :=
  (Option.map (fun ((_, value) : (String × String)) => value) (step.params.find? (fun ((name, _) : (String × String)) => decide (name = key)))).getD ""

inductive Gen.iso19111.projstring.AxisKind where
  | Geographic
  | Projected
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.projstring.AxisKind.toIdx : Gen.iso19111.projstring.AxisKind → Int
  | .Geographic => 0
  | .Projected => 1

@[nospecialize] def Gen.iso19111.projstring.is_geographic_name {α : Type} [Num α] (name : String) : Bool :=
  match name with | "longlat" | "lonlat" | "latlong" | "latlon" => true | _ => false

structure Gen.iso19111.projstring.ParsedPipeline where
  steps : (Array Gen.iso19111.projstring.PipeStep)
  global_type_crs : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.projstring.parse_pipeline {α : Type} [Num α] (definition : String) : (Option Gen.iso19111.projstring.ParsedPipeline) := Id.run do
  let words_owned := ((Gen.proj_words.split (α := α)) definition).map (Gen.proj_words.unquote (α := α))
  let words := words_owned.map (fun (word : String) => (Rs.stripPrefix word (Rs.pChar '+')).getD word)
  if ¬ ((words.contains "proj=pipeline") = true) then
    return none
  let mut steps : (Array Gen.iso19111.projstring.PipeStep) := #[]
  let mut global_type_crs := false
  let mut seen_step := false
  for word in words do
    if word = "proj=pipeline" then
      continue
    if word = "step" then
      steps := steps.push ({ name := "", inverted := false, params := #[] } : Gen.iso19111.projstring.PipeStep)
      seen_step := true
      continue
    if word = "inv" then
      let t'2 := Int.ofNat steps.size - 1
      if 0 ≤ t'2 ∧ t'2 < Int.ofNat steps.size then
        let t'5 := t'2
        steps := Rs.setIdx steps t'5 ({ (Rs.idx steps t'5) with inverted := true } : Gen.iso19111.projstring.PipeStep)
      continue
    match Rs.stripPrefix word (Rs.pStr "proj=") with
    | some name =>
      let t'7 := Int.ofNat steps.size - 1
      if 0 ≤ t'7 ∧ t'7 < Int.ofNat steps.size then
        let t'10 := t'7
        if (Rs.idx steps t'10).name.isEmpty = true then
          steps := Rs.setIdx steps t'10 ({ (Rs.idx steps t'10) with name := name } : Gen.iso19111.projstring.PipeStep)
          continue
    | _ =>
      pure ()
    let (key, value) := (Rs.splitOnce word (Rs.pChar '=')).getD (word, "")
    if ¬ (seen_step = true) then
      if (key = "type") ∧ (value = "crs") then
        global_type_crs := true
      continue
    let t'12 := Int.ofNat steps.size - 1
    if 0 ≤ t'12 ∧ t'12 < Int.ofNat steps.size then
      let t'15 := t'12
      steps := Rs.setIdx steps t'15 ({ (Rs.idx steps t'15) with params := (Rs.idx steps t'15).params.push (key, value) } : Gen.iso19111.projstring.PipeStep)
  return some ({ steps := steps, global_type_crs := global_type_crs } : Gen.iso19111.projstring.ParsedPipeline)

@[nospecialize] def Gen.iso19111.projstring.projected_index {α : Type} [Num α] (first : (Option Int)) (second : (Option Int)) (anchor : Int) : (Option Int) :=
  if ((Option.map (fun (index : Int) => decide (index < anchor)) first).getD false) = true then second else first

@[nospecialize] def Gen.iso19111.projstring.quote_title {α : Type} [Num α] (definition : String) : String := Id.run do
  let some rest := Rs.stripPrefix definition (Rs.pStr "+title=")
    | return definition
  let t'1 := (Rs.find rest (Rs.pChar ' '), Rs.find rest (Rs.pStr " +"))
  match t'1 with
  | (some space, some plus) =>
    if ((¬ ((Rs.startsWith rest (Rs.pChar '"')) = true)) ∧ (space < plus)) then
      return "+title=\"" ++ (Rs.replace (Rs.sliceStr rest 0 plus) (Rs.pChar '"') "\"\"") ++ "\"" ++ (Rs.sliceStr rest plus (Rs.slen rest))
    else
      match t'1 with
      | _ =>
        return definition
  | _ =>
    match t'1 with
    | _ =>
      return definition

@[nospecialize] def Gen.iso19111.projstring.proj_tokens {α : Type} [Num α] (definition : String) : (Array (String × String)) :=
  ((Gen.proj_words.words (α := α)) ((Gen.iso19111.projstring.quote_title (α := α)) (Rs.trim definition))).map (fun (word : String) => match Rs.splitOnce word (Rs.pChar '=') with | some (key, value) => (key, value) | none => (word, ""))

@[nospecialize] def Gen.iso19111.projstring.with_code {α : Type} [Num α] (code : Int) (name : String) (detail : String) : String :=
  (let label := ((Gen.errno.error_string (α := α)) code).getD default; if detail.isEmpty = true then ("Error " ++ (toString code) ++ " (" ++ label ++ ")") else ("Error " ++ (toString code) ++ " (" ++ label ++ "): " ++ name ++ ": " ++ detail))

end ProjModel
