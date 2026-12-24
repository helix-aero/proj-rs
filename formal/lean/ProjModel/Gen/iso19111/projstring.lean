-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.engine
import ProjModel.Gen.errno
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.parammap
import ProjModel.Gen.projections.conversions

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.projstring

def PRIME_MERIDIANS {α : Type} [Num α] : (Array (String × α)) :=
  #[("greenwich", (0.0 : α)), ("lisbon", -(((9.0 : α) + ((7.0 : α) / (60.0 : α))) + ((54.862 : α) / (3600.0 : α)))), ("paris", ((2.0 : α) + ((20.0 : α) / (60.0 : α))) + ((14.025 : α) / (3600.0 : α))), ("bogota", -(((74.0 : α) + ((4.0 : α) / (60.0 : α))) + ((51.3 : α) / (3600.0 : α)))), ("madrid", -(((3.0 : α) + ((41.0 : α) / (60.0 : α))) + ((16.58 : α) / (3600.0 : α)))), ("rome", ((12.0 : α) + ((27.0 : α) / (60.0 : α))) + ((8.4 : α) / (3600.0 : α))),
    ("bern", ((7.0 : α) + ((26.0 : α) / (60.0 : α))) + ((22.5 : α) / (3600.0 : α))), ("jakarta", ((106.0 : α) + ((48.0 : α) / (60.0 : α))) + ((27.79 : α) / (3600.0 : α))), ("ferro", (-17.0 : α) - ((40.0 : α) / (60.0 : α))), ("brussels", ((4.0 : α) + ((22.0 : α) / (60.0 : α))) + ((4.71 : α) / (3600.0 : α))), ("stockholm", ((18.0 : α) + ((3.0 : α) / (60.0 : α))) + ((29.8 : α) / (3600.0 : α))), ("athens", ((23.0 : α) + ((42.0 : α) / (60.0 : α))) + ((58.815 : α) / (3600.0 : α))),
    ("oslo", ((10.0 : α) + ((43.0 : α) / (60.0 : α))) + ((22.5 : α) / (3600.0 : α))), ("copenhagen", ((12.0 : α) + ((34.0 : α) / (60.0 : α))) + ((40.35 : α) / (3600.0 : α)))]

def token {α : Type} [Num α] (tokens : (Array (String × String))) (key : String) : String :=
  (Option.map (fun ((_, value) : (String × String)) => value) (tokens.find? (fun ((name, _) : (String × String)) => decide (name = key)))).getD ""

inductive AxisKind where
  | Geographic
  | Projected
deriving Inhabited, Repr, DecidableEq
def AxisKind.toIdx : AxisKind → Int
  | .Geographic => 0
  | .Projected => 1

structure DatumDesc (α : Type) where
  proj_name : String
  datum_name : String
  datum_code : String
  ellipsoid_name : String
  ellipsoid_code : String
  a : α
  inverse_flattening : α
deriving Inhabited

def DATUM_DESCS {α : Type} [Num α] : (Array (Gen.iso19111.projstring.DatumDesc α)) :=
  #[({ proj_name := "GGRS87", datum_name := "Greek Geodetic Reference System 1987", datum_code := "6121", ellipsoid_name := "GRS 1980", ellipsoid_code := "7019", a := (6378137.0 : α), inverse_flattening := (298.257222101 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "potsdam", datum_name := "Deutsches Hauptdreiecksnetz", datum_code := "6314", ellipsoid_name := "Bessel 1841", ellipsoid_code := "7004", a := (6377397.155 : α), inverse_flattening := (299.1528128 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "carthage", datum_name := "Carthage", datum_code := "6223", ellipsoid_name := "Clarke 1880 (IGN)", ellipsoid_code := "7011", a := (6378249.2 : α), inverse_flattening := (293.4660213 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "hermannskogel", datum_name := "Militar-Geographische Institut", datum_code := "6312", ellipsoid_name := "Bessel 1841", ellipsoid_code := "7004", a := (6377397.155 : α), inverse_flattening := (299.1528128 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "ire65", datum_name := "TM65", datum_code := "6299", ellipsoid_name := "Airy Modified 1849", ellipsoid_code := "7002", a := (6377340.189 : α), inverse_flattening := (299.3249646 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "nzgd49", datum_name := "New Zealand Geodetic Datum 1949", datum_code := "6272", ellipsoid_name := "International 1924", ellipsoid_code := "7022", a := (6378388.0 : α), inverse_flattening := (297.0 : α) } : (Gen.iso19111.projstring.DatumDesc α)), ({ proj_name := "OSGB36", datum_name := "OSGB 1936", datum_code := "6277", ellipsoid_name := "Airy 1830", ellipsoid_code := "7001", a := (6377563.396 : α), inverse_flattening := (299.3249646 : α) } : (Gen.iso19111.projstring.DatumDesc α))]

def KNOWN_PROJ_FLAGS {α : Type} [Num α] : (Array String) :=
  #["no_defs", "wktext", "approx", "over", "czech", "guam",
    "R_A", "no_rot", "no_uoff", "no_off", "south", "geoc"]

def NON_METHOD_KEYS {α : Type} [Num α] : (Array String) :=
  #["proj", "datum", "ellps", "a", "b", "rf",
    "f", "R", "towgs84", "units", "no_defs", "type",
    "axis", "title", "to_meter", "vunits", "vto_meter", "nadgrids",
    "geoidgrids", "geoid_crs", "wktext", "approx", "pm", "geoc",
    "over"]

def PJ_LIST_NAMES {α : Type} [Num α] : (Array String) :=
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

def PROJ_BASED_SKIP {α : Type} [Num α] : (Array String) :=
  #["proj", "wktext", "no_defs", "datum", "ellps", "a",
    "b", "R", "f", "rf", "towgs84", "nadgrids",
    "geoidgrids", "units", "to_meter", "vunits", "vto_meter", "type"]

structure PipeStep where
  name : String
  inverted : Bool
  params : (Array (String × String))
deriving Inhabited, Repr, DecidableEq

structure ParsedPipeline where
  steps : (Array Gen.iso19111.projstring.PipeStep)
  global_type_crs : Bool
deriving Inhabited, Repr, DecidableEq

structure PipelineProj where
  proj : Int
  anchor : Int
  unit : (Option Int)
  unit2 : (Option Int)
  swap : (Option Int)
  swap2 : (Option Int)
deriving Inhabited, Repr, DecidableEq

structure ProjExtras (α : Type) where
  geoid_grid : (Option String)
  geoid_crs : String
  towgs84 : (Option (Array α))
  nadgrids : (Option String)
  legacy_crs_to_crs : Bool
deriving Inhabited

def ProjExtras.datum_token_of {α : Type} [Num α] (self : (Gen.iso19111.projstring.ProjExtras α)) (token : (Option String)) : (Option String) :=
  token.filter (fun (token : String) => !(self.legacy_crs_to_crs && (decide (token = "NAD83"))))

def ProjExtras.has_shift {α : Type} [Num α] (self : (Gen.iso19111.projstring.ProjExtras α)) : Bool :=
  self.towgs84.isSome || self.nadgrids.isSome

inductive ProjKind where
  | Geographic
  | Geocentric
  | Projected (proj_based : Bool)
deriving Inhabited, Repr, DecidableEq

def is_scale_key {α : Type} [Num α] (key : String) : Bool :=
  (decide (key = "k")) || (decide (key = "k_0"))

def same_param {α : Type} [Num α] (given' : String) (proj_name : String) : Bool :=
  (decide (given' = proj_name)) || (((Gen.iso19111.projstring.is_scale_key (α := α)) given') && ((Gen.iso19111.projstring.is_scale_key (α := α)) proj_name))

def param_token {α : Type} [Num α] (tokens : (Array (String × String))) (key : String) : (Option String) :=
  Option.map (fun ((_, value) : (String × String)) => value) (tokens.find? (fun ((name, _) : (String × String)) => (Gen.iso19111.projstring.same_param (α := α)) name key))

def common_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) := Id.run do
  let mut keys := #["ellps", "datum", "R", "a", "b", "rf",
    "f", "es", "e", "pm", "nadgrids", "towgs84",
    "units", "type", "geoidgrids"]
  if ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoidgrids").isSome = true then
    keys := keys.push "geoid_crs"
  return keys

def height_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) :=
  if ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoc").isSome = true then #[] else #["vunits", "vto_meter"]

def geographic_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) := Id.run do
  let mut keys := (Gen.iso19111.projstring.common_keys (α := α)) tokens
  keys := keys ++ #["axis", "geoc", "lon_0"]
  keys := keys ++ ((Gen.iso19111.projstring.height_keys (α := α)) tokens)
  return keys

def named_methods {α : Type} [Num α] (proj : String) : (Array Gen.iso19111.parammap.MethodMap) :=
  (let name := match proj with | "etmerc" | "utm" => "tmerc" | "somerc" => "omerc" | other => other; ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).filter (fun (method : Gen.iso19111.parammap.MethodMap) => decide (method.proj_name = (some name))))

def method_keys {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Array String) := Id.run do
  let methods := (Gen.iso19111.projstring.named_methods (α := α)) proj
  let mut keys := methods.flatMap (fun (method : Gen.iso19111.parammap.MethodMap) => method.params.filterMap (fun (param : Gen.iso19111.parammap.ParamMap) => param.proj_name))
  for aux in methods.filterMap (fun (method : Gen.iso19111.parammap.MethodMap) => method.proj_aux) do
    match Rs.splitOnce aux (Rs.pChar '=') with
    | .some (key, value) =>
      if ((Gen.iso19111.projstring.param_token (α := α)) tokens key) = (some value) then
        keys := keys.push key
      else
        match Rs.splitOnce aux (Rs.pChar '=') with
        | .some _ =>
          pure ()
        | .none =>
          if ((Gen.iso19111.projstring.param_token (α := α)) tokens aux).isSome = true then
            keys := keys.push aux
          else
            match Rs.splitOnce aux (Rs.pChar '=') with
            | .none =>
              pure ()
        | _ =>
          match Rs.splitOnce aux (Rs.pChar '=') with
          | .none =>
            pure ()
    | _ =>
      match Rs.splitOnce aux (Rs.pChar '=') with
      | .some _ =>
        pure ()
      | .none =>
        if ((Gen.iso19111.projstring.param_token (α := α)) tokens aux).isSome = true then
          keys := keys.push aux
        else
          match Rs.splitOnce aux (Rs.pChar '=') with
          | .none =>
            pure ()
      | _ =>
        match Rs.splitOnce aux (Rs.pChar '=') with
        | .none =>
          pure ()
  return keys

def number_token {α : Type} [Num α] (tokens : (Array (String × String))) (key : String) : (Option α) :=
  ((Gen.iso19111.projstring.param_token (α := α)) tokens key).bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)

def selector_keys {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Array String) :=
  match proj with | "tmerc" => #["approx"] | "lcc" => #["lat_0", "lat_1", "lat_2", "k"] | "aeqd" => #["guam"] | "geos" => #["sweep"] | "omerc" => #["no_rot", "no_uoff", "no_off", "lat_1", "lon_1", "lat_2",
    "lon_2", "alpha", "gamma"] | "somerc" => #["alpha", "gamma", "lonc", "lon_0", "k"] | "krovak" | "mod_krovak" => #["axis", "czech"] | "merc" => #["a", "b", "lat_ts", "k", "R_C"] | "stere" => (let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) ((Gen.iso19111.projstring.number_token (α := α)) tokens "lat_0")).getD false; if polar = true then #["lat_0", "lat_ts", "k"] else #["lat_0", "k"]) | "utm" => #["zone", "south"] | "ortho" => #["k", "alpha"] | "cea" => #["k", "lat_ts"] | _ => #[]

def projected_keys {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Array String) := Id.run do
  let mut keys := (Gen.iso19111.projstring.common_keys (α := α)) tokens
  keys := keys ++ #["to_meter", "axis", "geoc"]
  keys := keys ++ ((Gen.iso19111.projstring.height_keys (α := α)) tokens)
  keys := keys ++ ((Gen.iso19111.projstring.selector_keys (α := α)) proj tokens)
  if proj = "utm" then
    keys := keys ++ #["zone", "south"]
  else
    keys := keys ++ ((Gen.iso19111.projstring.method_keys (α := α)) proj tokens)
  return keys

def ProjKind.read_keys {α : Type} [Num α] (self : Gen.iso19111.projstring.ProjKind) (proj : String) (tokens : (Array (String × String))) : (Array String) :=
  match self with | Gen.iso19111.projstring.ProjKind.Geographic => (Gen.iso19111.projstring.geographic_keys (α := α)) tokens | Gen.iso19111.projstring.ProjKind.Geocentric => (Gen.iso19111.projstring.common_keys (α := α)) tokens | Gen.iso19111.projstring.ProjKind.Projected _ => (Gen.iso19111.projstring.projected_keys (α := α)) proj tokens

inductive Shape (α : Type) where
  | Flattened (f0 : α)
  | TwoAxis (f0 : α)
deriving Inhabited

def UNSUPPORTED_PIPELINE_CRS {α : Type} [Num α] : String :=
  "unsupported +proj=pipeline for a CRS"

def step_value {α : Type} [Num α] (step : Gen.iso19111.projstring.PipeStep) (key : String) : String :=
  (Option.map (fun ((_, value) : (String × String)) => value) (step.params.find? (fun ((name, _) : (String × String)) => decide (name = key)))).getD ""

def angular_unit {α : Type} [Num α] (steps : (Array Gen.iso19111.projstring.PipeStep)) (i_step : Int) (i_unit : (Option Int)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let .some i_unit := i_unit
    | return Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  let step := Rs.idx steps i_unit
  let mut xy_in := (Gen.iso19111.projstring.step_value (α := α)) step "xy_in"
  let mut xy_out := (Gen.iso19111.projstring.step_value (α := α)) step "xy_out"
  if step.inverted = true then
    let t'1 := xy_in
    xy_in := xy_out
    xy_out := t'1
  if i_unit < i_step then
    let t'2 := xy_in
    xy_in := xy_out
    xy_out := t'2
  if (xy_in ≠ "rad") ∨ (¬ ((match xy_out with | "rad" | "deg" | "grad" => true | _ => false) = true)) then
    throw (Gen.iso19111.model.FactoryError.Invalid "unhandled values for xy_in and/or xy_out")
  return match xy_out with | "rad" => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "radian" (1.0 : α) Gen.iso19111.model.UnitKind.Angular | "grad" => Gen.iso19111.model.UnitOfMeasure.grad (α := α) | _ => Gen.iso19111.model.UnitOfMeasure.degree (α := α)

def aux_selects {α : Type} [Num α] (method : Gen.iso19111.parammap.MethodMap) (tokens : (Array (String × String))) : Bool :=
  match method.proj_aux with | .none => false | .some aux => match Rs.splitOnce aux (Rs.pChar '=') with | .some (key, value) => decide (((Gen.iso19111.projstring.param_token (α := α)) tokens key) = (some value)) | .none => ((Gen.iso19111.projstring.param_token (α := α)) tokens aux).isSome

def axis_slot {α : Type} [Num α] (direction : String) : (Option String) :=
  match direction with | "east" => some "1" | "west" => some "-1" | "north" => some "2" | "south" => some "-2" | _ => none

def axes_order {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Option String) := do
  if (Int.ofNat axes.size) < (2 : Int) then
    return (← none)
  let first := Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int))
  let second := Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int))
  if (first = "east") ∧ (second = "north") then
    return (← none)
  if first ≠ second then
    let t'1 ← (Gen.iso19111.projstring.axis_slot (α := α)) first
    let left := t'1
    let t'2 ← (Gen.iso19111.projstring.axis_slot (α := α)) second
    let right := t'2
    return (← some (left ++ "," ++ right))
  let northing_easting := (Rs.startsWith (Rs.lower (Gen.iso19111.model.Axis.name' (α := α) (Rs.idx axes (0 : Int)))) (Rs.pStr "northing")) && (Rs.startsWith (Rs.lower (Gen.iso19111.model.Axis.name' (α := α) (Rs.idx axes (1 : Int)))) (Rs.pStr "easting"))
  if (northing_easting = true) ∧ ((first = "north") ∨ (first = "south")) then
    (some "2,1")
  else
    none

def axis_for_slot {α : Type} [Num α] (slot : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (kind : Gen.iso19111.projstring.AxisKind) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α)) := do
  let mut t'1 : (String × String × String) := default
  match (slot, kind) with
  | ("1", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Longitude", "lon", "east")
  | ("-1", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Longitude", "lon", "west")
  | ("2", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Latitude", "lat", "north")
  | ("-2", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Latitude", "lat", "south")
  | ("1", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Easting", "E", "east")
  | ("-1", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Westing", "", "west")
  | ("2", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Northing", "N", "north")
  | ("-2", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Southing", "", "south")
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid ("Unhandled order=" ++ slot))
  let (name, abbreviation, direction) := t'1
  return (Gen.iso19111.model.Axis.new (α := α)) name abbreviation direction unit

def axis_order_text {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Option String) := do
  if (Int.ofNat axes.size) < (2 : Int) then
    return (← none)
  let t'1 ← (Gen.iso19111.projstring.axis_slot (α := α)) (Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int)))
  let first := t'1
  let t'2 ← (Gen.iso19111.projstring.axis_slot (α := α)) (Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int)))
  let second := t'2
  if (first = "1") ∧ (second = "2") then
    none
  else
    some (first ++ "," ++ second)

def axis_pair {α : Type} [Num α] (order : (Option String)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (kind : Gen.iso19111.projstring.AxisKind) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Axis α))) := do
  let slots := match order with | .none => #["1", "2"] | .some order => Rs.split order (Rs.pChar ',')
  if (Int.ofNat slots.size) < (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid ("Unhandled order=" ++ (order.getD "")))
  Rs.sequence ((Rs.slice slots 0 (2 : Int)).map (fun (slot : String) => (Gen.iso19111.projstring.axis_for_slot (α := α)) slot unit kind))

def cleaned_proj_string {α : Type} [Num α] (tokens : (Array (String × String))) : String := Id.run do
  let mut parts : (Array String) := #[]
  for (key, value) in tokens do
    if (value.isEmpty = true) ∧ (¬ (((Gen.iso19111.projstring.KNOWN_PROJ_FLAGS (α := α) : (Array String)).contains key) = true)) then
      continue
    if value.isEmpty = true then
      parts := parts.push ("+" ++ key)
    else
      parts := parts.push ("+" ++ key ++ "=" ++ value)
  return Rs.join parts " "

def epsg_code {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : (Option String) :=
  Option.map (Gen.iso19111.model.Identifier.code' (α := α)) (identifiers.find? (fun (identifier : Gen.iso19111.model.Identifier) => decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = "EPSG")))

def epsg_identifier {α : Type} [Num α] (code : Int) : (String × String) :=
  if code = (0 : Int) then ("", "") else ("EPSG", toString code)

def forced_method_code {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Option Int) := Id.run do
  let present := fun (key : String) => ((Gen.iso19111.projstring.param_token (α := α)) tokens key).isSome
  let number := fun (key : String) => ((Gen.iso19111.projstring.param_token (α := α)) tokens key).bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)
  let k := number "k"
  let t'1 := proj
  if (t'1 = "lcc") ∧ (((¬ ((present "lat_2") = true)) ∧ ((present "lat_0") = true)) ∧ ((present "lat_1") = true)) then
    return some (if (match (number "lat_0"), (number "lat_1") with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true then (9801 : Int) else (1102 : Int))
  else
    if (t'1 = "lcc") ∧ (((Option.map (fun (k : α) => decide (¬ Num.eq k (1.0 : α))) k).getD false) = true) then
      return some (1051 : Int)
    else
      if t'1 = "lcc" then
        return some (9802 : Int)
      else
        if (t'1 = "omerc") ∧ ((present "no_rot") = true) then
          return none
        else
          if (t'1 = "omerc") ∧ (((present "no_uoff") = true) ∨ ((present "no_off") = true)) then
            return some (9812 : Int)
          else
            if (t'1 = "omerc") ∧ (((((present "lat_1") = true) ∧ ((present "lon_1") = true)) ∧ ((present "lat_2") = true)) ∧ ((present "lon_2") = true)) then
              return none
            else
              if t'1 = "omerc" then
                return some (9815 : Int)
              else
                if (t'1 = "merc") ∧ ((present "lat_ts") = true) then
                  return some (9805 : Int)
                else
                  if t'1 = "merc" then
                    return some (9804 : Int)
                  else
                    if t'1 = "stere" then
                      let polar := (Option.map (fun (lat : α) => decide ((Num.abs ((Num.abs lat) - (90.0 : α))) < (1.0e-10 : α))) (number "lat_0")).getD false
                      if ¬ (polar = true) then
                        return none
                      if ((present "lat_ts") = true) ∧ (((Option.map (fun (k : α) => decide ((Num.abs (k - (1.0 : α))) < (1.0e-10 : α))) k).getD true) = true) then
                        return some (9829 : Int)
                      else
                        return some (9810 : Int)
                    else
                      if (t'1 = "krovak") ∨ (t'1 = "mod_krovak") then
                        let swu := decide (((Gen.iso19111.projstring.param_token (α := α)) tokens "axis") = (some "swu"))
                        let czech := present "czech"
                        return if ((swu && (!czech)) || (czech && (!(present "axis")))) then some (if proj = "krovak" then (9819 : Int) else (1042 : Int)) else none
                      else
                        return none

def geographic_axis {α : Type} [Num α] (letter : Char) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α)) :=
  match letter with | 'n' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" unit) | 's' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "south" unit) | 'e' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" unit) | 'w' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "west" unit) | _ => .error (Gen.iso19111.model.FactoryError.Invalid ("Unhandled axis letter " ++ (String.singleton letter)))

def geographic_ob_tran {α : Type} [Num α] (method_name : String) : Bool :=
  (let PREFIXES : (Array String) := #["PROJ ob_tran o_proj=longlat", "PROJ ob_tran o_proj=lonlat", "PROJ ob_tran o_proj=latlong", "PROJ ob_tran o_proj=latlon"]; PREFIXES.any (fun (prefix' : String) => Rs.startsWith method_name (Rs.pStr prefix')))

def recognized {α : Type} [Num α] (proj : String) (kind : Gen.iso19111.projstring.ProjKind) (key : String) (tokens : (Array (String × String))) : Bool := Id.run do
  let t'1 := key
  if t'1 = "wktext" then
    return false
  else
    if t'1 = "geoid_crs" then
      return ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoidgrids").isSome
    else
      if (t'1 = "approx") ∧ ((match proj with | "tmerc" | "utm" => true | _ => false) = true) then
        return true
      else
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

def has_unused_parameters {α : Type} [Num α] (proj : String) (kind : Gen.iso19111.projstring.ProjKind) (tokens : (Array (String × String))) (read : (Array String)) : Bool := Id.run do
  let mut keys_seen : (Array String) := #[]
  let mut read_seen : (Array String) := #[]
  for (key, _) in tokens do
    let key := key
    if ((match key with | "proj" | "title" | "inv" => true | _ => false) = true) ∨ ((keys_seen.contains key) = true) then
      continue
    keys_seen := keys_seen.push key
    if (key = "no_defs") ∨ (¬ (((Gen.iso19111.projstring.recognized (α := α)) proj kind key tokens) = true)) then
      continue
    let .some name := read.find? (fun (name : String) => (Gen.iso19111.projstring.same_param (α := α)) key name)
      | return true
    if (read_seen.contains name) = true then
      return true
    read_seen := read_seen.push name
  return false

def inverse_flattening_of {α : Type} [Num α] (flattening : α) : α :=
  if Num.eq flattening (0.0 : α) then (0.0 : α) else ((1.0 : α) / flattening)

def is_degree_radian_convert {α : Type} [Num α] (step : (Array (String × String))) : Bool :=
  (((decide (((Gen.iso19111.projstring.token (α := α)) step "proj") = "unitconvert")) && (decide (((Gen.iso19111.projstring.token (α := α)) step "xy_in") = "deg"))) && (decide (((Gen.iso19111.projstring.token (α := α)) step "xy_out") = "rad"))) && (step.all (fun ((key, _) : (String × String)) => match key with | "proj" | "xy_in" | "xy_out" => true | _ => false))

def is_geographic_name {α : Type} [Num α] (name : String) : Bool :=
  match name with | "longlat" | "lonlat" | "latlong" | "latlon" => true | _ => false

def is_pj_list_name {α : Type} [Num α] (proj : String) : Bool :=
  (Gen.iso19111.projstring.PJ_LIST_NAMES (α := α) : (Array String)).contains proj

def is_south_west_swap {α : Type} [Num α] (step : (Array (String × String))) : Bool :=
  ((decide (((Gen.iso19111.projstring.token (α := α)) step "proj") = "axisswap")) && (decide (((Gen.iso19111.projstring.token (α := α)) step "order") = "-2,-1"))) && (step.all (fun ((key, _) : (String × String)) => match key with | "proj" | "order" => true | _ => false))

def proj_first {α : Type} [Num α] (tokens : (Array (String × String))) : (Array (String × String)) := Id.run do
  let mut tokens := tokens
  match (tokens.findIdx? (fun ((key, _) : (String × String)) => decide (key = "proj"))).map Int.ofNat with
  | .some position =>
    let t'1 := position
    let t'2 := Rs.idx tokens t'1
    tokens := tokens.eraseIdxIfInBounds t'1.toNat
    let proj := t'2
    tokens := Rs.slice tokens 0 (0 : Int) ++ #[proj] ++ Rs.slice tokens (0 : Int) (Int.ofNat tokens.size)
  | _ =>
    pure ()
  return tokens

def operation_body {α : Type} [Num α] (tokens : (Array (String × String))) : String := Id.run do
  let mut parts : (Array String) := #[]
  for (key, value) in (Gen.iso19111.projstring.proj_first (α := α)) tokens do
    if (key ≠ "proj") ∧ ((((Gen.iso19111.projstring.PROJ_BASED_SKIP (α := α) : (Array String)).contains key) = true) ∨ (key = "pm")) then
      continue
    if value.isEmpty = true then
      parts := parts.push ("+" ++ key)
    else
      parts := parts.push ("+" ++ key ++ "=" ++ value)
  return Rs.join parts " "

def parse_proj_number {α : Type} [Num α] (text : String) (message : String) : (Except Gen.iso19111.model.FactoryError α) :=
  Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid message) (Rs.parseF text : Except Unit α)

def pipeline {α : Type} [Num α] (steps : (Array String)) : String := Id.run do
  let t'1 := steps
  if ((t'1.size = 1)) then
    let single := Rs.idx t'1 0
    return single
  else
    pure ()
  let body := Rs.join (steps.map (fun (step : String) => "+step " ++ step)) " "
  return "+proj=pipeline " ++ body

def proj_based_method {α : Type} [Num α] (tokens : (Array (String × String))) : (String × (Array (Gen.iso19111.model.Parameter α))) := Id.run do
  let proj := (Gen.iso19111.projstring.token (α := α)) tokens "proj"
  let mut method_name := "PROJ " ++ proj
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  for (key, value) in tokens do
    if ((Gen.iso19111.projstring.PROJ_BASED_SKIP (α := α) : (Array String)).contains key) = true then
      continue
    if (value.isEmpty = true) ∧ (¬ (((Gen.iso19111.projstring.KNOWN_PROJ_FLAGS (α := α) : (Array String)).contains key) = true)) then
      continue
    if value.isEmpty = true then
      method_name := method_name.push ' '
      method_name := method_name ++ key
      continue
    if (((Option.map (fun (ch : Char) => Rs.isAlpha (Rs.cp ch)) (Rs.getO (Rs.chars value) 0)).getD false) = true) ∨ (key = "gores") then
      method_name := method_name.push ' '
      method_name := method_name ++ key
      method_name := method_name.push '='
      method_name := method_name ++ value
      continue
    let .ok number := (Rs.parseF value : Except Unit α)
      | continue
    let measure := if (match key with | "x_0" | "y_0" | "h" | "h_0" => true | _ => false) = true then ((Gen.iso19111.model.ParameterValue.length (α := α)) number) else (if (match key with | "k" | "k_0" | "north_square" | "south_square" | "n" | "m" | "q" | "path" | "lsat" | "W" | "M" => true | _ => false) = true then ((Gen.iso19111.model.ParameterValue.scale (α := α)) number) else ((Gen.iso19111.model.ParameterValue.angle (α := α)) number))
    parameters := parameters.push ((Gen.iso19111.model.Conversion.parameter (α := α)) key "" "" measure)
  return (method_name, parameters)

def proj_datum_name {α : Type} [Num α] (code : String) : (Option String) :=
  match code with | "6326" => some "WGS84" | "6267" => some "NAD27" | "6269" => some "NAD83" | _ => none

def proj_unit_name {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Option String) :=
  match Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit with | Gen.iso19111.model.UnitKind.Linear => (Gen.projections.conversions.linear_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) | Gen.iso19111.model.UnitKind.Angular => (Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) | _ => none

def projected_index {α : Type} [Num α] (first : (Option Int)) (second : (Option Int)) (anchor : Int) : (Option Int) :=
  if ((Option.map (fun (index : Int) => decide (index < anchor)) first).getD false) = true then second else first

def quote_title {α : Type} [Num α] (definition : String) : String := Id.run do
  let .some rest := Rs.stripPrefix definition (Rs.pStr "+title=")
    | return definition
  match (Rs.find rest (Rs.pChar ' '), Rs.find rest (Rs.pStr " +")) with
  | (.some space, .some plus) =>
    if (¬ ((Rs.startsWith rest (Rs.pChar '"')) = true)) ∧ (space < plus) then
      return "+title=\"" ++ (Rs.replace (Rs.sliceStr rest 0 plus) (Rs.pChar '"') "\"\"") ++ "\"" ++ (Rs.sliceStr rest plus (Rs.slen rest))
    else
      match (Rs.find rest (Rs.pChar ' '), Rs.find rest (Rs.pStr " +")) with
      | _ =>
        return definition
  | _ =>
    match (Rs.find rest (Rs.pChar ' '), Rs.find rest (Rs.pStr " +")) with
    | _ =>
      return definition

def source_axis_swap {α : Type} [Num α] (order : String) : String :=
  if (match order with | "2,1" | "1,-2" => true | _ => false) = true then ("+proj=axisswap +order=" ++ order) else ("+inv +proj=axisswap +order=" ++ order)

def step_tokens {α : Type} [Num α] (step : Gen.iso19111.projstring.PipeStep) : (Array (String × String)) := Id.run do
  let mut tokens := #[("proj", step.name)]
  tokens := tokens ++ step.params
  return tokens

def swap_order {α : Type} [Num α] (steps : (Array Gen.iso19111.projstring.PipeStep)) (index : (Option Int)) : (Except Gen.iso19111.model.FactoryError (Option String)) := do
  let .some index := index
    | return none
  let step := Rs.idx steps index
  if step.inverted = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "Unhandled +inv for +proj=axisswap")
  let order := (Gen.iso19111.projstring.step_value (α := α)) step "order"
  if (Int.ofNat (Rs.split order (Rs.pChar ',')).size) < (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid ("Unhandled order=" ++ order))
  return some order

def unit_from_xy_out {α : Type} [Num α] (xy_out : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let named := match xy_out with | "km" => some ("kilometre", (1000.0 : α)) | "m" => some ("metre", (1.0 : α)) | "ft" => some ("foot", (0.3048 : α)) | "us-ft" => some ("US survey foot", (0.304800609601219 : α)) | _ => none
  match named with
  | .some (name, factor) =>
    return (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Linear
  | _ =>
    pure ()
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "unhandled values for xy_in and/or xy_out") (Rs.parseF xy_out : Except Unit α)
  let factor := t'1
  return (Gen.iso19111.model.UnitOfMeasure.new (α := α)) xy_out factor Gen.iso19111.model.UnitKind.Linear

def well_known_pm_name {α : Type} [Num α] (radians : α) : (Option String) :=
  Option.map (fun ((name, _) : (String × α)) => name) ((Gen.iso19111.projstring.PRIME_MERIDIANS (α := α) : (Array (String × α))).find? (fun ((_, degrees) : (String × α)) => decide ((Num.abs (radians - (Rs.toRadians degrees))) < (1.0e-10 : α))))

def with_code {α : Type} [Num α] (code : Int) (name : String) (detail : String) : String :=
  (let label := ((Gen.errno.error_string (α := α)) code).getD default; if detail.isEmpty = true then ("Error " ++ (toString code) ++ " (" ++ label ++ ")") else ("Error " ++ (toString code) ++ " (" ++ label ++ "): " ++ name ++ ": " ++ detail))

end Gen.iso19111.projstring

end ProjModel
