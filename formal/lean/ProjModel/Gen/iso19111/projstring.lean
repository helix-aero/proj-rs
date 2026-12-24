-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.errno
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.parammap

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

inductive Shape (α : Type) where
  | Flattened (f0 : α)
  | TwoAxis (f0 : α)
deriving Inhabited

def UNSUPPORTED_PIPELINE_CRS {α : Type} [Num α] : String :=
  "unsupported +proj=pipeline for a CRS"

def axis_slot {α : Type} [Num α] (direction : String) : (Option String) :=
  match direction with | "east" => some "1" | "west" => some "-1" | "north" => some "2" | "south" => some "-2" | _ => none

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
    (some "{first},{second}")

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

def epsg_code {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : (Option String) :=
  Option.map (Gen.iso19111.model.Identifier.code' (α := α)) (identifiers.find? (fun (identifier : Gen.iso19111.model.Identifier) => decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = "EPSG")))

def height_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) :=
  if ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoc").isSome = true then #[] else #["vunits", "vto_meter"]

def geographic_keys {α : Type} [Num α] (tokens : (Array (String × String))) : (Array String) := Id.run do
  let mut keys := (Gen.iso19111.projstring.common_keys (α := α)) tokens
  keys := keys ++ #["axis", "geoc", "lon_0"]
  keys := keys ++ ((Gen.iso19111.projstring.height_keys (α := α)) tokens)
  return keys

def geographic_ob_tran {α : Type} [Num α] (method_name : String) : Bool :=
  (let PREFIXES : (Array String) := #["PROJ ob_tran o_proj=longlat", "PROJ ob_tran o_proj=lonlat", "PROJ ob_tran o_proj=latlong", "PROJ ob_tran o_proj=latlon"]; PREFIXES.any (fun (prefix' : String) => method_name.startsWith prefix'))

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

def named_methods {α : Type} [Num α] (proj : String) : (Array Gen.iso19111.parammap.MethodMap) :=
  (let name := match proj with | "etmerc" | "utm" => "tmerc" | "somerc" => "omerc" | other => other; ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).filter (fun (method : Gen.iso19111.parammap.MethodMap) => decide (method.proj_name = (some name))))

def proj_datum_name {α : Type} [Num α] (code : String) : (Option String) :=
  match code with | "6326" => some "WGS84" | "6267" => some "NAD27" | "6269" => some "NAD83" | _ => none

def projected_index {α : Type} [Num α] (first : (Option Int)) (second : (Option Int)) (anchor : Int) : (Option Int) :=
  if ((Option.map (fun (index : Int) => decide (index < anchor)) first).getD false) = true then second else first

def source_axis_swap {α : Type} [Num α] (order : String) : String :=
  if (match order with | "2,1" | "1,-2" => true | _ => false) = true then "+proj=axisswap +order={order}" else "+inv +proj=axisswap +order={order}"

def step_tokens {α : Type} [Num α] (step : Gen.iso19111.projstring.PipeStep) : (Array (String × String)) := Id.run do
  let mut tokens := #[("proj", step.name)]
  tokens := tokens ++ step.params
  return tokens

def step_value {α : Type} [Num α] (step : Gen.iso19111.projstring.PipeStep) (key : String) : String :=
  (Option.map (fun ((_, value) : (String × String)) => value) (step.params.find? (fun ((name, _) : (String × String)) => decide (name = key)))).getD ""

def well_known_pm_name {α : Type} [Num α] (radians : α) : (Option String) :=
  Option.map (fun ((name, _) : (String × α)) => name) ((Gen.iso19111.projstring.PRIME_MERIDIANS (α := α) : (Array (String × α))).find? (fun ((_, degrees) : (String × α)) => decide ((Num.abs (radians - (Rs.toRadians degrees))) < (1.0e-10 : α))))

def with_code {α : Type} [Num α] (code : Int) (name : String) (detail : String) : String :=
  (let label := ((Gen.errno.error_string (α := α)) code).getD default; (if (detail.isEmpty) = true then "Error {code} ({label})" else "Error {code} ({label}): {name}: {detail}"))

end Gen.iso19111.projstring

end ProjModel
