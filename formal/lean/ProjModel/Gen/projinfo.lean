-- Written by formal/extract from src/projinfo.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.iso19111.pipeline
import ProjModel.Gen.iso19111.wkt

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projinfo.Dialect where
  | Proj
  | Wkt2_2015
  | Wkt2_2019
  | Wkt1Gdal
  | Wkt1Esri
  | ProjJson
  | Sql
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.Dialect.toIdx : Gen.projinfo.Dialect → Int
  | .Proj => 0
  | .Wkt2_2015 => 1
  | .Wkt2_2019 => 2
  | .Wkt1Gdal => 3
  | .Wkt1Esri => 4
  | .ProjJson => 5
  | .Sql => 6

inductive Gen.projinfo.Failure where
  | Usage (f0 : String)
  | Plain (f0 : String)
deriving Inhabited, Repr, DecidableEq

def Gen.projinfo.INPUT {α : Type} [Num α] : String :=
  "input string"

inductive Gen.projinfo.LogLevel where
  | Info
  | Warn
  | Err
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.LogLevel.toIdx : Gen.projinfo.LogLevel → Int
  | .Info => 0
  | .Warn => 1
  | .Err => 2

def Gen.projinfo.OTHER_NAME_TYPES {α : Type} [Num α] : (Array Gen.iso19111.factory.ObjectType) :=
  #[Gen.iso19111.factory.ObjectType.Ellipsoid, Gen.iso19111.factory.ObjectType.Datum, Gen.iso19111.factory.ObjectType.DatumEnsemble, Gen.iso19111.factory.ObjectType.CoordinateOperation]

inductive Gen.projinfo.ObjectKind where
  | Crs
  | Operation
  | Ellipsoid
  | Datum
  | Ensemble
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.ObjectKind.toIdx : Gen.projinfo.ObjectKind → Int
  | .Crs => 0
  | .Operation => 1
  | .Ellipsoid => 2
  | .Datum => 3
  | .Ensemble => 4

inductive Gen.projinfo.SpatialTest where
  | Contains
  | Intersects
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.SpatialTest.toIdx : Gen.projinfo.SpatialTest → Int
  | .Contains => 0
  | .Intersects => 1

structure Gen.projinfo.Options (α : Type) where
  help : Bool
  version : Bool
  quiet : Bool
  single_line : Bool
  summary : Bool
  searchpaths : Bool
  remote_data : Bool
  dump_db_structure : Bool
  format_given : Bool
  dialects : (Array Gen.projinfo.Dialect)
  code : (Option String)
  source : (Option String)
  target : (Option String)
  positional : Int
  kind : (Option Gen.projinfo.ObjectKind)
  list_crs : (Option String)
  authorities : (Array String)
  area : (Option String)
  bbox : (Option String)
  spatial_test : (Option Gen.projinfo.SpatialTest)
  crs_extent_use : (Option Gen.iso19111.factory.CrsExtentUse)
  grid_check : (Option Gen.iso19111.factory.GridAvailabilityUse)
  accuracy : (Option α)
  source_epoch : (Option α)
  target_epoch : (Option α)
  hide_ballpark : Bool
  alternative_grid_names : Gen.iso19111.factory.AlternativeGridNames
  promote_3d : Bool
  normalize_axis_order : Bool
  output_id : (Option (String × String))
  all : Bool
deriving Inhabited

def Gen.projinfo.classify_dialect {α : Type} [Num α] (text : String) : (Except String (Option Gen.projinfo.Dialect)) := do
  let folded := Rs.lower (Rs.trim text)
  let UNSUPPORTED : (Array String) := #["wkt_all", "wkt-all", "wkt2_2015_simplified", "wkt2-2015_simplified", "wkt2:2015_simplified", "wkt2_2019_simplified",
    "wkt2-2019_simplified", "wkt2:2019_simplified", "wkt2_2018_simplified", "wkt2-2018_simplified", "wkt2:2018_simplified"]
  if (UNSUPPORTED.contains folded) = true then
    throw ("cannot write dialect " ++ text)
  let mut t'1 : (Option Gen.projinfo.Dialect) := default
  match folded with
  | "default" =>
    t'1 := none
  | "all" =>
    t'1 := none
  | "proj" =>
    t'1 := some Gen.projinfo.Dialect.Proj
  | "wkt2_2015" | "wkt2-2015" | "wkt2:2015" =>
    t'1 := some Gen.projinfo.Dialect.Wkt2_2015
  | "wkt2_2019" | "wkt2-2019" | "wkt2:2019" | "wkt2_2018" | "wkt2-2018" | "wkt2:2018" =>
    t'1 := some Gen.projinfo.Dialect.Wkt2_2019
  | "wkt1_gdal" | "wkt1-gdal" | "wkt1:gdal" =>
    t'1 := some Gen.projinfo.Dialect.Wkt1Gdal
  | "wkt1_esri" | "wkt1-esri" | "wkt1:esri" =>
    t'1 := some Gen.projinfo.Dialect.Wkt1Esri
  | "projjson" =>
    t'1 := some Gen.projinfo.Dialect.ProjJson
  | "sql" =>
    t'1 := some Gen.projinfo.Dialect.Sql
  | _ =>
    throw ("unrecognized value for option -o: " ++ text)
  return t'1

def Gen.projinfo.classify_kind {α : Type} [Num α] (text : String) : (Except String Gen.projinfo.ObjectKind) := do
  let mut t'1 : Gen.projinfo.ObjectKind := default
  match Rs.lower text with
  | "crs" | "srs" =>
    t'1 := Gen.projinfo.ObjectKind.Crs
  | "operation" =>
    t'1 := Gen.projinfo.ObjectKind.Operation
  | "ellipsoid" =>
    t'1 := Gen.projinfo.ObjectKind.Ellipsoid
  | "datum" =>
    t'1 := Gen.projinfo.ObjectKind.Datum
  | "ensemble" =>
    t'1 := Gen.projinfo.ObjectKind.Ensemble
  | _ =>
    throw ("Unrecognized value for option -k: " ++ text)
  return t'1

def Gen.projinfo.Options.parse {α : Type} [Num α] (args : (Array String)) : (Except String (Gen.projinfo.Options α)) := do
  let mut help := false
  let mut version := false
  let mut quiet := false
  let mut proj := false
  let mut wkt2015 := false
  let mut wkt := false
  let mut wkt1 := false
  let mut wkt1_esri := false
  let mut json := false
  let mut saw_format := false
  let mut code := none
  let mut source := none
  let mut target := none
  let mut single_line := false
  let mut summary := false
  let mut searchpaths := false
  let mut remote_data := false
  let mut dump_db_structure := false
  let mut kind := none
  let mut list_crs := none
  let mut authorities := #[]
  let mut area := none
  let mut bbox := none
  let mut spatial_test := none
  let mut crs_extent_use := none
  let mut grid_check := none
  let mut accuracy := none
  let mut source_epoch := none
  let mut target_epoch := none
  let mut hide_ballpark := false
  let mut alternative_grid_names := Gen.iso19111.factory.AlternativeGridNames.Proj
  let mut promote_3d := false
  let mut normalize_axis_order := false
  let mut output_id := none
  let mut all := false
  let mut sql := false
  let mut positionals : (Array String) := #[]
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat args.size)) then break
    let arg := Rs.idx args index
    if ((arg = "-h") ∨ (arg = "--help")) ∨ (arg = "-?") then
      help := true
    else
      if arg = "--version" then
        version := true
      else
        if (arg = "-q") ∨ (arg = "--quiet") then
          quiet := true
        else
          if arg = "--single-line" then
            single_line := true
          else
            if arg = "--summary" then
              summary := true
            else
              if arg = "--hide-ballpark" then
                hide_ballpark := true
              else
                if arg = "--no-proj-grid-alternatives" then
                  alternative_grid_names := Gen.iso19111.factory.AlternativeGridNames.Official
                else
                  if arg = "--3d" then
                    promote_3d := true
                  else
                    if arg = "--grid-check" then
                      index := index + (1 : Int)
                      let t'1 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                      let value := t'1
                      let mut t'2 : Gen.iso19111.factory.GridAvailabilityUse := default
                      match Rs.lower value with
                      | "none" =>
                        t'2 := Gen.iso19111.factory.GridAvailabilityUse.IgnoreGridAvailability
                      | "discard_missing" =>
                        t'2 := Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing
                      | "sort" =>
                        t'2 := Gen.iso19111.factory.GridAvailabilityUse.UseForSorting
                      | "known_available" =>
                        t'2 := Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
                      | _ =>
                        throw ("Unrecognized value for option --grid-check: " ++ value)
                      grid_check := some t'2
                    else
                      if (match arg with | "--s_epoch" | "--t_epoch" => true | _ => false) = true then
                        index := index + (1 : Int)
                        let t'3 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                        let value := t'3
                        let t'4 ← Except.mapError (fun (_ : Unit) => ("Invalid value for option " ++ arg ++ ": " ++ value)) (Rs.parseF value : Except Unit α)
                        let epoch := t'4
                        if arg = "--s_epoch" then
                          source_epoch := some epoch
                        else
                          target_epoch := some epoch
                      else
                        if (match arg with | "--pivot-crs" | "--main-db-path" | "--aux-db-path" => true | _ => false) = true then
                          index := index + (1 : Int)
                        else
                          if arg = "--normalize-axis-order" then
                            normalize_axis_order := true
                          else
                            if (match arg with | "--show-superseded" | "--boundcrs-to-wgs84" | "--allow-ellipsoidal-height-as-vertical-crs" | "--identify" | "--c-ify" => true | _ => false) = true then
                              pure ()
                            else
                              if arg = "--crs-extent-use" then
                                index := index + (1 : Int)
                                let t'5 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                let value := t'5
                                let mut t'6 : Gen.iso19111.factory.CrsExtentUse := default
                                match Rs.lower value with
                                | "none" =>
                                  t'6 := Gen.iso19111.factory.CrsExtentUse.Ignore
                                | "both" =>
                                  t'6 := Gen.iso19111.factory.CrsExtentUse.Both
                                | "intersection" =>
                                  t'6 := Gen.iso19111.factory.CrsExtentUse.Intersection
                                | "smallest" =>
                                  t'6 := Gen.iso19111.factory.CrsExtentUse.Smallest
                                | _ =>
                                  throw ("Unrecognized value for option --crs-extent-use: " ++ value)
                                crs_extent_use := some t'6
                              else
                                if arg = "--accuracy" then
                                  index := index + (1 : Int)
                                  let t'7 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                  let value := t'7
                                  let t'8 ← Except.mapError (fun (_ : Unit) => ("Invalid value for option --accuracy: " ++ value)) (Rs.parseF value : Except Unit α)
                                  accuracy := some t'8
                                else
                                  if arg = "--output-id" then
                                    index := index + (1 : Int)
                                    let t'9 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                    let value := t'9
                                    let tokens := Rs.split value (Rs.pChar ':')
                                    let t'10 := tokens
                                    if ¬ ((t'10.size = 2)) then
                                      throw "Invalid value for option --output-id"
                                    let authority := Rs.idx t'10 0
                                    let code'11 := Rs.idx t'10 1
                                    output_id := some (authority, code'11)
                                  else
                                    if arg = "--searchpaths" then
                                      searchpaths := true
                                    else
                                      if arg = "--remote-data" then
                                        remote_data := true
                                      else
                                        if arg = "--dump-db-structure" then
                                          dump_db_structure := true
                                        else
                                          if arg = "--list-crs" then
                                            let mut t'12 : String := default
                                            let t'13 := Rs.getO args (index + (1 : Int))
                                            match t'13 with
                                            | .some next =>
                                              if (¬ ((Rs.startsWith next (Rs.pChar '-')) = true)) then
                                                index := index + (1 : Int)
                                                t'12 := next
                                              else
                                                match t'13 with
                                                | _ =>
                                                  t'12 := ""
                                            | _ =>
                                              match t'13 with
                                              | _ =>
                                                t'12 := ""
                                            list_crs := some t'12
                                          else
                                            if arg = "-k" then
                                              index := index + (1 : Int)
                                              let t'14 ← Rs.okOr (Rs.getO args index) "missing value for -k"
                                              let value := t'14
                                              let t'15 ← (Gen.projinfo.classify_kind (α := α)) value
                                              kind := some t'15
                                            else
                                              if arg = "--area" then
                                                index := index + (1 : Int)
                                                let t'16 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                area := some t'16
                                              else
                                                if arg = "--bbox" then
                                                  index := index + (1 : Int)
                                                  let t'17 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                  bbox := some t'17
                                                else
                                                  if arg = "--authority" then
                                                    index := index + (1 : Int)
                                                    let t'18 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                    let value := t'18
                                                    authorities := (Rs.split value (Rs.pChar ',')).map (fun (x__ : String) => x__)
                                                  else
                                                    if arg = "--spatial-test" then
                                                      index := index + (1 : Int)
                                                      let t'19 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                      let value := t'19
                                                      let mut t'20 : Gen.projinfo.SpatialTest := default
                                                      match Rs.lower value with
                                                      | "contains" =>
                                                        t'20 := Gen.projinfo.SpatialTest.Contains
                                                      | "intersects" =>
                                                        t'20 := Gen.projinfo.SpatialTest.Intersects
                                                      | _ =>
                                                        throw ("Unrecognized value for option --spatial-test: " ++ value)
                                                      spatial_test := some t'20
                                                    else
                                                      if (arg = "-s") ∨ (arg = "--source-crs") then
                                                        index := index + (1 : Int)
                                                        let t'21 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                        source := some t'21
                                                      else
                                                        if (arg = "-t") ∨ (arg = "--target-crs") then
                                                          index := index + (1 : Int)
                                                          let t'22 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                          target := some t'22
                                                        else
                                                          if arg = "-o" then
                                                            index := index + (1 : Int)
                                                            let t'23 ← Rs.okOr (Rs.getO args index) "missing value for -o"
                                                            let value := t'23
                                                            saw_format := true
                                                            for piece in Rs.split value (Rs.pChar ',') do
                                                              if (Rs.eqIgnoreCase piece "all") = true then
                                                                all := true
                                                                sql := true
                                                                proj := true
                                                                wkt2015 := true
                                                                wkt := true
                                                                wkt1 := true
                                                                wkt1_esri := true
                                                                json := true
                                                                continue
                                                              let t'24 ← (Gen.projinfo.classify_dialect (α := α)) piece
                                                              match t'24 with
                                                              | .some Gen.projinfo.Dialect.Proj =>
                                                                proj := true
                                                              | .some Gen.projinfo.Dialect.Wkt2_2015 =>
                                                                wkt2015 := true
                                                              | .some Gen.projinfo.Dialect.Wkt2_2019 =>
                                                                wkt := true
                                                              | .some Gen.projinfo.Dialect.Wkt1Gdal =>
                                                                wkt1 := true
                                                              | .some Gen.projinfo.Dialect.Wkt1Esri =>
                                                                wkt1_esri := true
                                                              | .some Gen.projinfo.Dialect.ProjJson =>
                                                                json := true
                                                              | .some Gen.projinfo.Dialect.Sql =>
                                                                sql := true
                                                              | .none =>
                                                                proj := true
                                                                wkt := true
                                                          else
                                                            if (Rs.startsWith arg (Rs.pChar '-')) = true then
                                                              throw ("unrecognized option " ++ arg)
                                                            else
                                                              positionals := positionals.push arg
                                                              if source.isNone = true then
                                                                source := some arg
                                                              else
                                                                if target.isNone = true then
                                                                  target := some arg
                                                                else
                                                                  throw ("Too many parameters: " ++ (Rs.idx positionals (1 : Int)))
                                                              if code.isNone = true then
                                                                code := some arg
    index := index + (1 : Int)
  let mut dialects : (Array Gen.projinfo.Dialect) := #[]
  if ¬ (saw_format = true) then
    proj := true
    wkt := true
  if proj = true then
    dialects := dialects.push Gen.projinfo.Dialect.Proj
  if wkt2015 = true then
    dialects := dialects.push Gen.projinfo.Dialect.Wkt2_2015
  if wkt = true then
    dialects := dialects.push Gen.projinfo.Dialect.Wkt2_2019
  if wkt1 = true then
    dialects := dialects.push Gen.projinfo.Dialect.Wkt1Gdal
  if wkt1_esri = true then
    dialects := dialects.push Gen.projinfo.Dialect.Wkt1Esri
  if json = true then
    dialects := dialects.push Gen.projinfo.Dialect.ProjJson
  if sql = true then
    dialects := dialects.push Gen.projinfo.Dialect.Sql
  if (((saw_format = true) ∧ (dialects.isEmpty = true)) ∧ (¬ (help = true))) ∧ (¬ (version = true)) then
    throw "no output format remains enabled"
  let positional := Int.ofNat positionals.size
  return ({ help := help, version := version, quiet := quiet, single_line := single_line, summary := summary, searchpaths := searchpaths, remote_data := remote_data, dump_db_structure := dump_db_structure, format_given := saw_format, dialects := dialects, code := code, source := source, target := target, positional := positional, kind := kind, list_crs := list_crs, authorities := authorities, area := area, bbox := bbox, spatial_test := spatial_test, crs_extent_use := crs_extent_use, grid_check := grid_check, accuracy := accuracy, source_epoch := source_epoch, target_epoch := target_epoch, hide_ballpark := hide_ballpark, alternative_grid_names := alternative_grid_names, promote_3d := promote_3d, normalize_axis_order := normalize_axis_order, output_id := output_id, all := all } : (Gen.projinfo.Options α))

def Gen.projinfo.RELEASE {α : Type} [Num α] : String :=
  "Rel. 9.9.1, December 15th, 2026"

inductive Gen.projinfo.Status where
  | Success
  | Failure
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.Status.toIdx : Gen.projinfo.Status → Int
  | .Success => 0
  | .Failure => 1

structure Gen.projinfo.Report where
  output : String
  warnings : (Array String)
  warning_bytes : (Array (Array Int))
  errors : (Array String)
  status : Gen.projinfo.Status
deriving Inhabited, Repr, DecidableEq

def Gen.projinfo.STACK_SIZE {α : Type} [Num α] : Int :=
  ((64 : Int) * (1024 : Int)) * (1024 : Int)

inductive Gen.projinfo.Scope (α : Type) where
  | Anywhere
  | Extent (f0 : (Option (Gen.iso19111.model.BoundingBox α)))
  | AreaName (f0 : String)
deriving Inhabited

def Gen.projinfo.crs_box {α : Type} [Num α] (info : (Gen.iso19111.factory.CrsInfo α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← info.west_lon
  let t'2 ← info.south_lat
  let t'3 ← info.east_lon
  let t'4 ← info.north_lat
  some ((Gen.iso19111.model.BoundingBox.new (α := α)) t'1 t'2 t'3 t'4)

def Gen.projinfo.Scope.admits {α : Type} [Num α] (self : (Gen.projinfo.Scope α)) (info : (Gen.iso19111.factory.CrsInfo α)) (spatial_test : Gen.projinfo.SpatialTest) : Bool := Id.run do
  match self with
  | Gen.projinfo.Scope.Anywhere =>
    return true
  | Gen.projinfo.Scope.Extent filter =>
    let .some crs_box := (Gen.projinfo.crs_box (α := α)) info
      | return false
    match (filter, spatial_test) with
    | (.none, _) =>
      return true
    | (.some extent, Gen.projinfo.SpatialTest.Contains) =>
      return Gen.iso19111.model.BoundingBox.contains (α := α) extent crs_box
    | (.some extent, Gen.projinfo.SpatialTest.Intersects) =>
      return Gen.iso19111.model.BoundingBox.intersects (α := α) extent crs_box
  | Gen.projinfo.Scope.AreaName name =>
    return Rs.contains (Rs.lower info.area_name) (Rs.pStr (Rs.lower name))

inductive Gen.projinfo.Side where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.Side.toIdx : Gen.projinfo.Side → Int
  | .Source => 0
  | .Target => 1

inductive Gen.projinfo.Ties where
  | Name
  | Dimension
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.Ties.toIdx : Gen.projinfo.Ties → Int
  | .Name => 0
  | .Dimension => 1

structure Gen.projinfo.Warnings where
  f0 : (Array (Array Int))
deriving Inhabited, Repr, DecidableEq

def Gen.projinfo.Warnings.push {α : Type} [Num α] (self : Gen.projinfo.Warnings) (line : String) : Gen.projinfo.Warnings := Id.run do
  let mut self := self
  self := ({ self with f0 := self.f0.push (Rs.bytes line) } : Gen.projinfo.Warnings)
  return self

def Gen.projinfo.Warnings.push_bytes {α : Type} [Num α] (self : Gen.projinfo.Warnings) (line : (Array Int)) : Gen.projinfo.Warnings := Id.run do
  let mut self := self
  self := ({ self with f0 := self.f0.push line } : Gen.projinfo.Warnings)
  return self

def Gen.projinfo.completion_phrase {α : Type} [Num α] (args : (Array String)) : String := Id.run do
  let mut phrase : String := (args.back?).getD default
  for index in (Rs.rangeI (0 : Int) (Int.ofNat args.size)).reverse do
    let word := Rs.idx args index
    if ((Rs.slen word) ≥ (2 : Int)) ∧ ((Rs.endsWith word (Rs.pChar '"')) = true) then
      break
    if ((Rs.slen word) ≥ (2 : Int)) ∧ ((Rs.startsWith word (Rs.pChar '"')) = true) then
      phrase := Rs.sliceStr word (1 : Int) (Rs.slen word)
      for next in Rs.slice args (index + (1 : Int)) (Int.ofNat args.size) do
        phrase := phrase.push ' '
        phrase := phrase ++ next
      break
  return phrase

def Gen.projinfo.cut_at_dash {α : Type} [Num α] (text : String) : String :=
  match Rs.find text (Rs.pStr " -") with | .some pos => Rs.sliceStr text 0 pos | .none => text

def Gen.projinfo.dialect_header {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) : String :=
  (match dialect with | Gen.projinfo.Dialect.Proj => "PROJ string:" | Gen.projinfo.Dialect.Wkt2_2015 => "WKT2:2015 string:" | Gen.projinfo.Dialect.Wkt2_2019 => "WKT2:2019 string:" | Gen.projinfo.Dialect.Wkt1Gdal => "WKT1:GDAL string:" | Gen.projinfo.Dialect.Wkt1Esri => "WKT1:ESRI string:" | Gen.projinfo.Dialect.ProjJson => "PROJJSON:" | Gen.projinfo.Dialect.Sql => "SQL:")

def Gen.projinfo.escape_space {α : Type} [Num α] (text : String) : String :=
  Rs.replace text (Rs.pChar ' ') "\\ "

def Gen.projinfo.export_label {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) : String :=
  (match dialect with | Gen.projinfo.Dialect.Proj => "PROJ string" | Gen.projinfo.Dialect.ProjJson => "PROJJSON" | Gen.projinfo.Dialect.Sql => "SQL" | Gen.projinfo.Dialect.Wkt2_2015 => "WKT2:2015" | Gen.projinfo.Dialect.Wkt2_2019 => "WKT2:2019" | Gen.projinfo.Dialect.Wkt1Gdal => "WKT1:GDAL" | Gen.projinfo.Dialect.Wkt1Esri => "WKT1:ESRI")

def Gen.projinfo.geographic_axes {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : (Option Int) :=
  match object with | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Geographic crs) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)).size) | _ => none

def Gen.projinfo.is_3d {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Compound _ => true | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (3 : Int)) | Gen.iso19111.model.Crs.Projected projected => decide ((Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).size) = (3 : Int)) | _ => false

def Gen.projinfo.is_conversion {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : Bool :=
  match object with | Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion _) => true | _ => false

def Gen.projinfo.looks_like_wkt {α : Type} [Num α] (text : String) : Bool := Id.run do
  let .some (keyword, _) := Rs.splitOnce (Rs.trimStart text) (Rs.pChar '[')
    | return false
  let keyword'1 := Rs.trimEnd keyword
  return (!keyword'1.isEmpty) && ((Rs.chars keyword'1).all (fun (ch : Char) => (Rs.isAlpha (Rs.cp ch)) || (decide (ch = '_'))))

def Gen.projinfo.name_like {α : Type} [Num α] (text : String) : Bool :=
  (!(Rs.contains text (Rs.pAny #[':', '[', '{', '=']))) && (!(Rs.startsWith (Rs.trimStart text) (Rs.pChar '+')))

def Gen.projinfo.output_block {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) (header : String) (exported : (Except String (Option String))) (options : (Gen.projinfo.Options α)) (warnings : Gen.projinfo.Warnings) : ((Option String) × Gen.projinfo.Warnings) := Id.run do
  let mut warnings := warnings
  let mut t'1 : String := default
  let t'2 := exported
  match t'2 with
  | .ok body =>
    let some t'4 := body
      | return (none, warnings)
    t'1 := t'4
  | .error error =>
    if ((match dialect with | Gen.projinfo.Dialect.Sql => true | _ => false) = true) then
      let t'7 := Gen.projinfo.Warnings.push (α := α) warnings ("Error when exporting to SQL: " ++ error)
      warnings := t'7
      return (none, warnings)
    else
      match t'2 with
      | .error error =>
        let t'10 := Gen.projinfo.Warnings.push (α := α) warnings ("Error when exporting to " ++ ((Gen.projinfo.export_label (α := α)) dialect) ++ ": " ++ error)
        warnings := t'10
        t'1 := ""
      | _ =>
        return default
  | _ =>
    match t'2 with
    | .error error =>
      let t'13 := Gen.projinfo.Warnings.push (α := α) warnings ("Error when exporting to " ++ ((Gen.projinfo.export_label (α := α)) dialect) ++ ": " ++ error)
      warnings := t'13
      t'1 := ""
    | _ =>
      return default
  let body := t'1
  return (some (if options.quiet = true then body else (if body.isEmpty = true then header else (header ++ "\n" ++ body))), warnings)

def Gen.projinfo.parse_bbox {α : Type} [Num α] (text : String) : (Except String (Gen.iso19111.model.BoundingBox α)) := do
  if (Int.ofNat (Rs.split text (Rs.pChar ',')).size) ≠ (4 : Int) then
    throw ("Incorrect number of values for option --bbox: " ++ text)
  let t'1 ← Except.mapError (fun (_ : Unit) => ("Invalid value for option --bbox: " ++ text)) (Rs.sequence ((Rs.split text (Rs.pChar ',')).map (fun (value : String) => (Rs.parseF (Rs.trim value) : Except Unit α))))
  let values := t'1
  let t'2 := values
  if ¬ ((t'2.size = 4)) then
    throw ("Invalid value for option --bbox: " ++ text)
  let west := Rs.idx t'2 0
  let south := Rs.idx t'2 1
  let east := Rs.idx t'2 2
  let north := Rs.idx t'2 3
  return (Gen.iso19111.model.BoundingBox.new (α := α)) west south east north

def Gen.projinfo.proj_based_text {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option String) := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Conversion conversion := operation
    | return none
  if ((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isSome = true) ∨ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isSome = true) then
    return none
  return Option.map (fun (x__ : String) => x__) (Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion))

def Gen.projinfo.proj_lines {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : Gen.iso19111.pipeline.ProjLines :=
  if options.single_line = true then Gen.iso19111.pipeline.ProjLines.Single else Gen.iso19111.pipeline.ProjLines.Multi

def Gen.projinfo.unreadable {α : Type} [Num α] (label : String) (text : String) (reason : String) : String :=
  (label ++ ": parsing of '" ++ text ++ "' failed: " ++ reason)

def Gen.projinfo.usage {α : Type} [Num α] : String :=
  "usage: projinfo [-o formats] [-q] [--version] EPSG:code\n-o: PROJ, WKT2:2019, PROJJSON, or default (PROJ and WKT2:2019).\nOther dialects (WKT1, WKT2:2015, SQL, all) are an error."

def Gen.projinfo.without_final_newline {α : Type} [Num α] (text : String) : String :=
  match Rs.stripSuffix text (Rs.pChar '\n') with | .some stripped => stripped | .none => text

def Gen.projinfo.wkt_lines {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : Gen.iso19111.wkt.WktLines :=
  if options.single_line = true then Gen.iso19111.wkt.WktLines.Single else Gen.iso19111.wkt.WktLines.Multi

end ProjModel
