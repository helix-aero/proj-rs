-- Written by formal/extract from src/projinfo.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s01
import ProjModel.Gen.context.s04
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.coordinate_metadata.s16
import ProjModel.Gen.iso19111.coordinate_metadata.s21
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.factory.s20
import ProjModel.Gen.iso19111.insert
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s16
import ProjModel.Gen.iso19111.json.s17
import ProjModel.Gen.iso19111.json.s19
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.model.s17
import ProjModel.Gen.iso19111.model.s21
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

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

inductive Gen.projinfo.Failure where
  | Usage (f0 : String)
  | Plain (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.projinfo.Warnings where
  f0 : (Array (Array Int))
deriving Inhabited, Repr, DecidableEq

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

@[nospecialize] def Gen.projinfo.classify_dialect {α : Type} [Num α] (text : String) : (Except String (Option Gen.projinfo.Dialect)) := do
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

@[nospecialize] def Gen.projinfo.classify_kind {α : Type} [Num α] (text : String) : (Except String Gen.projinfo.ObjectKind) := do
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

@[nospecialize] def Gen.projinfo.Options.parse {α : Type} [Num α] (args : (Array String)) : (Except String (Gen.projinfo.Options α)) := do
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
  let mut source : (Option String) := none
  let mut target : (Option String) := none
  let mut single_line := false
  let mut summary := false
  let mut searchpaths := false
  let mut remote_data := false
  let mut dump_db_structure := false
  let mut kind : (Option Gen.projinfo.ObjectKind) := none
  let mut list_crs : (Option String) := none
  let mut authorities := #[]
  let mut area : (Option String) := none
  let mut bbox : (Option String) := none
  let mut spatial_test : (Option Gen.projinfo.SpatialTest) := none
  let mut crs_extent_use : (Option Gen.iso19111.factory.CrsExtentUse) := none
  let mut grid_check : (Option Gen.iso19111.factory.GridAvailabilityUse) := none
  let mut accuracy : (Option α) := none
  let mut source_epoch : (Option α) := none
  let mut target_epoch : (Option α) := none
  let mut hide_ballpark := false
  let mut alternative_grid_names := Gen.iso19111.factory.AlternativeGridNames.Proj
  let mut promote_3d := false
  let mut normalize_axis_order := false
  let mut output_id : (Option (String × String)) := none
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
                        let t'8 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                        let value := t'8
                        let t'9 ← Except.mapError (fun (_ : Unit) => "Invalid value for option " ++ arg ++ ": " ++ value) (Rs.parseF value : Except Unit α)
                        let epoch := t'9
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
                                let t'10 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                let value := t'10
                                let mut t'11 : Gen.iso19111.factory.CrsExtentUse := default
                                match Rs.lower value with
                                | "none" =>
                                  t'11 := Gen.iso19111.factory.CrsExtentUse.Ignore
                                | "both" =>
                                  t'11 := Gen.iso19111.factory.CrsExtentUse.Both
                                | "intersection" =>
                                  t'11 := Gen.iso19111.factory.CrsExtentUse.Intersection
                                | "smallest" =>
                                  t'11 := Gen.iso19111.factory.CrsExtentUse.Smallest
                                | _ =>
                                  throw ("Unrecognized value for option --crs-extent-use: " ++ value)
                                crs_extent_use := some t'11
                              else
                                if arg = "--accuracy" then
                                  index := index + (1 : Int)
                                  let t'17 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                  let value := t'17
                                  let t'18 ← Except.mapError (fun (_ : Unit) => "Invalid value for option --accuracy: " ++ value) (Rs.parseF value : Except Unit α)
                                  accuracy := some t'18
                                else
                                  if arg = "--output-id" then
                                    index := index + (1 : Int)
                                    let t'19 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                    let value := t'19
                                    let tokens := Rs.split value (Rs.pChar ':')
                                    let t'20 := tokens
                                    if ¬ ((t'20.size = 2)) then
                                      throw "Invalid value for option --output-id"
                                    let authority := Rs.idx t'20 0
                                    let code := Rs.idx t'20 1
                                    output_id := some (authority, code)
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
                                            let mut t'21 : String := default
                                            let t'22 := Rs.getO args (index + (1 : Int))
                                            match t'22 with
                                            | some next =>
                                              if (¬ ((Rs.startsWith next (Rs.pChar '-')) = true)) then
                                                index := index + (1 : Int)
                                                t'21 := next
                                              else
                                                match t'22 with
                                                | _ =>
                                                  t'21 := ""
                                            | _ =>
                                              match t'22 with
                                              | _ =>
                                                t'21 := ""
                                            list_crs := some t'21
                                          else
                                            if arg = "-k" then
                                              index := index + (1 : Int)
                                              let t'23 ← Rs.okOr (Rs.getO args index) "missing value for -k"
                                              let value := t'23
                                              let t'24 ← (Gen.projinfo.classify_kind (α := α)) value
                                              kind := some t'24
                                            else
                                              if arg = "--area" then
                                                index := index + (1 : Int)
                                                let t'25 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                area := some t'25
                                              else
                                                if arg = "--bbox" then
                                                  index := index + (1 : Int)
                                                  let t'26 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                  bbox := some t'26
                                                else
                                                  if arg = "--authority" then
                                                    index := index + (1 : Int)
                                                    let t'27 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                    let value := t'27
                                                    authorities := (Rs.split value (Rs.pChar ',')).map (fun (x__ : String) => x__)
                                                  else
                                                    if arg = "--spatial-test" then
                                                      index := index + (1 : Int)
                                                      let t'28 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                      let value := t'28
                                                      let mut t'29 : Gen.projinfo.SpatialTest := default
                                                      match Rs.lower value with
                                                      | "contains" =>
                                                        t'29 := Gen.projinfo.SpatialTest.Contains
                                                      | "intersects" =>
                                                        t'29 := Gen.projinfo.SpatialTest.Intersects
                                                      | _ =>
                                                        throw ("Unrecognized value for option --spatial-test: " ++ value)
                                                      spatial_test := some t'29
                                                    else
                                                      if (arg = "-s") ∨ (arg = "--source-crs") then
                                                        index := index + (1 : Int)
                                                        let t'33 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                        source := some t'33
                                                      else
                                                        if (arg = "-t") ∨ (arg = "--target-crs") then
                                                          index := index + (1 : Int)
                                                          let t'34 ← Rs.okOr (Rs.getO args index) ("missing value for " ++ arg)
                                                          target := some t'34
                                                        else
                                                          if arg = "-o" then
                                                            index := index + (1 : Int)
                                                            let t'35 ← Rs.okOr (Rs.getO args index) "missing value for -o"
                                                            let value := t'35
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
                                                              let t'36 ← (Gen.projinfo.classify_dialect (α := α)) piece
                                                              match t'36 with
                                                              | some Gen.projinfo.Dialect.Proj =>
                                                                proj := true
                                                              | some Gen.projinfo.Dialect.Wkt2_2015 =>
                                                                wkt2015 := true
                                                              | some Gen.projinfo.Dialect.Wkt2_2019 =>
                                                                wkt := true
                                                              | some Gen.projinfo.Dialect.Wkt1Gdal =>
                                                                wkt1 := true
                                                              | some Gen.projinfo.Dialect.Wkt1Esri =>
                                                                wkt1_esri := true
                                                              | some Gen.projinfo.Dialect.ProjJson =>
                                                                json := true
                                                              | some Gen.projinfo.Dialect.Sql =>
                                                                sql := true
                                                              | none =>
                                                                proj := true
                                                                wkt := true
                                                          else
                                                            if (Rs.startsWith arg (Rs.pChar '-')) = true then
                                                              throw ("unrecognized option " ++ arg)
                                                            else
                                                              positionals := positionals.push arg
    index := index + (1 : Int)
  let code := Rs.getO positionals 0
  let t'37 := positionals
  let part__38 := t'37
  if ((part__38.size = 0)) then
    pure ()
  else
    let part__39 := t'37
    if ((part__39.size = 2)) ∧ (let first := Rs.idx part__39 0; let second := Rs.idx part__39 1; ((source.isNone = true) ∧ (target.isNone = true))) then
      let first := Rs.idx part__39 0
      let second := Rs.idx part__39 1
      source := some first
      target := some second
    else
      let part__40 := t'37
      if ((2 ≤ part__40.size)) then
        let second := Rs.idx part__40 1
        throw ("Too many parameters: " ++ second)
      else
        let part__41 := t'37
        if ((part__41.size = 1)) then
          let only := Rs.idx part__41 0
          match (source, target) with
          | (none, none) =>
            source := some only
          | (some _, none) =>
            throw "Source CRS specified, but missing target CRS"
          | (none, some _) =>
            throw "Target CRS specified, but missing source CRS"
          | (some _, some _) =>
            throw "Unused extra value"
        else
          throw default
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

@[nospecialize] def Gen.projinfo.RELEASE {α : Type} [Num α] : String :=
  "Rel. 9.9.1, December 15th, 2026"

@[nospecialize] def Gen.projinfo.Warnings.push {α : Type} [Num α] (self : Gen.projinfo.Warnings) (line : String) : Gen.projinfo.Warnings := Id.run do
  let mut self := self
  self := ({ self with f0 := self.f0.push (Rs.bytes line) } : Gen.projinfo.Warnings)
  return self

inductive Gen.projinfo.Side where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.Side.toIdx : Gen.projinfo.Side → Int
  | .Source => 0
  | .Target => 1

@[nospecialize] def Gen.projinfo.parse_bbox {α : Type} [Num α] (text : String) : (Except String (Gen.iso19111.model.BoundingBox α)) := do
  if (Int.ofNat (Rs.split text (Rs.pChar ',')).size) ≠ (4 : Int) then
    throw ("Incorrect number of values for option --bbox: " ++ text)
  let t'1 ← Rs.okOr ((Rs.sequence ((Rs.split text (Rs.pChar ',')).map (fun (value : String) => (Rs.parseF (Rs.trim value) : Except Unit α)))).toOption.filter (fun (values : (Array α)) => values.all (fun (value : α) => Num.isFinite value))) ("Invalid value for option --bbox: " ++ text)
  let values := t'1
  let t'2 := values
  if ¬ ((t'2.size = 4)) then
    throw ("Invalid value for option --bbox: " ++ text)
  let west := Rs.idx t'2 0
  let south := Rs.idx t'2 1
  let east := Rs.idx t'2 2
  let north := Rs.idx t'2 3
  return (Gen.iso19111.model.BoundingBox.new (α := α)) west south east north

@[nospecialize] def Gen.projinfo.candidate_area {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (options : (Gen.projinfo.Options α)) : (Except String (Option (Gen.iso19111.model.ObjectDomain α))) := do
  match options.bbox with
  | some bbox =>
    let t'2 ← (Gen.projinfo.parse_bbox (α := α)) bbox
    let bbox'3 := t'2
    return some ((Gen.iso19111.model.ObjectDomain.from_bounding_box (α := α)) bbox'3)
  | _ =>
    pure ()
  let some area := options.area
    | return none
  let retrieval := fun (error : Gen.iso19111.model.FactoryError) => match error with | Gen.iso19111.model.FactoryError.NotFound object _ _ => "Area of use retrieval failed: " ++ object ++ " not found" | other => "Area of use retrieval failed: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) other "").toOption.getD "")
  let parts := Rs.split area (Rs.pChar ':')
  if (¬ ((Rs.contains area (Rs.pChar ' ')) = true)) ∧ ((Int.ofNat parts.size) = (2 : Int)) then
    let t'6 ← Except.mapError retrieval (Gen.iso19111.factory.AuthorityFactory.create_extent (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx parts (0 : Int))) (Rs.idx parts (1 : Int)))
    let domain := t'6
    return some domain
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db ""
  let t'7 ← Except.mapError retrieval (Gen.iso19111.factory.AuthorityFactory.list_area_of_use_from_name (α := α) factory area Gen.iso19111.factory.NameMatch.Exact)
  let mut matches' := t'7
  if (Int.ofNat matches'.size) ≠ (1 : Int) then
    let t'8 ← Except.mapError retrieval (Gen.iso19111.factory.AuthorityFactory.list_area_of_use_from_name (α := α) factory area Gen.iso19111.factory.NameMatch.Approximate)
    matches' := t'8
  let t'9 := matches'
  let part__10 := t'9
  if ((part__10.size = 0)) then
    throw "No area of use matching provided name"
  else
    let part__11 := t'9
    if ((part__11.size = 1)) then
      let authority := (Rs.idx part__11 0).1
      let code := (Rs.idx part__11 0).2
      Except.mapError retrieval (Except.map some (Gen.iso19111.factory.AuthorityFactory.create_extent (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code))
    else
      match t'9 with
      | several =>
        let mut text := "Several candidates area of use matching provided name :\n"
        for (authority, code) in several do
          let t'13 ← Except.mapError retrieval (Gen.iso19111.factory.AuthorityFactory.create_extent (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code)
          let domain := t'13
          text := text ++ ("  " ++ authority ++ ":" ++ code ++ " : " ++ ((Gen.iso19111.model.ObjectDomain.description (α := α) domain).getD default) ++ "\n")
        throw text

@[nospecialize] def Gen.projinfo.candidate_operations {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (p'1 : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) (p'2 : ((Option α) × (Option α))) (options : (Gen.projinfo.Options α)) (area : (Option (Gen.iso19111.model.ObjectDomain α))) (spatial_test : Gen.projinfo.SpatialTest) : (Except String (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let (source, target) := p'1
  let (source_epoch, target_epoch) := p'2
  let criterion := match spatial_test with | Gen.projinfo.SpatialTest.Contains => Gen.iso19111.factory.SpatialCriterion.StrictContainment | Gen.projinfo.SpatialTest.Intersects => Gen.iso19111.factory.SpatialCriterion.PartialIntersection
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db (Rs.join options.authorities ",")
  let (t'1, t'2) := Gen.iso19111.factory.CoordinateOperationContext.set_area_of_interest (α := α) context area
  context := t'2
  let (t'3, t'4) := Gen.iso19111.factory.CoordinateOperationContext.set_spatial_criterion (α := α) context criterion
  context := t'4
  let (t'5, t'6) := Gen.iso19111.factory.CoordinateOperationContext.set_crs_extent_use (α := α) context (options.crs_extent_use.getD default)
  context := t'6
  let (t'7, t'8) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) context (options.grid_check.getD default)
  context := t'8
  let (t'9, t'10) := Gen.iso19111.factory.CoordinateOperationContext.set_alternative_grid_names (α := α) context options.alternative_grid_names
  context := t'10
  let (t'11, t'12) := Gen.iso19111.factory.CoordinateOperationContext.set_desired_accuracy (α := α) context (options.accuracy.getD (0.0 : α))
  context := t'12
  let (t'13, t'14) := Gen.iso19111.factory.CoordinateOperationContext.set_ballpark_use (α := α) context (if options.hide_ballpark = true then Gen.iso19111.factory.BallparkUse.Forbid else Gen.iso19111.factory.BallparkUse.Allow)
  context := t'14
  let metadata_error := fun (error : Gen.iso19111.model.FactoryError) => "outputOperations() failed with: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")
  let t'15 ← Except.mapError metadata_error (Rs.transposeO (Option.map (fun (epoch : α) => (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create (α := α)) source epoch db) source_epoch))
  let source_metadata := t'15
  let t'16 ← Except.mapError metadata_error (Rs.transposeO (Option.map (fun (epoch : α) => (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create (α := α)) target epoch db) target_epoch))
  let target_metadata := t'16
  let factory := Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)
  let operations := match (source_metadata, target_metadata) with | (some from', some to) => Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_metadata (α := α) factory from' to context | (some from', none) => Gen.iso19111.factory.CoordinateOperationFactory.create_operations_from_metadata (α := α) factory from' target context | (none, some to) => Gen.iso19111.factory.CoordinateOperationFactory.create_operations_to_metadata (α := α) factory source to context | (none, none) => Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) factory source target context
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => "createOperations() failed with: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) operations

@[nospecialize] def Gen.projinfo.database {α : Type} [Num α] (context : (Option Gen.context.Context)) : (Except String (Gen.iso19111.factory.DatabaseContext α)) :=
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (match context with | some context'1 => Gen.context.Context.database (α := α) context'1 | none => Gen.iso19111.factory.DatabaseContext.create (α := α))

@[nospecialize] def Gen.projinfo.promote {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.promote_to_3d (α := α) crs (some db)

@[nospecialize] def Gen.projinfo.build_crs {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (crs : (Gen.iso19111.model.Crs α)) (options : (Gen.projinfo.Options α)) : (Gen.iso19111.model.Crs α) :=
  (let crs'1 := if options.promote_3d = true then ((Gen.projinfo.promote (α := α)) db crs) else crs; if options.normalize_axis_order = true then (Gen.iso19111.model.Crs.normalize_for_visualization (α := α) crs'1) else crs'1)

@[nospecialize] def Gen.projinfo.not_a_crs {α : Type} [Num α] (label : String) : String :=
  label ++ " string is not a CRS or a CoordinateMetadata"

@[nospecialize] def Gen.projinfo.promoted_metadata {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (metadata : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (options : (Gen.projinfo.Options α)) : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α) :=
  if options.promote_3d = true then (Gen.iso19111.coordinate_metadata.CoordinateMetadata.promote_to_3d (α := α) metadata (some db)) else metadata

@[nospecialize] def Gen.projinfo.looks_like_json {α : Type} [Num α] (text : String) : Bool :=
  Rs.startsWith (Rs.trimStart text) (Rs.pChar '{')

@[nospecialize] def Gen.projinfo.reason {α : Type} [Num α] (error : Gen.iso19111.model.FactoryError) : String :=
  match error with | Gen.iso19111.model.FactoryError.NotFound object _ _ => (Rs.lower object) ++ " not found" | other => (Gen.iso19111.model.FactoryError.fmt (α := α) other "").toOption.getD ""

@[nospecialize] def Gen.projinfo.read_dated {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) : (Except String (Option (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))) := do
  if (¬ ((Rs.contains text (Rs.pChar '@')) = true)) ∧ (¬ (((Gen.projinfo.looks_like_json (α := α)) text) = true)) then
    return none
  match (Gen.iso19111.json.create_object_from_user_input (α := α)) text db with
  | .ok (Gen.iso19111.json.UserObject.CoordinateMetadata metadata) =>
    return some metadata
  | .ok _ =>
    return none
  | .error error =>
    throw ((Gen.projinfo.reason (α := α)) error)

@[nospecialize] def Gen.projinfo.Warnings.push_bytes {α : Type} [Num α] (self : Gen.projinfo.Warnings) (line : (Array Int)) : Gen.projinfo.Warnings := Id.run do
  let mut self := self
  self := ({ self with f0 := self.f0.push line } : Gen.projinfo.Warnings)
  return self

@[nospecialize] def Gen.projinfo.read_wkt {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) (options : (Gen.projinfo.Options α)) (warnings : Gen.projinfo.Warnings) : ((Option (Except String (Gen.iso19111.json.UserObject α))) × Gen.projinfo.Warnings) := Id.run do
  let mut warnings := warnings
  if ((Gen.iso19111.wkt_import.WktParser.guess_dialect (α := α)) text) = Gen.iso19111.wkt_import.WktDialect.NotWkt then
    return (none, warnings)
  let mut parser := Gen.iso19111.wkt_import.WktParser.new (α := α)
  let (t'1, t'2) := Gen.iso19111.wkt_import.WktParser.set_strictness (α := α) parser Gen.iso19111.wkt.WktStrictness.Lenient
  parser := t'2
  let (t'3, t'4) := Gen.iso19111.wkt_import.WktParser.attach_database (α := α) parser db
  parser := t'4
  let mut t'5 : (Gen.iso19111.wkt_import.WktObject α) := default
  let t'8 := Gen.iso19111.wkt_import.WktParser.create_from_wkt (α := α) parser text
  match t'8 with
  | .ok (t'6, t'7) =>
    parser := t'7
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'8 with
  | .ok object =>
    t'5 := object
  | .error error =>
    return (some (.error ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")), warnings)
  let object := t'5
  if ¬ (options.quiet = true) then
    for warning in Gen.iso19111.wkt_import.WktParser.warnings' (α := α) parser do
      let t'10 := Gen.projinfo.Warnings.push (α := α) warnings ("Warning: " ++ warning)
      warnings := t'10
    for error in Gen.iso19111.wkt_import.WktParser.grammar_error_bytes' (α := α) parser do
      let mut line := #[(71 : Int), (114 : Int), (97 : Int), (109 : Int), (109 : Int), (97 : Int), (114 : Int), (32 : Int), (101 : Int), (114 : Int), (114 : Int), (111 : Int), (114 : Int), (58 : Int), (32 : Int)]
      line := line ++ error
      let t'12 := Gen.projinfo.Warnings.push_bytes (α := α) warnings line
      warnings := t'12
  return (some (Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.projinfo.reason (α := α)) error) ((Gen.iso19111.json.wkt_object (α := α)) object)), warnings)

@[nospecialize] def Gen.projinfo.unreadable {α : Type} [Num α] (label : String) (text : String) (reason : String) : String :=
  label ++ ": parsing of '" ++ text ++ "' failed: " ++ reason

@[nospecialize] def Gen.projinfo.load_side {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (side : Gen.projinfo.Side) (options : (Gen.projinfo.Options α)) (warnings : Gen.projinfo.Warnings) : (Except (String × Gen.projinfo.Warnings) (((Gen.iso19111.model.Crs α) × (Option α)) × Gen.projinfo.Warnings)) := do
  let mut warnings := warnings
  let (label, text, epoch) := match side with | Gen.projinfo.Side.Source => ("source", options.source, options.source_epoch) | Gen.projinfo.Side.Target => ("target", options.target, options.target_epoch)
  let text'1 := text.getD ""
  let label'2 := label ++ " CRS"
  let mut dated : (Option (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := none
  let (t'3, t'4) := Gen.projinfo.read_wkt (α := α) db text'1 options warnings
  warnings := t'4
  match t'3 with
  | some object =>
    let t'5 ← Except.mapError (fun e => (e, warnings)) (Except.mapError (fun (error : String) => (Gen.projinfo.unreadable (α := α)) label'2 text'1 error) object)
    match t'5 with
    | Gen.iso19111.json.UserObject.Crs crs =>
      return (((Gen.projinfo.build_crs (α := α)) db crs options, epoch), warnings)
    | Gen.iso19111.json.UserObject.CoordinateMetadata metadata =>
      dated := some metadata
    | _ =>
      throw ((Gen.projinfo.not_a_crs (α := α)) label'2, warnings)
  | _ =>
    pure ()
  if dated.isNone = true then
    let t'6 ← Except.mapError (fun e => (e, warnings)) (Except.mapError (fun (error : String) => (Gen.projinfo.unreadable (α := α)) label'2 text'1 error) ((Gen.projinfo.read_dated (α := α)) db text'1))
    dated := t'6
  match dated with
  | some metadata =>
    if epoch.isSome = true then
      throw (label'2 ++ ": applying epoch to a non-CRS object", warnings)
    let metadata'8 := (Gen.projinfo.promoted_metadata (α := α)) db metadata options
    return ((Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' (α := α) metadata'8, Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) metadata'8), warnings)
  | _ =>
    pure ()
  match (Gen.iso19111.json.proj_based_operation_of_text (α := α)) text'1 with
  | some (.ok _) =>
    throw ((Gen.projinfo.not_a_crs (α := α)) label'2, warnings)
  | some (.error error) =>
    throw ((Gen.projinfo.unreadable (α := α)) label'2 text'1 ((Gen.projinfo.reason (α := α)) error), warnings)
  | none =>
    pure ()
  let t'10 ← Except.mapError (fun e => (e, warnings)) (Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.projinfo.unreadable (α := α)) label'2 text'1 ((Gen.projinfo.reason (α := α)) error)) ((Gen.iso19111.json.create_from_user_input (α := α)) text'1 db))
  let crs := t'10
  return (((Gen.projinfo.build_crs (α := α)) db crs options, epoch), warnings)

@[nospecialize] def Gen.projinfo.operation_heading {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (operation : (Gen.iso19111.model.CoordinateOperation α)) (grid_check : (Option Gen.iso19111.factory.GridAvailabilityUse)) : String := Id.run do
  let id' := (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier)) (Rs.getO (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation) 0)).getD "unknown id"
  let stated := match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.accuracy_text' (α := α) concatenated | _ => (Option.map (fun (x__ : String) => x__) (Gen.iso19111.model.CoordinateOperation.accuracy_text (α := α) operation)).or (Option.map (fun (value : α) => (Gen.iso19111.wkt.format_g (α := α)) value (15 : Int)) (Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation))
  let accuracy := match (stated, operation) with | (some text, _) => text ++ " m" | (none, Gen.iso19111.model.CoordinateOperation.Conversion _) => "0 m" | _ => "unknown accuracy"
  let domain := Rs.getO (Gen.iso19111.model.CoordinateOperation.domains (α := α) operation) 0
  let mut line := id' ++ ", " ++ (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) ++ ", " ++ accuracy
  match domain.bind (Gen.iso19111.model.ObjectDomain.area' (α := α)) with
  | some area =>
    line := line ++ ", "
    line := line ++ area
  | none =>
    line := line ++ ", unknown domain of validity"
  if (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation) = true then
    line := line ++ ", has ballpark transformation"
  match grid_check with
  | some policy =>
    let grids : (Array Gen.iso19111.factory.GridDescription) := (Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation db Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing).toOption.getD default
    match grids.find? (fun (grid : Gen.iso19111.factory.GridDescription) => !grid.info.available) with
    | some missing =>
      line := line ++ ", at least one grid missing"
      if (policy = Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable) ∧ (¬ (missing.info.package_name.isEmpty = true)) then
        line := line ++ " on the system, but available on CDN"
    | _ =>
      pure ()
  | _ =>
    pure ()
  if (Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time (α := α) operation) = true then
    line := line ++ ", time-dependent operation"
  return line

@[nospecialize] def Gen.projinfo.is_3d {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Compound _ => true | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (3 : Int)) | Gen.iso19111.model.Crs.Projected projected => decide ((Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).size) = (3 : Int)) | _ => false

@[nospecialize] def Gen.projinfo.promote_by_name {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (source_text : String) (target_text : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α)) := Id.run do
  if (((((Gen.projinfo.is_3d (α := α)) target) = true) ∧ (¬ (((Gen.projinfo.is_3d (α := α)) source) = true))) ∧ (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) source).isEmpty = true))) ∧ (((Gen.iso19111.equiv.equivalent_name (α := α)) source_text (Gen.iso19111.model.Crs.name (α := α) source)) = true) then
    let promoted := (Gen.projinfo.promote (α := α)) db source
    if ¬ ((Gen.iso19111.model.Crs.identifiers (α := α) promoted).isEmpty = true) then
      return (promoted, target)
  else
    if (((((Gen.projinfo.is_3d (α := α)) source) = true) ∧ (¬ (((Gen.projinfo.is_3d (α := α)) target) = true))) ∧ (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) target).isEmpty = true))) ∧ (((Gen.iso19111.equiv.equivalent_name (α := α)) target_text (Gen.iso19111.model.Crs.name (α := α) target)) = true) then
      let promoted := (Gen.projinfo.promote (α := α)) db target
      if ¬ ((Gen.iso19111.model.Crs.identifiers (α := α) promoted).isEmpty = true) then
        return (source, promoted)
  return (source, target)

@[nospecialize] def Gen.projinfo.checks_grids {α : Type} [Num α] : Bool :=
  ((Gen.outside.var_os (α := α)) "PROJINFO_NO_GRID_CHECK").isNone

@[nospecialize] def Gen.projinfo.deprecation_notice {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : String := Id.run do
  let mut text := "Warning: object is deprecated"
  let Gen.iso19111.factory.AuthorityObject.Crs crs := object
    | return text
  let .ok replacements := Gen.iso19111.model.Crs.non_deprecated (α := α) crs db
    | return text
  if ¬ (replacements.isEmpty = true) then
    text := text ++ "\nAlternative non-deprecated CRS:"
  for replacement in replacements do
    match Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) replacement) 0 with
    | some identifier =>
      text := text ++ ("\n  " ++ (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier))
    | _ =>
      pure ()
  return text

@[nospecialize] def Gen.projinfo.dialect_header {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) : String :=
  match dialect with | Gen.projinfo.Dialect.Proj => "PROJ string:" | Gen.projinfo.Dialect.Wkt2_2015 => "WKT2:2015 string:" | Gen.projinfo.Dialect.Wkt2_2019 => "WKT2:2019 string:" | Gen.projinfo.Dialect.Wkt1Gdal => "WKT1:GDAL string:" | Gen.projinfo.Dialect.Wkt1Esri => "WKT1:ESRI string:" | Gen.projinfo.Dialect.ProjJson => "PROJJSON:" | Gen.projinfo.Dialect.Sql => "SQL:"

@[nospecialize] def Gen.projinfo.is_conversion {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : Bool :=
  match object with | Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion _) => true | _ => false

@[nospecialize] def Gen.projinfo.json_format {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : Gen.iso19111.json.JsonFormat :=
  (Gen.iso19111.json.JsonFormat.with_lines (α := α)) (if options.single_line = true then Gen.iso19111.json.JsonLines.Single else Gen.iso19111.json.JsonLines.Multi)

@[nospecialize] def Gen.projinfo.missing_grids {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (warnings : Gen.projinfo.Warnings) : ((Option String) × Gen.projinfo.Warnings) := Id.run do
  let mut warnings := warnings
  let mut t'1 : (Array Gen.iso19111.factory.GridDescription) := default
  match Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation db Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing with
  | .ok grids =>
    t'1 := grids
  | .error error =>
    let t'3 := Gen.projinfo.Warnings.push (α := α) warnings ("Error in gridsNeeded(): " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))
    warnings := t'3
    return (none, warnings)
  let grids := t'1
  let lines := (grids.filter (fun (grid : Gen.iso19111.factory.GridDescription) => !grid.info.available)).map (fun (grid : Gen.iso19111.factory.GridDescription) => (let (package, url) := (grid.info.package_name, grid.info.url); let place := match (package.isEmpty, url.isEmpty) with | (true, true) => "" | (true, false) => " Can be obtained at " ++ url | (false, true) => " Can be obtained from the " ++ package ++ " package, or on CDN" | (false, false) => " Can be obtained from the " ++ package ++ " package at " ++ url ++ ", or on CDN"; "Grid " ++ grid.short_name ++ " needed but not found on the system." ++ place))
  return (if (!lines.isEmpty) then some (Rs.join lines "\n") else none, warnings)

@[nospecialize] def Gen.projinfo.export_label {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) : String :=
  match dialect with | Gen.projinfo.Dialect.Proj => "PROJ string" | Gen.projinfo.Dialect.ProjJson => "PROJJSON" | Gen.projinfo.Dialect.Sql => "SQL" | Gen.projinfo.Dialect.Wkt2_2015 => "WKT2:2015" | Gen.projinfo.Dialect.Wkt2_2019 => "WKT2:2019" | Gen.projinfo.Dialect.Wkt1Gdal => "WKT1:GDAL" | Gen.projinfo.Dialect.Wkt1Esri => "WKT1:ESRI"

@[nospecialize] def Gen.projinfo.output_block {α : Type} [Num α] (dialect : Gen.projinfo.Dialect) (header : String) (exported : (Except String (Option String))) (options : (Gen.projinfo.Options α)) (warnings : Gen.projinfo.Warnings) : ((Option String) × Gen.projinfo.Warnings) := Id.run do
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

@[nospecialize] def Gen.projinfo.proj_lines {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : Gen.iso19111.pipeline.ProjLines :=
  if options.single_line = true then Gen.iso19111.pipeline.ProjLines.Single else Gen.iso19111.pipeline.ProjLines.Multi

@[nospecialize] def Gen.projinfo.proj_based_text {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option String) := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Conversion conversion := operation
    | return none
  if ((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isSome = true) ∨ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isSome = true) then
    return none
  return Option.map (fun (x__ : String) => x__) (Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion))

@[nospecialize] def Gen.projinfo.proj_text {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except String (Option String)) :=
  (let t'1 := object; match t'1 with | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Engineering _) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.DerivedProjected _) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Temporal _) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Parametric _) => .ok none | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Derived crs) => (if ((match Gen.iso19111.niche.DerivedCRS.kind (α := α) crs with | Gen.iso19111.niche.DerivedKind.Engineering | Gen.iso19111.niche.DerivedKind.Parametric | Gen.iso19111.niche.DerivedKind.Temporal => true | _ => false) = true) then (.ok none) else (match t'1 with | Gen.iso19111.factory.AuthorityObject.Crs crs => Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map some (Gen.iso19111.model.Crs.export_to_proj_string (α := α) (Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible (α := α) crs db))) | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid => .ok (some (Gen.iso19111.model.Ellipsoid.export_to_proj_string (α := α) ellipsoid)) | Gen.iso19111.factory.AuthorityObject.Operation operation => (match (Gen.projinfo.proj_based_text (α := α)) operation with | some text => .ok (some text) | none => Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map some (Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db lines))) | _ => .ok none)) | _ => (match t'1 with | Gen.iso19111.factory.AuthorityObject.Crs crs => Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map some (Gen.iso19111.model.Crs.export_to_proj_string (α := α) (Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible (α := α) crs db))) | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid => .ok (some (Gen.iso19111.model.Ellipsoid.export_to_proj_string (α := α) ellipsoid)) | Gen.iso19111.factory.AuthorityObject.Operation operation => (match (Gen.projinfo.proj_based_text (α := α)) operation with | some text => .ok (some text) | none => Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map some (Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db lines))) | _ => .ok none))

@[nospecialize] def Gen.projinfo.sql_text {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (options : (Gen.projinfo.Options α)) : (Except String String) := do
  let some (authority, code) := options.output_id
    | throw "--output-id AUTH:CODE must be specified"
  let allowed := if options.authorities.isEmpty = true then #["EPSG", "PROJ"] else options.authorities
  let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") ((Gen.iso19111.insert.insert_statements (α := α)) db object authority code Gen.iso19111.insert.ComponentCodes.FromParentCode allowed)
  let statements := t'2
  return Rs.join statements "\n"

@[nospecialize] def Gen.projinfo.wkt {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (options : (Gen.projinfo.Options α)) (convention : Gen.iso19111.wkt.WktConvention) : (Except String String) := do
  let mut formatter := Gen.iso19111.wkt.WktFormatter.with_database (α := α) ((Gen.iso19111.wkt.WktFormatter.create (α := α)) convention) db
  if options.single_line = true then
    let (t'1, t'2) := Gen.iso19111.wkt.WktFormatter.set_lines (α := α) formatter Gen.iso19111.wkt.WktLines.Single
    formatter := t'2
  let mut t'3 : (Except Gen.iso19111.model.FactoryError String) := default
  match object with
  | Gen.iso19111.factory.AuthorityObject.Crs crs =>
    let t'7 := Gen.iso19111.model.Crs.export_to_wkt (α := α) crs formatter
    match t'7 with
    | .ok (t'5, t'6) =>
      formatter := t'6
    | .error _ => pure ()
    t'3 := Except.map (fun x => x.1) t'7
  | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid =>
    let t'11 := Gen.iso19111.model.Ellipsoid.export_to_wkt (α := α) ellipsoid formatter
    match t'11 with
    | .ok (t'9, t'10) =>
      formatter := t'10
    | .error _ => pure ()
    t'3 := Except.map (fun x => x.1) t'11
  | Gen.iso19111.factory.AuthorityObject.Datum datum =>
    let t'15 := Gen.iso19111.model.Datum.export_to_wkt (α := α) datum formatter
    match t'15 with
    | .ok (t'13, t'14) =>
      formatter := t'14
    | .error _ => pure ()
    t'3 := Except.map (fun x => x.1) t'15
  | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble =>
    let t'19 := Gen.iso19111.model.DatumEnsemble.export_to_wkt (α := α) ensemble formatter
    match t'19 with
    | .ok (t'17, t'18) =>
      formatter := t'18
    | .error _ => pure ()
    t'3 := Except.map (fun x => x.1) t'19
  | Gen.iso19111.factory.AuthorityObject.Operation operation =>
    let t'23 := Gen.iso19111.model.CoordinateOperation.export_to_wkt (α := α) operation formatter
    match t'23 with
    | .ok (t'21, t'22) =>
      formatter := t'22
    | .error _ => pure ()
    t'3 := Except.map (fun x => x.1) t'23
  | _ =>
    throw "cannot write WKT for this object"
  let text := t'3
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") text

@[nospecialize] def Gen.projinfo.render {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (options : (Gen.projinfo.Options α)) (warnings : Gen.projinfo.Warnings) : (Except (String × Gen.projinfo.Warnings) (String × Gen.projinfo.Warnings)) := do
  let mut warnings := warnings
  let mut blocks : (Array String) := #[]
  if (¬ (options.quiet = true)) ∧ ((Gen.iso19111.factory.AuthorityObject.is_deprecated (α := α) object) = true) then
    blocks := blocks.push ((Gen.projinfo.deprecation_notice (α := α)) object db)
  for dialect in options.dialects do
    let exported : (Except String (Option String)) := (let t'1 := dialect; match t'1 with | Gen.projinfo.Dialect.Wkt1Gdal | Gen.projinfo.Dialect.Wkt1Esri => (if (((Gen.projinfo.is_conversion (α := α)) object) = true) then (.ok none) else (match t'1 with | Gen.projinfo.Dialect.Proj => (Gen.projinfo.proj_text (α := α)) object db ((Gen.projinfo.proj_lines (α := α)) options) | Gen.projinfo.Dialect.ProjJson => Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map some (Gen.iso19111.factory.AuthorityObject.export_to_json_with (α := α) object db ((Gen.projinfo.json_format (α := α)) options))) | Gen.projinfo.Dialect.Sql => Except.map some ((Gen.projinfo.sql_text (α := α)) object db options) | Gen.projinfo.Dialect.Wkt2_2015 => Except.map some ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt2_2015) | Gen.projinfo.Dialect.Wkt2_2019 => Except.map some ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt2_2019) | Gen.projinfo.Dialect.Wkt1Gdal => Except.map (fun (text : String) => some (text ++ "\n")) ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt1Gdal) | Gen.projinfo.Dialect.Wkt1Esri => Except.map (fun (text : String) => some (text ++ "\n")) ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt1Esri) | _ => default)) | _ => (match t'1 with | Gen.projinfo.Dialect.Proj => (Gen.projinfo.proj_text (α := α)) object db ((Gen.projinfo.proj_lines (α := α)) options) | Gen.projinfo.Dialect.ProjJson => Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map some (Gen.iso19111.factory.AuthorityObject.export_to_json_with (α := α) object db ((Gen.projinfo.json_format (α := α)) options))) | Gen.projinfo.Dialect.Sql => Except.map some ((Gen.projinfo.sql_text (α := α)) object db options) | Gen.projinfo.Dialect.Wkt2_2015 => Except.map some ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt2_2015) | Gen.projinfo.Dialect.Wkt2_2019 => Except.map some ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt2_2019) | Gen.projinfo.Dialect.Wkt1Gdal => Except.map (fun (text : String) => some (text ++ "\n")) ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt1Gdal) | Gen.projinfo.Dialect.Wkt1Esri => Except.map (fun (text : String) => some (text ++ "\n")) ((Gen.projinfo.wkt (α := α)) object db options Gen.iso19111.wkt.WktConvention.Wkt1Esri) | _ => default))
    let header := (let t'2 := dialect; match t'2 with | Gen.projinfo.Dialect.Proj => (if ((match object with | Gen.iso19111.factory.AuthorityObject.Crs _ => true | _ => false) = true) then "PROJ.4 string:" else (match t'2 with | _ => (Gen.projinfo.dialect_header (α := α)) dialect)) | _ => (match t'2 with | _ => (Gen.projinfo.dialect_header (α := α)) dialect))
    let (t'3, t'4) := Gen.projinfo.output_block (α := α) dialect header exported options warnings
    warnings := t'4
    blocks := blocks ++ t'3.toArray
  match object with
  | Gen.iso19111.factory.AuthorityObject.Operation operation =>
    if (¬ (options.quiet = true)) ∧ ((Gen.projinfo.checks_grids (α := α)) = true) then
      let (t'6, t'7) := Gen.projinfo.missing_grids (α := α) operation db warnings
      warnings := t'7
      blocks := blocks ++ t'6.toArray
  | _ =>
    pure ()
  return (Rs.join blocks "\n\n", warnings)

@[nospecialize] def Gen.projinfo.summary_grid_check {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : (Option Gen.iso19111.factory.GridAvailabilityUse) :=
  if (Gen.projinfo.checks_grids (α := α)) then some (options.grid_check.getD default) else none

@[nospecialize] def Gen.projinfo.without_final_newline {α : Type} [Num α] (text : String) : String :=
  match Rs.stripSuffix text (Rs.pChar '\n') with | some stripped => stripped | none => text

@[nospecialize] def Gen.projinfo.candidates {α : Type} [Num α] (options : (Gen.projinfo.Options α)) (warnings : Gen.projinfo.Warnings) (context : (Option Gen.context.Context)) : (Except (String × Gen.projinfo.Warnings) (String × Gen.projinfo.Warnings)) := do
  let mut warnings := warnings
  let t'1 ← Except.mapError (fun e => (e, warnings)) ((Gen.projinfo.database (α := α)) context)
  let db := t'1
  let source_text := options.source.getD ""
  let target_text := options.target.getD ""
  let (t'2, t'3) ← Except.mapError (fun (e, t'3) => (e, t'3)) (Gen.projinfo.load_side (α := α) db Gen.projinfo.Side.Source options warnings)
  warnings := t'3
  let (source, source_epoch) := t'2
  let (t'4, t'5) ← Except.mapError (fun (e, t'5) => (e, t'5)) (Gen.projinfo.load_side (α := α) db Gen.projinfo.Side.Target options warnings)
  warnings := t'5
  let (target, target_epoch) := t'4
  let epochs := (source_epoch, target_epoch)
  let with_epoch := source_epoch.isSome || target_epoch.isSome
  let (source'6, target'7) := if (options.promote_3d = true) ∨ (with_epoch = true) then (source, target) else ((Gen.projinfo.promote_by_name (α := α)) db source_text target_text source target)
  let t'8 ← Except.mapError (fun e => (e, warnings)) ((Gen.projinfo.candidate_area (α := α)) db options)
  let area := t'8
  let spatial_test : Gen.projinfo.SpatialTest := options.spatial_test.getD default
  let t'9 ← Except.mapError (fun e => (e, warnings)) ((Gen.projinfo.candidate_operations (α := α)) db (source'6, target'7) epochs options area spatial_test)
  let operations := t'9
  let mut note : String := ""
  if options.spatial_test.isNone = true then
    match (Gen.projinfo.candidate_operations (α := α)) db (source'6, target'7) epochs options area Gen.projinfo.SpatialTest.Intersects with
    | .ok partial' =>
      if (Int.ofNat partial'.size) > (Int.ofNat operations.size) then
        note := "Note: using '--spatial-test intersects' would bring more results (" ++ (toString (Int.ofNat partial'.size)) ++ ")\n"
      else
        let t'10 := (partial', operations)
        let (part__11, part__12) := t'10
        if ((part__11.size = 1)) ∧ ((part__12.size = 1)) then
          let only := Rs.idx part__11 0
          let first := Rs.idx part__12 0
          if (Gen.iso19111.model.CoordinateOperation.name (α := α) only) ≠ (Gen.iso19111.model.CoordinateOperation.name (α := α) first) then
            note := "Note: using '--spatial-test intersects' would bring more relevant results.\n"
        else
          match t'10 with
          | _ =>
            pure ()
    | _ =>
      pure ()
  if (options.quiet = true) ∧ (¬ (operations.isEmpty = true)) then
    let first := Gen.iso19111.factory.AuthorityObject.Operation (Rs.idx operations (0 : Int))
    let t'15 := Gen.projinfo.render (α := α) first db options warnings
    match t'15 with
    | .ok (t'13, t'14) =>
      warnings := t'14
    | .error (_, t'14) =>
      warnings := t'14
    let t'16 ← Except.mapError (fun e => (e, warnings)) (Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'15))
    return (t'16, warnings)
  let grid_check := (Gen.projinfo.summary_grid_check (α := α)) options
  let mut out := "Candidate operations found: " ++ (toString (Int.ofNat operations.size)) ++ "\n" ++ note
  for (index, operation) in operations.mapIdx fun k x => ((k : Int), x) do
    let heading := (Gen.projinfo.operation_heading (α := α)) db operation grid_check
    if options.summary = true then
      out := out ++ (heading ++ "\n")
      continue
    if index > (0 : Int) then
      out := out.push '\n'
    let object := Gen.iso19111.factory.AuthorityObject.Operation operation
    let (t'17, t'18) ← Except.mapError (fun (e, t'18) => (e, t'18)) (Gen.projinfo.render (α := α) object db options warnings)
    warnings := t'18
    out := out ++ ("-------------------------------------\nOperation No. " ++ (toString (index + (1 : Int))) ++ ":\n\n" ++ heading ++ "\n\n" ++ t'17 ++ "\n")
  return ((Gen.projinfo.without_final_newline (α := α)) out, warnings)

@[nospecialize] def Gen.projinfo.completion_phrase {α : Type} [Num α] (args : (Array String)) : String := Id.run do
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

@[nospecialize] def Gen.projinfo.crs_infos {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Except String (Array (Gen.iso19111.factory.CrsInfo α))) := do
  if ¬ (authority.isEmpty = true) then
    return (← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.AuthorityFactory.get_crs_info_list (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority)))
  let mut all : (Array (Gen.iso19111.factory.CrsInfo α)) := #[]
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.DatabaseContext.authorities (α := α) db)
  for name in t'1 do
    let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.AuthorityFactory.get_crs_info_list (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db name))
    all := all ++ t'2
  return all

@[nospecialize] def Gen.projinfo.escape_space {α : Type} [Num α] (text : String) : String :=
  Rs.replace text (Rs.pChar ' ') "\\ "

@[nospecialize] def Gen.projinfo.cut_at_dash {α : Type} [Num α] (text : String) : String :=
  match Rs.find text (Rs.pStr " -") with | some pos => Rs.sliceStr text 0 pos | none => text

@[nospecialize] def Gen.projinfo.vertical_suggestions {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (horizontal : String) : (Except String String) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") horizontal #[Gen.iso19111.factory.ObjectType.Geographic2dCrs, Gen.iso19111.factory.ObjectType.ProjectedCrs, Gen.iso19111.factory.ObjectType.EngineeringCrs] Gen.iso19111.factory.NameMatch.Approximate (2 : Int))
  let candidates := t'1
  let some (Gen.iso19111.factory.AuthorityObject.Crs crs) := Rs.getO candidates 0
    | return ""
  let t'2 := Gen.iso19111.model.Crs.domains (α := α) crs
  if ¬ ((t'2.size = 1)) then
    return ""
  let domain := Rs.idx t'2 0
  if (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) domain).isNone = true then
    return ""
  let vertical_authority : String := (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0)).getD default
  let horizontal_area : String := (Option.map (Gen.projinfo.cut_at_dash (α := α)) (Gen.iso19111.model.ObjectDomain.description (α := α) domain)).getD default
  let infos : (Array (Gen.iso19111.factory.CrsInfo α)) := ((Gen.projinfo.crs_infos (α := α)) db vertical_authority).toOption.getD default
  let mut words : (Array String) := #[]
  for attempt in Rs.rangeI (0 : Int) (2 : Int) do
    if ¬ (words.isEmpty = true) then
      break
    for info in infos do
      if (((info.deprecated = true) ∨ (info.west_lon.isNone = true)) ∨ (info.type_name ≠ "vertical")) ∨ ((Rs.startsWith info.name (Rs.pStr "EPSG example")) = true) then
        continue
      let area := (Gen.projinfo.cut_at_dash (α := α)) info.area_name
      let matches' := (let t'3 := attempt; match t'3 with | 0 => (if (¬ (horizontal_area.isEmpty = true)) then (decide (area = horizontal_area)) else (match t'3 with | 1 => decide (area = "World.") | _ => false)) | _ => (match t'3 with | 1 => decide (area = "World.") | _ => false))
      if matches' = true then
        words := words.push ((Gen.projinfo.escape_space (α := α)) info.name)
  if words.isEmpty = true then
    return ""
  return (Rs.join words " ") ++ "\n"

@[nospecialize] def Gen.projinfo.complete_shell {α : Type} [Num α] (args : (Array String)) (context : (Option Gen.context.Context)) : (Except String String) := do
  let KNOWN_OPTIONS : (Array String) := #["-o", "-k", "--summary", "-q", "--area", "--bbox",
    "--spatial-test", "--crs-extent-use", "--grid-check", "--pivot-crs", "--show-superseded", "--hide-ballpark",
    "--accuracy", "--allow-ellipsoidal-height-as-vertical-crs", "--boundcrs-to-wgs84", "--authority", "--main-db-path", "--aux-db-path",
    "--identify", "--3d", "--output-id", "--c-ify", "--single-line", "--searchpaths",
    "--remote-data", "--list-crs", "--dump-db-structure", "-s", "--s_epoch", "-t",
    "--t_epoch"]
  if (args.any (fun (x__ : String) => x__.isEmpty)) = true then
    return ""
  let t'1 ← (Gen.projinfo.database (α := α)) context
  let db := t'1
  let authorities : (Unit → (Array String)) := fun (_ : Unit) => (Gen.iso19111.factory.DatabaseContext.authorities (α := α) db).toOption.getD default
  let line := fun (words : (Array String)) => (Rs.join words " ") ++ "\n"
  let some last := args.back?
    | let words := (authorities ()).map (fun (authority : String) => authority ++ ":")
      return line words
  let option_is := fun (option : String) => (decide (last = option)) || ((decide ((Int.ofNat args.size) ≥ (2 : Int))) && (decide ((Rs.idx args ((Int.ofNat args.size) - (2 : Int))) = option)))
  let mut words : (Array String) := #[]
  if (((Int.ofNat args.size) = (1 : Int)) ∧ (¬ ((Rs.startsWith last (Rs.pChar '-')) = true))) ∧ (¬ ((Rs.contains last (Rs.pChar ':')) = true)) then
    words := words ++ (((authorities ()).filter (fun (authority : String) => Rs.startsWith authority (Rs.pStr last))).map (fun (authority : String) => authority ++ ":"))
  if (option_is "-k") = true then
    return "crs operation datum ensemble ellipsoid\n"
  if (option_is "-o") = true then
    let text := if (Rs.startsWith last (Rs.pStr "WKT1:")) = true then "GDAL ESRI" else (if (Rs.startsWith last (Rs.pStr "WKT2:")) = true then "2019 2015" else "all PROJ WKT2:2019 WKT2:2015 WKT1:GDAL WKT1:ESRI PROJJSON SQL")
    return text ++ "\n"
  if (option_is "--spatial-test") = true then
    return "contains intersects\n"
  if (option_is "--crs-extent-use") = true then
    return "none both intersection smallest\n"
  if (option_is "--grid-check") = true then
    return "none discard_missing sort known_available\n"
  if (option_is "--pivot-crs") = true then
    if (Rs.endsWith last (Rs.pChar ':')) = true then
      return ""
    let mut pivots := #["always", "if_no_direct_transformation", "never"]
    pivots := pivots ++ ((authorities ()).map (fun (authority : String) => authority ++ ":"))
    return line pivots
  if (Rs.startsWith last (Rs.pChar '-')) = true then
    if (KNOWN_OPTIONS.contains last) = true then
      return ""
    let options := KNOWN_OPTIONS.map (fun (option : String) => option)
    return line options
  match Rs.find last (Rs.pChar ':') with
  | some colon =>
    let authority := Rs.sliceStr last 0 colon
    let code_start := Rs.sliceStr last (colon + (1 : Int)) (Rs.slen last)
    let mut suggestions : (Array String) := #[]
    let mut code : String := ""
    for info in ((Gen.projinfo.crs_infos (α := α)) db authority).toOption.getD default do
      if (¬ (info.deprecated = true)) ∧ ((code_start.isEmpty = true) ∨ ((Rs.startsWith info.code (Rs.pStr code_start)) = true)) then
        if suggestions.isEmpty = true then
          code := info.code
        suggestions := suggestions.push (info.code ++ " -- " ++ info.name)
    if (Int.ofNat suggestions.size) = (1 : Int) then
      suggestions := #[code]
    let escaped := suggestions.map (fun (text : String) => (Gen.projinfo.escape_space (α := α)) text)
    return line escaped
  | _ =>
    pure ()
  let last_arg := (Gen.projinfo.completion_phrase (α := α)) args
  for authority in #["EPSG", ""] do
    for info in ((Gen.projinfo.crs_infos (α := α)) db authority).toOption.getD default do
      if (info.deprecated = true) ∨ (¬ ((Rs.startsWith info.name (Rs.pStr last_arg)) = true)) then
        continue
      let mut name := info.name
      if (last = "+") ∨ (last = "/") then
        match Rs.find name (Rs.pStr last) with
        | some pos =>
          if (Rs.getO (Rs.bytes name) (pos + (1 : Int))) = (some (32 : Int)) then
            name := Rs.sliceStr name (pos + (2 : Int)) (Rs.slen name)
        | _ =>
          pure ()
      words := words.push ((Gen.projinfo.escape_space (α := α)) name)
    if ¬ (words.isEmpty = true) then
      return line words
  match Rs.find last_arg (Rs.pStr " +") with
  | some pos =>
    let horizontal := Rs.sliceStr last_arg 0 pos
    return ((Gen.projinfo.vertical_suggestions (α := α)) db horizontal).toOption.getD default
  | _ =>
    pure ()
  return ""

@[nospecialize] def Gen.projinfo.INPUT {α : Type} [Num α] : String :=
  "input string"

@[nospecialize] def Gen.projinfo.create_crs {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) : (Except String (Gen.iso19111.factory.AuthorityObject α)) :=
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text ((Gen.projinfo.reason (α := α)) error)) (Except.map Gen.iso19111.factory.AuthorityObject.Crs ((Gen.iso19111.json.create_from_user_input (α := α)) text db))

@[nospecialize] def Gen.projinfo.described {α : Type} [Num α] (object : (Gen.iso19111.json.UserObject α)) : (Except String (Gen.iso19111.factory.AuthorityObject α)) := do
  let mut t'1 : (Gen.iso19111.factory.AuthorityObject α) := default
  match object with
  | Gen.iso19111.json.UserObject.Crs crs =>
    t'1 := Gen.iso19111.factory.AuthorityObject.Crs crs
  | Gen.iso19111.json.UserObject.GeodeticDatum datum =>
    t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic datum)
  | Gen.iso19111.json.UserObject.VerticalDatum datum =>
    t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical datum)
  | Gen.iso19111.json.UserObject.EngineeringDatum datum =>
    t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering datum)
  | Gen.iso19111.json.UserObject.Ensemble ensemble =>
    t'1 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble
  | Gen.iso19111.json.UserObject.PrimeMeridian meridian =>
    t'1 := Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian
  | Gen.iso19111.json.UserObject.Ellipsoid ellipsoid =>
    t'1 := Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid
  | Gen.iso19111.json.UserObject.Operation operation =>
    t'1 := Gen.iso19111.factory.AuthorityObject.Operation operation
  | Gen.iso19111.json.UserObject.ParametricDatum _ | Gen.iso19111.json.UserObject.TemporalDatum _ | Gen.iso19111.json.UserObject.CoordinateMetadata _ =>
    throw "this kind of object is not described"
  return t'1

@[nospecialize] def Gen.projinfo.name_like {α : Type} [Num α] (text : String) : Bool :=
  ((!(Rs.contains text (Rs.pAny #[':', '{', '=']))) && (!((Gen.iso19111.json.opens_as_wkt (α := α)) (Rs.trimStart text)))) && (!(Rs.startsWith (Rs.trimStart text) (Rs.pChar '+')))

@[nospecialize] def Gen.projinfo.OTHER_NAME_TYPES {α : Type} [Num α] : (Array Gen.iso19111.factory.ObjectType) :=
  #[Gen.iso19111.factory.ObjectType.Ellipsoid, Gen.iso19111.factory.ObjectType.Datum, Gen.iso19111.factory.ObjectType.DatumEnsemble, Gen.iso19111.factory.ObjectType.CoordinateOperation]

inductive Gen.projinfo.Ties where
  | Name
  | Dimension
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.Ties.toIdx : Gen.projinfo.Ties → Int
  | .Name => 0
  | .Dimension => 1

@[nospecialize] def Gen.projinfo.geographic_axes {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : (Option Int) :=
  match object with | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Geographic crs) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)).size) | _ => none

@[nospecialize] def Gen.projinfo.settle {α : Type} [Num α] (found : (Array (Gen.iso19111.factory.AuthorityObject α))) (text : String) (ties : Gen.projinfo.Ties) : (Except String (Option (Gen.iso19111.factory.AuthorityObject α))) := do
  if (Int.ofNat found.size) ≤ (1 : Int) then
    return Rs.getO found 0
  if ties = Gen.projinfo.Ties.Dimension then
    for dimension in #[(2 : Int), (3 : Int)] do
      match found.find? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => decide (((Gen.projinfo.geographic_axes (α := α)) object) = (some dimension))) with
      | some object =>
        return some object
      | _ =>
        pure ()
  match found.find? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.factory.AuthorityObject.name (α := α) object) text) with
  | some object =>
    return some object
  | _ =>
    pure ()
  let mut message := "several objects matching this name: "
  for (index, object) in found.mapIdx fun k x => ((k : Int), x) do
    if (Rs.slen message) > (200 : Int) then
      message := message ++ ", ..."
      break
    if index > (0 : Int) then
      message := message ++ ", "
    message := message ++ (Gen.iso19111.factory.AuthorityObject.name (α := α) object)
  throw message

@[nospecialize] def Gen.projinfo.search_default {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) : (Except String (Option (Gen.iso19111.factory.AuthorityObject α))) := do
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db ""
  let passes := if (Rs.slen text) ≤ (4 : Int) then (2 : Int) else (4 : Int)
  for pass in Rs.rangeI (0 : Int) passes do
    let approximate := decide (pass ≥ (2 : Int))
    let mode := if approximate = true then Gen.iso19111.factory.NameMatch.Approximate else Gen.iso19111.factory.NameMatch.Exact
    let (types, ties) := if (Int.tmod pass (2 : Int)) = (0 : Int) then (#[Gen.iso19111.factory.ObjectType.Crs], Gen.projinfo.Ties.Dimension) else ((Gen.projinfo.OTHER_NAME_TYPES (α := α) : (Array Gen.iso19111.factory.ObjectType)), Gen.projinfo.Ties.Name)
    let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) factory text types mode (10 : Int))
    let found := t'1
    let t'2 ← (Gen.projinfo.settle (α := α)) found text ties
    match t'2 with
    | some object =>
      if (¬ (approximate = true)) ∨ ((Rs.slen (Gen.iso19111.factory.AuthorityObject.name (α := α) object)) < ((2 : Int) * (Rs.slen text))) then
        return some object
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.projinfo.create_default {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) : (Except String (Gen.iso19111.factory.AuthorityObject α)) := do
  match (Gen.iso19111.json.proj_based_operation_of_text (α := α)) text with
  | some operation =>
    return (← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text ((Gen.projinfo.reason (α := α)) error)) (Except.map Gen.iso19111.factory.AuthorityObject.Operation operation))
  | _ =>
    pure ()
  if ((((Gen.projinfo.looks_like_json (α := α)) text) = true) ∨ (((Gen.iso19111.json.opens_as_wkt (α := α)) text) = true)) ∨ ((Rs.startsWith text (Rs.pStr "urn:ogc:def:")) = true) then
    return (← Except.mapError (fun (error : String) => (Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text error) ((Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.projinfo.reason (α := α)) error) ((Gen.iso19111.json.create_object_from_user_input (α := α)) text db)).bind (Gen.projinfo.described (α := α))))
  let t'1 := (Gen.iso19111.json.create_from_user_input (α := α)) text db
  match t'1 with
  | .ok crs =>
    return Gen.iso19111.factory.AuthorityObject.Crs crs
  | .error _ =>
    if (((Gen.projinfo.name_like (α := α)) text) = true) then
      let t'2 ← Except.mapError (fun (list : String) => (Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text list) ((Gen.projinfo.search_default (α := α)) db text)
      Rs.okOr t'2 ((Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text "unrecognized format / unknown name")
    else
      match t'1 with
      | .error error =>
        throw ((Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text ((Gen.projinfo.reason (α := α)) error))
      | _ =>
        throw default
  | _ =>
    match t'1 with
    | .error error =>
      throw ((Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text ((Gen.projinfo.reason (α := α)) error))
    | _ =>
      throw default

@[nospecialize] def Gen.projinfo.looks_like_wkt {α : Type} [Num α] (text : String) : Bool := Id.run do
  let some (keyword, _) := Rs.splitOnce (Rs.trimStart text) (Rs.pChar '[')
    | return false
  let keyword'1 := Rs.trimEnd keyword
  return (!keyword'1.isEmpty) && ((Rs.chars keyword'1).all (fun (ch : Char) => (Rs.isAlpha (Rs.cp ch)) || (decide (ch = '_'))))

@[nospecialize] def Gen.projinfo.named_object {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) (kind : Gen.projinfo.ObjectKind) : (Except String (Gen.iso19111.factory.AuthorityObject α)) := do
  let object_type := match kind with | Gen.projinfo.ObjectKind.Crs => Gen.iso19111.factory.ObjectType.Crs | Gen.projinfo.ObjectKind.Operation => Gen.iso19111.factory.ObjectType.CoordinateOperation | Gen.projinfo.ObjectKind.Ellipsoid => Gen.iso19111.factory.ObjectType.Ellipsoid | Gen.projinfo.ObjectKind.Datum => Gen.iso19111.factory.ObjectType.Datum | Gen.projinfo.ObjectKind.Ensemble => Gen.iso19111.factory.ObjectType.DatumEnsemble
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db ""
  for mode in #[Gen.iso19111.factory.NameMatch.Exact, Gen.iso19111.factory.NameMatch.Approximate] do
    let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) factory text #[object_type] mode (10 : Int))
    let found := t'1
    let t'2 ← Except.mapError (fun (list : String) => "input string: " ++ list) ((Gen.projinfo.settle (α := α)) found text Gen.projinfo.Ties.Name)
    match t'2 with
    | some object =>
      return object
    | _ =>
      pure ()
  throw ("input string: " ++ text ++ ": no matching object")

@[nospecialize] def Gen.projinfo.operation_object {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) : (Except String (Gen.iso19111.factory.AuthorityObject α)) := do
  if (((Gen.projinfo.looks_like_json (α := α)) text) = true) ∨ (((Gen.iso19111.json.opens_as_wkt (α := α)) text) = true) then
    return (← (Gen.projinfo.create_default (α := α)) db text)
  let tokens := Rs.split text (Rs.pChar ':')
  let t'1 := tokens
  let part__2 := t'1
  if ((part__2.size = 2)) then
    let authority := Rs.idx part__2 0
    let code := Rs.idx part__2 1
    return (← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text ((Gen.projinfo.reason (α := α)) error)) (Except.map Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code Gen.iso19111.factory.AlternativeGridNames.Proj)))
  else
    match t'1 with
    | _ =>
      pure ()
  if (Rs.contains text (Rs.pAny #[':', '='])) = true then
    return (← (Gen.projinfo.create_default (α := α)) db text)
  (Gen.projinfo.named_object (α := α)) db text Gen.projinfo.ObjectKind.Operation

@[nospecialize] def Gen.projinfo.build_object {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (text : String) (kind : (Option Gen.projinfo.ObjectKind)) : (Except String (Gen.iso19111.factory.AuthorityObject α)) := do
  let t'1 := kind
  match t'1 with
  | some Gen.projinfo.ObjectKind.Operation =>
    (Gen.projinfo.operation_object (α := α)) db text
  | some part__3 =>
    if (((match part__3 with | Gen.projinfo.ObjectKind.Ellipsoid => true | _ => false) = true) ∨ ((match part__3 with | Gen.projinfo.ObjectKind.Datum => true | _ => false) = true) ∨ ((match part__3 with | Gen.projinfo.ObjectKind.Ensemble => true | _ => false) = true)) then
      let kind'5 := part__3
      let tokens := Rs.split text (Rs.pChar ':')
      let t'6 := tokens
      let part__7 := t'6
      if ((part__7.size = 2)) then
        let authority := Rs.idx part__7 0
        let code := Rs.idx part__7 1
        let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority
        let object := match kind'5 with | Gen.projinfo.ObjectKind.Ellipsoid => Except.map Gen.iso19111.factory.AuthorityObject.Ellipsoid (Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) factory code) | Gen.projinfo.ObjectKind.Datum => Except.map Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.factory.AuthorityFactory.create_datum (α := α) factory code) | _ => Except.map Gen.iso19111.factory.AuthorityObject.DatumEnsemble (Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code)
        return (← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text ((Gen.projinfo.reason (α := α)) error)) object)
      else
        match t'6 with
        | _ =>
          pure ()
      if (Rs.contains text (Rs.pChar ':')) = true then
        return (← (Gen.projinfo.create_crs (α := α)) db text)
      (Gen.projinfo.named_object (α := α)) db text kind'5
    else
      match t'1 with
      | some Gen.projinfo.ObjectKind.Crs =>
        if ((¬ ((Rs.contains text (Rs.pChar ':')) = true)) ∧ (¬ (((Gen.projinfo.looks_like_wkt (α := α)) text) = true))) then
          (Gen.projinfo.named_object (α := α)) db text Gen.projinfo.ObjectKind.Crs
        else
          match t'1 with
          | some _ =>
            (Gen.projinfo.create_crs (α := α)) db text
          | none =>
            (Gen.projinfo.create_default (α := α)) db text
          | _ =>
            throw default
      | _ =>
        match t'1 with
        | some _ =>
          (Gen.projinfo.create_crs (α := α)) db text
        | none =>
          (Gen.projinfo.create_default (α := α)) db text
        | _ =>
          throw default
  | _ =>
    match t'1 with
    | some Gen.projinfo.ObjectKind.Crs =>
      if ((¬ ((Rs.contains text (Rs.pChar ':')) = true)) ∧ (¬ (((Gen.projinfo.looks_like_wkt (α := α)) text) = true))) then
        (Gen.projinfo.named_object (α := α)) db text Gen.projinfo.ObjectKind.Crs
      else
        match t'1 with
        | some _ =>
          (Gen.projinfo.create_crs (α := α)) db text
        | none =>
          (Gen.projinfo.create_default (α := α)) db text
        | _ =>
          throw default
    | _ =>
      match t'1 with
      | some _ =>
        (Gen.projinfo.create_crs (α := α)) db text
      | none =>
        (Gen.projinfo.create_default (α := α)) db text
      | _ =>
        throw default

@[nospecialize] def Gen.projinfo.wkt_lines {α : Type} [Num α] (options : (Gen.projinfo.Options α)) : Gen.iso19111.wkt.WktLines :=
  if options.single_line = true then Gen.iso19111.wkt.WktLines.Single else Gen.iso19111.wkt.WktLines.Multi

@[nospecialize] def Gen.projinfo.render_metadata {α : Type} [Num α] (metadata : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (options : (Gen.projinfo.Options α)) (warnings : Gen.projinfo.Warnings) : (String × Gen.projinfo.Warnings) := Id.run do
  let mut warnings := warnings
  let mut blocks : (Array String) := #[]
  for dialect in options.dialects do
    let mut t'1 : (Option Gen.iso19111.wkt.WktConvention) := default
    match dialect with
    | Gen.projinfo.Dialect.Proj | Gen.projinfo.Dialect.Sql =>
      continue
    | Gen.projinfo.Dialect.ProjJson =>
      t'1 := none
    | Gen.projinfo.Dialect.Wkt2_2015 =>
      t'1 := some Gen.iso19111.wkt.WktConvention.Wkt2_2015
    | Gen.projinfo.Dialect.Wkt2_2019 =>
      t'1 := some Gen.iso19111.wkt.WktConvention.Wkt2_2019
    | Gen.projinfo.Dialect.Wkt1Gdal =>
      t'1 := some Gen.iso19111.wkt.WktConvention.Wkt1Gdal
    | Gen.projinfo.Dialect.Wkt1Esri =>
      t'1 := some Gen.iso19111.wkt.WktConvention.Wkt1Esri
    let convention := t'1
    let mut t'8 : (Except Gen.iso19111.model.FactoryError String) := default
    match convention with
    | some convention'9 =>
      let mut formatter := Gen.iso19111.wkt.WktFormatter.with_database (α := α) ((Gen.iso19111.wkt.WktFormatter.create (α := α)) convention'9) db
      let (t'11, t'12) := Gen.iso19111.wkt.WktFormatter.set_lines (α := α) formatter ((Gen.projinfo.wkt_lines (α := α)) options)
      formatter := t'12
      let t'15 := Gen.iso19111.coordinate_metadata.CoordinateMetadata.export_to_wkt (α := α) metadata formatter
      match t'15 with
      | .ok (t'13, t'14) =>
        formatter := t'14
      | .error _ => pure ()
      t'8 := Except.map (fun x => x.1) t'15
    | none =>
      t'8 := Gen.iso19111.json.UserObject.export_to_json (α := α) (Gen.iso19111.json.UserObject.CoordinateMetadata metadata) db ((Gen.projinfo.json_format (α := α)) options)
    let exported := t'8
    let (t'17, t'18) := Gen.projinfo.output_block (α := α) dialect ((Gen.projinfo.dialect_header (α := α)) dialect) (Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map some exported)) options warnings
    warnings := t'18
    blocks := blocks ++ t'17.toArray
  return (Rs.join blocks "\n\n", warnings)

@[nospecialize] def Gen.projinfo.describe {α : Type} [Num α] (options : (Gen.projinfo.Options α)) (text : String) (warnings : Gen.projinfo.Warnings) (context : (Option Gen.context.Context)) : (Except (String × Gen.projinfo.Warnings) (String × Gen.projinfo.Warnings)) := do
  let mut warnings := warnings
  let t'1 ← Except.mapError (fun e => (e, warnings)) ((Gen.projinfo.database (α := α)) context)
  let db := t'1
  let mut read : (Option (Gen.iso19111.factory.AuthorityObject α)) := none
  if (match options.kind with | none | some Gen.projinfo.ObjectKind.Crs => true | _ => false) = true then
    let failed := fun (error : String) => (Gen.projinfo.unreadable (α := α)) (Gen.projinfo.INPUT (α := α) : String) text error
    let mut dated : (Option (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := none
    let (t'2, t'3) := Gen.projinfo.read_wkt (α := α) db text options warnings
    warnings := t'3
    match t'2 with
    | some object =>
      let t'4 ← Except.mapError (fun e => (e, warnings)) (Except.mapError failed object)
      match t'4 with
      | Gen.iso19111.json.UserObject.CoordinateMetadata metadata =>
        dated := some metadata
      | other =>
        let t'5 ← Except.mapError (fun e => (e, warnings)) (Except.mapError failed ((Gen.projinfo.described (α := α)) other))
        read := some t'5
    | none =>
      let t'6 ← Except.mapError (fun e => (e, warnings)) (Except.mapError failed ((Gen.projinfo.read_dated (α := α)) db text))
      dated := t'6
    match dated with
    | some metadata =>
      let metadata'8 := (Gen.projinfo.promoted_metadata (α := α)) db metadata options
      let (t'9, t'10) := Gen.projinfo.render_metadata (α := α) metadata'8 db options warnings
      warnings := t'10
      return (t'9, warnings)
    | _ =>
      pure ()
  let mut t'12 : (Gen.iso19111.factory.AuthorityObject α) := default
  match read with
  | some object =>
    t'12 := object
  | none =>
    let t'15 ← Except.mapError (fun e => (e, warnings)) ((Gen.projinfo.build_object (α := α)) db text options.kind)
    t'12 := t'15
  let object := t'12
  let object'16 := match object with | Gen.iso19111.factory.AuthorityObject.Crs crs => Gen.iso19111.factory.AuthorityObject.Crs ((Gen.projinfo.build_crs (α := α)) db crs options) | other => other
  let t'19 := Gen.projinfo.render (α := α) object'16 db options warnings
  match t'19 with
  | .ok (t'17, t'18) =>
    warnings := t'18
  | .error (_, t'18) =>
    warnings := t'18
  let t'20 ← Except.mapError (fun e => (e, warnings)) (Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'19))
  return (t'20, warnings)

inductive Gen.projinfo.Scope (α : Type) where
  | Anywhere
  | Extent (f0 : (Option (Gen.iso19111.model.BoundingBox α)))
  | AreaName (f0 : String)
deriving Inhabited

@[nospecialize] def Gen.projinfo.crs_box {α : Type} [Num α] (info : (Gen.iso19111.factory.CrsInfo α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← info.west_lon
  let t'2 ← info.south_lat
  let t'3 ← info.east_lon
  let t'4 ← info.north_lat
  some ((Gen.iso19111.model.BoundingBox.new (α := α)) t'1 t'2 t'3 t'4)

@[nospecialize] def Gen.projinfo.Scope.admits {α : Type} [Num α] (self : (Gen.projinfo.Scope α)) (info : (Gen.iso19111.factory.CrsInfo α)) (spatial_test : Gen.projinfo.SpatialTest) : Bool := Id.run do
  match self with
  | Gen.projinfo.Scope.Anywhere =>
    return true
  | Gen.projinfo.Scope.Extent filter =>
    let some crs_box := (Gen.projinfo.crs_box (α := α)) info
      | return false
    match (filter, spatial_test) with
    | (none, _) =>
      return true
    | (some extent, Gen.projinfo.SpatialTest.Contains) =>
      return Gen.iso19111.model.BoundingBox.contains (α := α) extent crs_box
    | (some extent, Gen.projinfo.SpatialTest.Intersects) =>
      return Gen.iso19111.model.BoundingBox.intersects (α := α) extent crs_box
  | Gen.projinfo.Scope.AreaName name =>
    return Rs.contains (Rs.lower info.area_name) (Rs.pStr (Rs.lower name))

@[nospecialize] def Gen.projinfo.scope {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (options : (Gen.projinfo.Options α)) : (Except Gen.projinfo.Failure (Gen.projinfo.Scope α)) := do
  match options.bbox with
  | some bbox =>
    let t'2 ← Except.mapError Gen.projinfo.Failure.Usage ((Gen.projinfo.parse_bbox (α := α)) bbox)
    return Gen.projinfo.Scope.Extent (some t'2)
  | _ =>
    pure ()
  let some area := options.area
    | return Gen.projinfo.Scope.Anywhere
  let plain := fun (error : Gen.iso19111.model.FactoryError) => Gen.projinfo.Failure.Plain ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")
  let parts := Rs.split area (Rs.pChar ':')
  if (¬ ((Rs.contains area (Rs.pChar ' ')) = true)) ∧ ((Int.ofNat parts.size) = (2 : Int)) then
    let t'5 ← Except.mapError plain (Gen.iso19111.factory.AuthorityFactory.create_extent (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx parts (0 : Int))) (Rs.idx parts (1 : Int)))
    let domain := t'5
    return Gen.projinfo.Scope.Extent (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) domain)
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db ""
  let t'6 ← Except.mapError plain (Gen.iso19111.factory.AuthorityFactory.list_area_of_use_from_name (α := α) factory area Gen.iso19111.factory.NameMatch.Exact)
  let mut matches' := t'6
  if (Int.ofNat matches'.size) ≠ (1 : Int) then
    let t'7 ← Except.mapError plain (Gen.iso19111.factory.AuthorityFactory.list_area_of_use_from_name (α := α) factory area Gen.iso19111.factory.NameMatch.Approximate)
    matches' := t'7
    if matches'.isEmpty = true then
      throw (Gen.projinfo.Failure.Plain "No area of use matching provided name")
  let t'8 := matches'
  let part__9 := t'8
  if ((part__9.size = 1)) then
    let authority := (Rs.idx part__9 0).1
    let code := (Rs.idx part__9 0).2
    let t'10 ← Except.mapError plain (Gen.iso19111.factory.AuthorityFactory.create_extent (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code)
    let domain := t'10
    return Gen.projinfo.Scope.Extent (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) domain)
  else
    match t'8 with
    | _ =>
      pure ()
  return Gen.projinfo.Scope.AreaName area

@[nospecialize] def Gen.projinfo.list_crs {α : Type} [Num α] (options : (Gen.projinfo.Options α)) (filter : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.projinfo.Failure (Array String)) := do
  let mut allow_deprecated := false
  let mut types : (Array String) := #[]
  for token in (Rs.split filter (Rs.pChar ',')).filter (fun (token : String) => !token.isEmpty) do
    let mut t'1 : (Array String) := default
    match Rs.lower token with
    | "allow_deprecated" =>
      allow_deprecated := true
      t'1 := #[]
    | "geodetic" =>
      t'1 := #["geographic 2D", "geographic 3D", "geocentric"]
    | "geocentric" =>
      t'1 := #["geocentric"]
    | "geographic" =>
      t'1 := #["geographic 2D", "geographic 3D"]
    | "geographic_2d" =>
      t'1 := #["geographic 2D"]
    | "geographic_3d" =>
      t'1 := #["geographic 3D"]
    | "vertical" =>
      t'1 := #["vertical"]
    | "projected" =>
      t'1 := #["projected"]
    | "compound" =>
      t'1 := #["compound"]
    | "engineering" =>
      t'1 := #["engineering"]
    | _ =>
      throw (Gen.projinfo.Failure.Usage ("Unrecognized value for option --list-crs: " ++ token))
    let found := t'1
    types := types ++ found
  let t'13 ← (Gen.projinfo.scope (α := α)) db options
  let scope := t'13
  let authorities := if options.authorities.isEmpty = true then #[""] else options.authorities
  let mut lines : (Array String) := #[]
  for authority in authorities do
    let t'14 ← Except.mapError Gen.projinfo.Failure.Plain ((Gen.projinfo.crs_infos (α := α)) db authority)
    for info in t'14 do
      if (info.deprecated = true) ∧ (¬ (allow_deprecated = true)) then
        continue
      if (¬ (types.isEmpty = true)) ∧ (¬ ((types.contains info.type_name) = true)) then
        continue
      if ¬ ((Gen.projinfo.Scope.admits (α := α) scope info (options.spatial_test.getD default)) = true) then
        continue
      let mut line := info.authority ++ ":" ++ info.code ++ " \"" ++ info.name ++ "\""
      if info.deprecated = true then
        line := line ++ " [deprecated]"
      lines := lines.push line
  return lines

@[nospecialize] def Gen.projinfo.remote_data {α : Type} [Num α] : (Except String String) := do
  let t'1 ← Except.mapError (fun (error : Gen.proj.ProjCreateError) => (Gen.proj.ProjCreateError.fmt (α := α) error "").toOption.getD "") ((Gen.proj.Proj.new (α := α)) "+proj=longlat")
  let proj := t'1
  if (Gen.proj.Proj.network_enabled (α := α) proj) = true then
    let t'2 ← Except.mapError (fun (error : Gen.proj.ProjError) => (Gen.proj.ProjError.fmt (α := α) error "").toOption.getD "") (Gen.proj.Proj.get_url_endpoint (α := α) proj)
    let endpoint := t'2
    return "Status: enabled\nURL: " ++ endpoint
  else
    return "Status: disabled\nReason: not enabled in proj.ini or PROJ_NETWORK=ON not specified"

@[nospecialize] def Gen.projinfo.searchpaths {α : Type} [Num α] : (Array String) := Id.run do
  let .ok proj := (Gen.proj.Proj.new (α := α)) "+proj=longlat"
    | return #[]
  return (Except.map (fun (info : Gen.proj.Info) => ((Rs.split info.searchpath (Rs.pChar (if false = true then ';' else ':'))).filter (fun (path : String) => !path.isEmpty)).map (fun (x__ : String) => x__)) (Gen.proj.Proj.lib_info (α := α) proj)).toOption.getD default

@[nospecialize] def Gen.projinfo.usage {α : Type} [Num α] : String :=
  "usage: projinfo [-o formats] [-q] [--version] EPSG:code\n-o: PROJ, WKT2:2019, PROJJSON, or default (PROJ and WKT2:2019).\nOther dialects (WKT1, WKT2:2015, SQL, all) are an error."

@[nospecialize] def Gen.projinfo.execute {α : Type} [Num α] (args : (Array String)) (warnings : Gen.projinfo.Warnings) (context : (Option Gen.context.Context)) : (Except (Gen.projinfo.Failure × Gen.projinfo.Warnings) (String × Gen.projinfo.Warnings)) := do
  let mut warnings := warnings
  if ((Int.ofNat args.size) ≥ (2 : Int)) ∧ ((Rs.idx args (0 : Int)) = "completion") then
    let t'1 ← Except.mapError (fun e => (e, warnings)) (Except.mapError Gen.projinfo.Failure.Plain (Except.map (fun (text : String) => Rs.trimEndMatches text (Rs.pChar '\n')) ((Gen.projinfo.complete_shell (α := α)) (Rs.slice args (2 : Int) (Int.ofNat args.size)) context)))
    return (t'1, warnings)
  let t'2 ← Except.mapError (fun e => (e, warnings)) (Except.mapError Gen.projinfo.Failure.Usage ((Gen.projinfo.Options.parse (α := α)) args))
  let mut options := t'2
  if options.help = true then
    return (Gen.projinfo.usage (α := α), warnings)
  if options.version = true then
    return ("projinfo: " ++ (Gen.projinfo.RELEASE (α := α) : String), warnings)
  if options.searchpaths = true then
    return (Rs.join (Gen.projinfo.searchpaths (α := α)) "\n", warnings)
  if options.remote_data = true then
    let t'3 ← Except.mapError (fun e => (e, warnings)) (Except.mapError Gen.projinfo.Failure.Plain (Gen.projinfo.remote_data (α := α)))
    return (t'3, warnings)
  if (options.area.isSome = true) ∧ (options.bbox.isSome = true) then
    throw (Gen.projinfo.Failure.Plain "ERROR: --bbox and --area are exclusive", warnings)
  if ((options.dump_db_structure = true) ∧ (options.positional = (1 : Int))) ∧ (¬ (options.format_given = true)) then
    options := ({ options with dialects := #[Gen.projinfo.Dialect.Sql] } : (Gen.projinfo.Options α))
    options := ({ options with quiet := true } : (Gen.projinfo.Options α))
  if ((options.dialects.contains Gen.projinfo.Dialect.Sql) = true) ∧ (options.output_id.isNone = true) then
    if ¬ (options.all = true) then
      throw (Gen.projinfo.Failure.Plain "ERROR: --output-id AUTH:CODE must be specified when SQL output is enabled.", warnings)
    let t'5 := Gen.projinfo.Warnings.push (α := α) warnings "WARNING: SQL output disable since --output-id AUTH:CODE has not been specified."
    warnings := t'5
    options := ({ options with dialects := options.dialects.filter (fun (dialect : Gen.projinfo.Dialect) => decide (dialect ≠ Gen.projinfo.Dialect.Sql)) } : (Gen.projinfo.Options α))
  let mut lines : (Array String) := #[]
  if options.dump_db_structure = true then
    let t'6 ← Except.mapError (fun e => (e, warnings)) (Except.mapError Gen.projinfo.Failure.Plain ((Gen.projinfo.database (α := α)) context))
    let db := t'6
    let t'7 ← Except.mapError (fun e => (e, warnings)) (Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.projinfo.Failure.Plain ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.DatabaseContext.database_structure (α := α) db))
    lines := lines ++ t'7
  match options.list_crs with
  | some filter =>
    let t'9 ← Except.mapError (fun e => (e, warnings)) (Except.mapError Gen.projinfo.Failure.Plain ((Gen.projinfo.database (α := α)) context))
    let db := t'9
    let t'10 ← Except.mapError (fun e => (e, warnings)) ((Gen.projinfo.list_crs (α := α)) options filter db)
    lines := lines ++ t'10
  | _ =>
    pure ()
  if (options.source.isSome = true) ∧ (options.target.isSome = true) then
    let t'14 := Gen.projinfo.candidates (α := α) options warnings context
    match t'14 with
    | .ok (t'12, t'13) =>
      warnings := t'13
    | .error (_, t'13) =>
      warnings := t'13
    let t'15 ← Except.mapError (fun e => (e, warnings)) (Except.mapError Gen.projinfo.Failure.Plain (Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'14)))
    lines := lines.push t'15
  else
    match options.code with
    | some code =>
      if (options.quiet = true) ∧ ((Int.ofNat options.dialects.size) ≠ (1 : Int)) then
        throw (Gen.projinfo.Failure.Usage "-q can only be used with a single output format", warnings)
      let t'19 := Gen.projinfo.describe (α := α) options code warnings context
      match t'19 with
      | .ok (t'17, t'18) =>
        warnings := t'18
      | .error (_, t'18) =>
        warnings := t'18
      let t'20 ← Except.mapError (fun e => (e, warnings)) (Except.mapError Gen.projinfo.Failure.Plain (Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'19)))
      lines := lines.push t'20
    | _ =>
      if ¬ ((options.dump_db_structure = true) ∨ (options.list_crs.isSome = true)) then
        throw (Gen.projinfo.Failure.Usage "missing EPSG code", warnings)
  lines := lines.filter (fun (line : String) => !line.isEmpty)
  return (Rs.join lines "\n", warnings)

@[nospecialize] def Gen.projinfo.command {α : Type} [Num α] (args : (Array String)) (context : (Option Gen.context.Context)) : Gen.projinfo.Report := Id.run do
  let mut collected : Gen.projinfo.Warnings := (default : Gen.projinfo.Warnings)
  let t'3 := Gen.projinfo.execute (α := α) args collected context
  match t'3 with
  | .ok (t'1, t'2) =>
    collected := t'2
  | .error (_, t'2) =>
    collected := t'2
  let result := Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'3)
  let warning_bytes := collected.f0
  let warnings := warning_bytes.map (fun (line : (Array Int)) => Rs.fromUtf8Lossy line)
  match result with
  | .ok output =>
    return ({ output := output, warnings := warnings, warning_bytes := warning_bytes, errors := #[], status := Gen.projinfo.Status.Success } : Gen.projinfo.Report)
  | .error (Gen.projinfo.Failure.Usage message) =>
    return ({ output := "", warnings := warnings, warning_bytes := warning_bytes, errors := #[message, Gen.projinfo.usage (α := α)], status := Gen.projinfo.Status.Failure } : Gen.projinfo.Report)
  | .error (Gen.projinfo.Failure.Plain message) =>
    return ({ output := "", warnings := warnings, warning_bytes := warning_bytes, errors := #[message], status := Gen.projinfo.Status.Failure } : Gen.projinfo.Report)

@[nospecialize] def Gen.projinfo.run_on {α : Type} [Num α] (context : (Option Gen.context.Context)) (args : (Array String)) : Gen.projinfo.Report :=
  (let args'1 := args.map (fun (arg : String) => arg); (Gen.projinfo.command (α := α)) args'1 context)

@[nospecialize] def Gen.projinfo.run {α : Type} [Num α] (args : (Array String)) : Gen.projinfo.Report :=
  (Gen.projinfo.run_on (α := α)) none args

inductive Gen.projinfo.LogLevel where
  | Info
  | Warn
  | Err
deriving Inhabited, Repr, DecidableEq
def Gen.projinfo.LogLevel.toIdx : Gen.projinfo.LogLevel → Int
  | .Info => 0
  | .Warn => 1
  | .Err => 2

@[nospecialize] def Gen.projinfo.STACK_SIZE {α : Type} [Num α] : Int :=
  ((64 : Int) * (1024 : Int)) * (1024 : Int)

@[nospecialize] def Gen.projinfo.run_with_callback {α : Type} [Num α] (context : (Option Gen.context.Context)) (args : (Array String)) (callback : (Option (Gen.projinfo.LogLevel → String → Unit))) : Gen.projinfo.Status := Id.run do
  let report := (Gen.projinfo.run_on (α := α)) context args
  match callback with
  | some callback'1 =>
    for warning in report.warnings do
      pure ()
    if ¬ (report.output.isEmpty = true) then
      pure ()
    for error in report.errors do
      pure ()
  | _ =>
    pure ()
  return report.status

@[nospecialize] def Gen.projinfo.run_with_context {α : Type} [Num α] (context : Gen.context.Context) (args : (Array String)) : Gen.projinfo.Report :=
  (Gen.projinfo.run_on (α := α)) (some context) args

end ProjModel
