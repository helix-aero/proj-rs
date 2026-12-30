-- Written by formal/extract from src/bin/projsync.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj.s05
import ProjModel.Gen.projsync
import ProjModel.Gen.root

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.bin.projsync.Chatter where
  | Normal
  | Quiet
deriving Inhabited, Repr, DecidableEq
def Gen.bin.projsync.Chatter.toIdx : Gen.bin.projsync.Chatter → Int
  | .Normal => 0
  | .Quiet => 1

structure Gen.bin.projsync.Options (α : Type) where
  endpoint : (Option String)
  target_dir : (Option String)
  local_index : (Option String)
  list_files : Bool
  dry_run : Bool
  chatter : Gen.bin.projsync.Chatter
  verbose : Bool
  query : (Gen.projsync.Query α)
deriving Inhabited

@[nospecialize] def Gen.bin.projsync.USAGE {α : Type} [Num α] : String :=
  "usage: projsync \n[--endpoint URL]\n[--local-geojson-file FILENAME]\n([--user-writable-directory] | [--system-directory] | [--target-dir DIRNAME])\n[--bbox west_long,south_lat,east_long,north_lat]\n[--spatial-test contains|intersects]\n[--source-id ID] [--area-of-use NAME]\n[--file NAME]\n[--all] [--exclude-world-coverage]\n[--quiet | --verbose] [--dry-run] [--list-files]\n[--no-version-filtering]\n"

@[nospecialize] def Gen.bin.projsync.usage_error {α : Type} [Num α] (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  let t'3 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (Gen.bin.projsync.USAGE (α := α) : String))
  match t'3 with
  | .ok t'2 =>
    err_stream := t'2
  | .error _ => pure ()
  return ((1 : Int), err_stream)

@[nospecialize] def Gen.bin.projsync.option_value {α : Type} [Num α] (args : (Array String)) (index : Int) (err_stream : Gen.outside.Sink) : (Except (Int × Int × Gen.outside.Sink) (String × Int × Gen.outside.Sink)) := do
  let mut index := index
  let mut err_stream := err_stream
  match Rs.getO args index with
  | some text =>
    index := index + (1 : Int)
    return (text, index, err_stream)
  | none =>
    let (t'1, t'2) := Gen.bin.projsync.usage_error (α := α) err_stream
    err_stream := t'2
    throw (t'1, index, err_stream)

@[nospecialize] def Gen.bin.projsync.warn {α : Type} [Num α] (text : String) (err_stream : Gen.outside.Sink) : Gen.outside.Sink := Id.run do
  let mut err_stream := err_stream
  let t'3 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (text ++ "\n"))
  match t'3 with
  | .ok t'2 =>
    err_stream := t'2
  | .error _ => pure ()
  return err_stream

@[nospecialize] def Gen.bin.projsync.parse_bbox {α : Type} [Num α] (text : String) (err_stream : Gen.outside.Sink) : (Except (Int × Gen.outside.Sink) ((Gen.projsync.Bbox α) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  let parts := Rs.split text (Rs.pChar ',')
  if (Int.ofNat parts.size) ≠ (4 : Int) then
    let t'2 := Gen.bin.projsync.warn (α := α) ("Incorrect number of values for option --bbox: " ++ text) err_stream
    err_stream := t'2
    let (t'3, t'4) := Gen.bin.projsync.usage_error (α := α) err_stream
    err_stream := t'4
    throw (t'3, err_stream)
  let mut numbers := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
  for t'6 in Rs.rangeI 0 (Rs.imin (Int.ofNat numbers.size) (Int.ofNat parts.size)) do
    let t'9 := t'6
    let part := Rs.idx parts t'6
    let mut t'10 : α := default
    match (Rs.parseF (Rs.trim part) : Except Unit α) with
    | .ok number =>
      t'10 := number
    | .error _ =>
      let error := if (Rs.trim part).isEmpty = true then "cannot parse float from empty string" else "invalid float literal"
      let t'14 := Gen.bin.projsync.warn (α := α) ("Invalid value for option --bbox: " ++ text ++ ", " ++ error) err_stream
      err_stream := t'14
      let (t'15, t'16) := Gen.bin.projsync.usage_error (α := α) err_stream
      err_stream := t'16
      throw (t'15, err_stream)
    numbers := Rs.setIdx numbers t'9 t'10
  let t'17 := numbers
  let west := Rs.idx t'17 0
  let south := Rs.idx t'17 1
  let east := Rs.idx t'17 2
  let north := Rs.idx t'17 3
  return ((Gen.projsync.Bbox.new (α := α)) west south east north, err_stream)

@[nospecialize] def Gen.bin.projsync.say {α : Type} [Num α] (text : String) (out_stream : Gen.outside.Sink) : Gen.outside.Sink := Id.run do
  let mut out_stream := out_stream
  let t'3 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes (text ++ "\n"))
  match t'3 with
  | .ok t'2 =>
    out_stream := t'2
  | .error _ => pure ()
  return out_stream

@[nospecialize] def Gen.bin.projsync.parse {α : Type} [Num α] (args : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Except (Int × Gen.outside.Sink × Gen.outside.Sink) ((Gen.bin.projsync.Options α) × Gen.outside.Sink × Gen.outside.Sink)) := do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut options : (Gen.bin.projsync.Options α) := (default : (Gen.bin.projsync.Options α))
  let mut bbox : (Option (Gen.projsync.Bbox α)) := none
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat args.size)) then break
    let arg := Rs.idx args index
    index := index + (1 : Int)
    match arg with
    | "--endpoint" =>
      let (t'2, t'3, t'4) ← Except.mapError (fun (e, t'3, t'4) => (e, out_stream, t'4)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'3
      err_stream := t'4
      options := ({ options with endpoint := some t'2 } : (Gen.bin.projsync.Options α))
    | "--user-writable-directory" | "--user-directory" =>
      pure ()
    | "--system-directory" =>
      options := ({ options with target_dir := Gen.root.system_data_directory (α := α) } : (Gen.bin.projsync.Options α))
    | "--target-dir" =>
      let (t'8, t'9, t'10) ← Except.mapError (fun (e, t'9, t'10) => (e, out_stream, t'10)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'9
      err_stream := t'10
      options := ({ options with target_dir := some t'8 } : (Gen.bin.projsync.Options α))
    | "--local-geojson-file" =>
      let (t'12, t'13, t'14) ← Except.mapError (fun (e, t'13, t'14) => (e, out_stream, t'14)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'13
      err_stream := t'14
      options := ({ options with local_index := some t'12 } : (Gen.bin.projsync.Options α))
    | "--list-files" =>
      options := ({ options with list_files := true } : (Gen.bin.projsync.Options α))
    | "--source-id" =>
      let (t'17, t'18, t'19) ← Except.mapError (fun (e, t'18, t'19) => (e, out_stream, t'19)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'18
      err_stream := t'19
      options := ({ options with query := ({ options.query with source_id := t'17 } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
    | "--area-of-use" =>
      let (t'21, t'22, t'23) ← Except.mapError (fun (e, t'22, t'23) => (e, out_stream, t'23)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'22
      err_stream := t'23
      options := ({ options with query := ({ options.query with area_of_use := t'21 } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
    | "--file" =>
      let (t'25, t'26, t'27) ← Except.mapError (fun (e, t'26, t'27) => (e, out_stream, t'27)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'26
      err_stream := t'27
      options := ({ options with query := ({ options.query with file := t'25 } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
    | "--bbox" =>
      let (t'29, t'30, t'31) ← Except.mapError (fun (e, t'30, t'31) => (e, out_stream, t'31)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'30
      err_stream := t'31
      let text := t'29
      let (t'32, t'33) ← Except.mapError (fun (e, t'33) => (e, out_stream, t'33)) (Gen.bin.projsync.parse_bbox (α := α) text err_stream)
      err_stream := t'33
      bbox := some t'32
    | "--spatial-test" =>
      let (t'35, t'36, t'37) ← Except.mapError (fun (e, t'36, t'37) => (e, out_stream, t'37)) (Gen.bin.projsync.option_value (α := α) args index err_stream)
      index := t'36
      err_stream := t'37
      let text := t'35
      let mut t'38 : Gen.projsync.SpatialTest := default
      match Rs.lower text with
      | "contains" =>
        t'38 := Gen.projsync.SpatialTest.Contains
      | "intersects" =>
        t'38 := Gen.projsync.SpatialTest.Intersects
      | _ =>
        let t'43 := Gen.bin.projsync.warn (α := α) ("Unrecognized value for option --spatial-test: " ++ text) err_stream
        err_stream := t'43
        let (t'44, t'45) := Gen.bin.projsync.usage_error (α := α) err_stream
        err_stream := t'45
        throw (t'44, out_stream, err_stream)
      options := ({ options with query := ({ options.query with spatial_test := t'38 } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
    | "--dry-run" =>
      options := ({ options with dry_run := true } : (Gen.bin.projsync.Options α))
    | "--exclude-world-coverage" =>
      options := ({ options with query := ({ options.query with world_coverage := Gen.projsync.WorldCoverage.Exclude } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
    | "--all" =>
      options := ({ options with query := ({ options.query with all := true } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
    | "--no-version-filtering" =>
      options := ({ options with query := ({ options.query with version_filtering := Gen.projsync.VersionFiltering.Ignore } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
    | "-q" | "--quiet" =>
      options := ({ options with chatter := Gen.bin.projsync.Chatter.Quiet } : (Gen.bin.projsync.Options α))
    | "--verbose" =>
      options := ({ options with verbose := true } : (Gen.bin.projsync.Options α))
    | "--version" =>
      let t'54 := Gen.bin.projsync.say (α := α) ("projsync " ++ ((Rs.World.builtWith "CARGO_PKG_VERSION").getD "") ++ " (Rust port of PROJ 9.9.1)") out_stream
      out_stream := t'54
      throw ((0 : Int), out_stream, err_stream)
    | "--help" =>
      let t'58 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes (Gen.bin.projsync.USAGE (α := α) : String))
      match t'58 with
      | .ok t'57 =>
        out_stream := t'57
      | .error _ => pure ()
      throw ((0 : Int), out_stream, err_stream)
    | _ =>
      let (t'60, t'61) := Gen.bin.projsync.usage_error (α := α) err_stream
      err_stream := t'61
      throw (t'60, out_stream, err_stream)
  options := ({ options with query := ({ options.query with bbox := bbox } : (Gen.projsync.Query α)) } : (Gen.bin.projsync.Options α))
  let asked := ((((options.list_files || (!options.query.file.isEmpty)) || (!options.query.source_id.isEmpty)) || (!options.query.area_of_use.isEmpty)) || options.query.bbox.isSome) || options.query.all
  if ¬ (asked = true) then
    let t'63 := Gen.bin.projsync.warn (α := α) "At least one of --list-files, --file, --source-id, --area-of-use, --bbox or --all must be specified.\n" err_stream
    err_stream := t'63
    let (t'64, t'65) := Gen.bin.projsync.usage_error (α := α) err_stream
    err_stream := t'65
    throw (t'64, out_stream, err_stream)
  return (options, out_stream, err_stream)

@[nospecialize] def Gen.bin.projsync.trim_trailing_slash {α : Type} [Num α] (text : String) : String :=
  (Rs.stripSuffix text (Rs.pChar '/')).getD text

@[nospecialize] def Gen.bin.projsync.unknown_value {α : Type} [Num α] (option : String) (value : String) (known : (Array String)) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  let t'2 := Gen.bin.projsync.warn (α := α) ("Warning: '" ++ value ++ "' is a unknown value for " ++ option ++ ".") err_stream
  err_stream := t'2
  let t'4 := Gen.bin.projsync.warn (α := α) "Known values are:" err_stream
  err_stream := t'4
  for entry in known do
    let t'6 := Gen.bin.projsync.warn (α := α) ("  " ++ entry) err_stream
    err_stream := t'6
  return ((1 : Int), err_stream)

@[nospecialize] def Gen.bin.projsync.run {α : Type} [Num α] (options : (Gen.bin.projsync.Options α)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let builder := Gen.proj.ProjBuilder.new (α := α)
  let endpoint : String := (Gen.bin.projsync.trim_trailing_slash (α := α)) (options.endpoint.getD ((Gen.proj.ProjBuilder.get_url_endpoint (α := α) builder).toOption.getD default))
  let target_dir := match options.target_dir with | some dir => (Gen.bin.projsync.trim_trailing_slash (α := α)) dir | none => Gen.proj.ProjBuilder.user_writable_directory (α := α) builder
  if (options.chatter = Gen.bin.projsync.Chatter.Normal) ∧ (¬ (options.list_files = true)) then
    let t'2 := Gen.bin.projsync.say (α := α) ("Downloading from " ++ endpoint ++ " into " ++ target_dir) out_stream
    out_stream := t'2
  let mut t'3 : String := default
  match options.local_index with
  | some path =>
    t'3 := path
  | none =>
    let url := endpoint ++ "/" ++ (Gen.projsync.INDEX_FILE_NAME (α := α) : String)
    if ((Gen.projsync.download (α := α)) target_dir url).toOption.isNone = true then
      let t'7 := Gen.bin.projsync.warn (α := α) ("Cannot download " ++ (Gen.projsync.INDEX_FILE_NAME (α := α) : String)) err_stream
      err_stream := t'7
      return ((1 : Int), out_stream, err_stream)
    t'3 := Rs.pathJoin target_dir (Gen.projsync.INDEX_FILE_NAME (α := α) : String)
  let index_path := t'3
  let mut t'8 : String := default
  match (Gen.outside.read_to_string (α := α)) index_path with
  | .ok text =>
    t'8 := text
  | .error _ =>
    let t'10 := Gen.bin.projsync.warn (α := α) ("Cannot open " ++ index_path) err_stream
    err_stream := t'10
    return ((1 : Int), out_stream, err_stream)
  let text := t'8
  if options.list_files = true then
    let t'12 := Gen.bin.projsync.say (α := α) "filename,area_of_use,source_id,file_size" out_stream
    out_stream := t'12
  let (data_version, data_version_text) := match Gen.projsync.database_data_version (α := α) with | some (major, minor, text'13) => (some (major, minor), text'13) | none => (none, "")
  let mut t'14 : (Gen.projsync.Index α) := default
  match (Gen.projsync.Index.parse (α := α)) text with
  | .ok index =>
    t'14 := index
  | .error error =>
    let t'16 := Gen.bin.projsync.warn (α := α) ("Error: " ++ ((Gen.projsync.IndexError.fmt (α := α) error "").toOption.getD "")) err_stream
    err_stream := t'16
    return ((1 : Int), out_stream, err_stream)
  let index := t'14
  let selection := (Gen.projsync.select (α := α)) index options.query data_version
  let mut to_download : (Array (String × Int)) := #[]
  for decision in selection.decisions do
    match decision with
    | Gen.projsync.Decision.TooRecent entry version =>
      if options.verbose = true then
        let t'19 := Gen.bin.projsync.say (α := α) ("Skipping " ++ entry.name ++ " as it is only useful starting with PROJ-data " ++ version ++ " and we are targeting " ++ data_version_text) out_stream
        out_stream := t'19
    | Gen.projsync.Decision.Removed entry version =>
      if options.verbose = true then
        let t'22 := Gen.bin.projsync.say (α := α) ("Skipping " ++ entry.name ++ " as it is no longer useful starting with PROJ-data " ++ version ++ " and we are targeting " ++ data_version_text) out_stream
        out_stream := t'22
    | Gen.projsync.Decision.Matched entry =>
      if options.list_files = true then
        let t'25 := Gen.bin.projsync.say (α := α) (entry.name ++ "," ++ (entry.area_of_use.getD "") ++ "," ++ (entry.source_id.getD "") ++ "," ++ (toString entry.file_size)) out_stream
        out_stream := t'25
        continue
      let url := endpoint ++ "/" ++ entry.name
      if ((Gen.projsync.is_download_needed (α := α)) target_dir url) = true then
        to_download := to_download.push (url, entry.file_size)
      else
        if options.chatter = Gen.bin.projsync.Chatter.Normal then
          let t'27 := Gen.bin.projsync.say (α := α) (url ++ " already downloaded.") out_stream
          out_stream := t'27
  let total := Rs.sumI (to_download.map (fun ((_, size) : (String × Int)) => size))
  if ((options.chatter = Gen.bin.projsync.Chatter.Normal) ∧ (¬ (options.list_files = true))) ∧ (total > (0 : Int)) then
    if total > ((1024 : Int) * (1024 : Int)) then
      let t'29 := Gen.bin.projsync.say (α := α) ("Total size to download: " ++ (toString (Int.tdiv total ((1024 : Int) * (1024 : Int)))) ++ " MB") out_stream
      out_stream := t'29
    else
      let t'31 := Gen.bin.projsync.say (α := α) ("Total to download: " ++ (toString total) ++ " bytes") out_stream
      out_stream := t'31
  for (number, (url, _)) in to_download.mapIdx fun k x => ((k : Int), x) do
    if options.chatter = Gen.bin.projsync.Chatter.Normal then
      let verb := if options.dry_run = true then "Would download" else "Downloading"
      let t'33 := Gen.bin.projsync.say (α := α) (verb ++ " " ++ url ++ "... (" ++ (toString (number + (1 : Int))) ++ " / " ++ (toString (Int.ofNat to_download.size)) ++ ")") out_stream
      out_stream := t'33
    if (¬ (options.dry_run = true)) ∧ (((Gen.projsync.download (α := α)) target_dir url).toOption.isNone = true) then
      let t'35 := Gen.bin.projsync.warn (α := α) ("Cannot download " ++ url) err_stream
      err_stream := t'35
      return ((1 : Int), out_stream, err_stream)
  let query := options.query
  if (¬ (query.source_id.isEmpty = true)) ∧ (¬ (selection.found_source_id = true)) then
    let (t'36, t'37) := Gen.bin.projsync.unknown_value (α := α) "--source-id" query.source_id selection.source_ids err_stream
    err_stream := t'37
    return (t'36, out_stream, err_stream)
  if (¬ (query.area_of_use.isEmpty = true)) ∧ (¬ (selection.found_area_of_use = true)) then
    let (t'38, t'39) := Gen.bin.projsync.unknown_value (α := α) "--area-of-use" query.area_of_use selection.areas_of_use err_stream
    err_stream := t'39
    return (t'38, out_stream, err_stream)
  if (¬ (query.file.isEmpty = true)) ∧ (¬ (selection.found_file = true)) then
    let (t'40, t'41) := Gen.bin.projsync.unknown_value (α := α) "--file" query.file selection.files err_stream
    err_stream := t'41
    return (t'40, out_stream, err_stream)
  return ((0 : Int), out_stream, err_stream)

@[nospecialize] def Gen.bin.projsync.run_with {α : Type} [Num α] (argv : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let args := Rs.slice argv (1 : Int) (Int.ofNat argv.size)
  let mut t'1 : (Gen.bin.projsync.Options α) := default
  let t'5 := Gen.bin.projsync.parse (α := α) args out_stream err_stream
  match t'5 with
  | .ok (t'2, t'3, t'4) =>
    out_stream := t'3
    err_stream := t'4
  | .error (_, t'3, t'4) =>
    out_stream := t'3
    err_stream := t'4
  match Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'5) with
  | .ok options =>
    t'1 := options
  | .error code =>
    return (code, out_stream, err_stream)
  let options := t'1
  let (t'6, t'7, t'8) := Gen.bin.projsync.run (α := α) options out_stream err_stream
  out_stream := t'7
  err_stream := t'8
  return (t'6, out_stream, err_stream)

@[nospecialize] def Gen.bin.projsync.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let (t'1, t'2, t'3) := Gen.bin.projsync.run_with (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream
  out_stream := t'2
  err_stream := t'3
  return (t'1, out_stream, err_stream)

end ProjModel
