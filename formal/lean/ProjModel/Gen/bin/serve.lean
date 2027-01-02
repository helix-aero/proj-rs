-- Written by formal/extract from src/bin/support/serve.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.catalog.s00
import ProjModel.Gen.api.catalog.s01
import ProjModel.Gen.api.catalog.s05
import ProjModel.Gen.api.context.s00
import ProjModel.Gen.api.context.s02
import ProjModel.Gen.api.context.s03
import ProjModel.Gen.api.context.s05
import ProjModel.Gen.api.crs.s00
import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.api.crs.s07
import ProjModel.Gen.api.crs.s11
import ProjModel.Gen.api.crs.s17
import ProjModel.Gen.api.crs.s22
import ProjModel.Gen.api.error
import ProjModel.Gen.api.metadata
import ProjModel.Gen.api.point
import ProjModel.Gen.api.transformer
import ProjModel.Gen.dms
import ProjModel.Gen.info.s00
import ProjModel.Gen.info.s12
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18
import ProjModel.Gen.projections.gridshift.public'.s11
import ProjModel.Gen.projsync

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.serve.DEFAULT_PORT {α : Type} [Num α] : Int :=
  (8765 : Int)

structure Gen.bin.serve.Built (α : Type) where
  offline : (Gen.api.context.Context α)
  online : (Gen.api.context.Context α)
  downloads : Int
  transformers : (Array ((String × String × Gen.api.context.Network) × (Gen.api.transformer.Transformer α)))
deriving Inhabited

@[nospecialize] def Gen.bin.serve.context_like {α : Type} [Num α] (env : (Gen.api.context.Context α)) (network : Gen.api.context.Network) : (Gen.api.context.Context α) := Id.run do
  let mut builder := Gen.api.context.ContextBuilder.user_directory' (α := α) (Gen.api.context.ContextBuilder.endpoint' (α := α) (Gen.api.context.ContextBuilder.network' (α := α) (Gen.api.context.Context.builder (α := α)) network) (Gen.api.context.Context.endpoint (α := α) env)) (Gen.api.context.Context.user_directory (α := α) env)
  for path in Gen.api.context.Context.search_paths (α := α) env do
    builder := Gen.api.context.ContextBuilder.search_path (α := α) builder path
  if network = Gen.api.context.Network.Enabled then
    builder := Gen.api.context.ContextBuilder.cache' (α := α) builder Gen.api.context.Cache.Enabled
  return Gen.api.context.ContextBuilder.build (α := α) builder

@[nospecialize] def Gen.bin.serve.Built.new {α : Type} [Num α] (env : (Gen.api.context.Context α)) : (Gen.bin.serve.Built α) :=
  ({ offline := (Gen.bin.serve.context_like (α := α)) env Gen.api.context.Network.Disabled, online := (Gen.bin.serve.context_like (α := α)) env Gen.api.context.Network.Enabled, downloads := (0 : Int), transformers := #[] } : (Gen.bin.serve.Built α))

structure Gen.bin.serve.State (α : Type) where
  offline : (Gen.api.context.Context α)
  catalog : (Array (Gen.api.catalog.CrsEntry α))
  built : (Gen.bin.serve.Built α)
  grids : (Array (String × (Int × Int × String)))
deriving Inhabited

@[nospecialize] def Gen.bin.serve.State.new {α : Type} [Num α] : (Gen.bin.serve.State α) :=
  (let env := Gen.api.context.Context.from_environment (α := α); let catalog := (Gen.api.catalog.CrsCatalog.list (α := α) (Gen.api.context.Context.crs_catalog (α := α) env) (Gen.api.catalog.CrsFilter.new (α := α))).toOption.getD default; ({ built := (Gen.bin.serve.Built.new (α := α)) env, offline := (Gen.bin.serve.context_like (α := α)) env Gen.api.context.Network.Disabled, catalog := catalog, grids := default } : (Gen.bin.serve.State α)))

@[nospecialize] def Gen.bin.serve.open_browser {α : Type} [Num α] (url : String) (err_stream : Gen.outside.Sink) : Gen.outside.Sink := Id.run do
  let mut err_stream := err_stream
  let (program, args) := if false = true then ("cmd", #["/C", "start", "", url]) else (if false = true then ("open", #[url]) else ("xdg-open", #[url]))
  if ¬ (((Gen.outside.spawned (α := α)) program args) = true) then
    let t'2 := Gen.outside.Sink.print (α := α) err_stream ("proj-rs serve: open " ++ url ++ " in a browser\n")
    err_stream := t'2
  return err_stream

@[nospecialize] def Gen.bin.serve.MAX_BODY {α : Type} [Num α] : Int :=
  Rs.shl (64 : Int) (20 : Int)

structure Gen.bin.serve.Reply where
  status : String
  content_type : String
  body : (Array Int)
  extra : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.serve.State.built' {α : Type} [Num α] (self : (Gen.bin.serve.State α)) : (Gen.bin.serve.Built α) :=
  (.ok self.built : Except Unit _).toOption.getD default

@[nospecialize] def Gen.bin.serve.State.transformer {α : Type} [Num α] (self : (Gen.bin.serve.State α)) (src : String) (dst : String) (network : Gen.api.context.Network) : (Except String (Gen.api.transformer.Transformer α)) := do
  let key := (src, dst, network)
  let mut t'1 : ((Gen.api.context.Context α) × Int) := default
  if True then
    let built := Gen.bin.serve.State.built' (α := α) self
    match Rs.mapGet built.transformers key with
    | some known =>
      return known
    | _ =>
      pure ()
    let ctx := match network with | Gen.api.context.Network.Enabled => built.online | _ => built.offline
    t'1 := (ctx, built.downloads)
  let (ctx, downloads) := t'1
  let t'2 ← Except.mapError (fun (e : Gen.api.error.Error) => src ++ " : " ++ ((Gen.api.error.Error.fmt (α := α) e "").toOption.getD "")) ((Gen.api.crs.Crs.from_user_input (α := α)) ctx src)
  let source := t'2
  let t'3 ← Except.mapError (fun (e : Gen.api.error.Error) => dst ++ " : " ++ ((Gen.api.error.Error.fmt (α := α) e "").toOption.getD "")) ((Gen.api.crs.Crs.from_user_input (α := α)) ctx dst)
  let target := t'3
  let t'4 ← Except.mapError (fun (e : Gen.api.error.Error) => (Gen.api.error.Error.fmt (α := α) e "").toOption.getD "") (Gen.api.transformer.TransformerBuilder.build (α := α) (Gen.api.transformer.TransformerBuilder.normalize_axis_order (α := α) ((Gen.api.transformer.Transformer.builder (α := α)) source target)))
  let transformer := t'4
  let transformer'5 := transformer
  let mut built := Gen.bin.serve.State.built' (α := α) self
  if built.downloads = downloads then
    let t'6 := Rs.mapGet built.transformers key
    built := ({ built with transformers := Rs.mapPut none built.transformers key transformer'5 } : (Gen.bin.serve.Built α))
  return transformer'5

@[nospecialize] def Gen.bin.serve.js {α : Type} [Num α] (text : String) : String := Id.run do
  let mut out : String := ""
  out := out.push '"'
  for c in Rs.chars text do
    let t'1 := c
    match t'1 with
    | '"' =>
      out := out ++ "\\\""
    | '\\' =>
      out := out ++ "\\\\"
    | '\n' =>
      out := out ++ "\\n"
    | '\r' =>
      out := out ++ "\\r"
    | '\t' =>
      out := out ++ "\\t"
    | _ =>
      let c'7 := t'1
      if ((Rs.cp c'7) < (32 : Int)) then
        let t'8 := out
        out := out ++ ("\\u" ++ (Rs.padLeft 4 '0' (String.ofList (Nat.toDigits 16 (Int.toNat (Rs.cp c'7))))))
      else
        match t'1 with
        | c'9 =>
          out := out.push c'9
  out := out.push '"'
  return out

@[nospecialize] def Gen.bin.serve.reply {α : Type} [Num α] (status : String) (content_type : String) (body : (Array Int)) : Gen.bin.serve.Reply :=
  ({ status := status, content_type := content_type, body := body, extra := "" } : Gen.bin.serve.Reply)

@[nospecialize] def Gen.bin.serve.error {α : Type} [Num α] (message : String) : Gen.bin.serve.Reply :=
  (Gen.bin.serve.reply (α := α)) "400 Bad Request" "application/json; charset=utf-8" (Rs.bytes ("{\"error\":" ++ ((Gen.bin.serve.js (α := α)) message) ++ "}"))

@[nospecialize] def Gen.bin.serve.header_value {α : Type} [Num α] (text : String) : String := Id.run do
  let mut out : String := ""
  for b in Rs.bytes text do
    if ((Rs.isAlnum b) = true) ∨ ((#[(45 : Int), (95 : Int), (46 : Int), (126 : Int)].contains b) = true) then
      out := out.push (Char.ofNat b.toNat)
    else
      let t'1 := out
      out := out ++ ("%" ++ (Rs.padLeft 2 '0' (String.ofList ((Nat.toDigits 16 (Int.toNat b)).map Char.toUpper))))
  return out

@[nospecialize] def Gen.bin.serve.num {α : Type} [Num α] (v : α) : String :=
  if (Num.isFinite v) = true then (Num.disp v) else "null"

@[nospecialize] def Gen.bin.serve.millis {α : Type} [Num α] (d : Int) : String :=
  (Gen.bin.serve.num (α := α)) (((Num.ofInt d : α) / (1000.0 : α)) * (1.0e3 : α))

@[nospecialize] def Gen.bin.serve.number {α : Type} [Num α] (text : String) : (Option α) :=
  (let t := Rs.trim text; ((Rs.parseF t : Except Unit α).toOption.or (Rs.parseF (Rs.replace t (Rs.pChar ',') ".") : Except Unit α).toOption).filter (fun (v : α) => Num.isFinite v))

@[nospecialize] def Gen.bin.serve.grid_dirs {α : Type} [Num α] (state : (Gen.bin.serve.State α)) : (Array String) := Id.run do
  let mut dirs := #[Gen.api.context.Context.user_directory (α := α) state.offline]
  for p in Gen.api.context.Context.search_paths (α := α) state.offline do
    if ¬ ((dirs.contains p) = true) then
      dirs := dirs.push p
  let env := ((Gen.outside.var_os (α := α)) "PROJ_DATA").or ((Gen.outside.var_os (α := α)) "PROJ_LIB")
  for p in env.toArray.flatMap (fun (e : String) => (Gen.outside.split_paths (α := α)) e) do
    if (¬ (p.isEmpty = true)) ∧ (¬ ((dirs.contains p) = true)) then
      dirs := dirs.push p
  return dirs

@[nospecialize] def Gen.bin.serve.grid_is_local {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (name : String) : Bool :=
  ((Option.map (fun (g : (Gen.info.GridFileInfo α)) => g.filename.isSome) ((Gen.info.grid_info (α := α)) name)).getD false) || (((Gen.bin.serve.grid_dirs (α := α)) state).any (fun (d : String) => Gen.outside.is_file (α := α) (Rs.pathJoin d name)))

@[nospecialize] def Gen.bin.serve.grids_of {α : Type} [Num α] (proj : String) : (Array (String × Bool)) := Id.run do
  let mut out : (Array (String × Bool)) := #[]
  for token in Rs.words proj do
    let some (key, value) := Rs.splitOnce (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pChar '=')
      | continue
    if (¬ ((Rs.endsWith key (Rs.pStr "grids")) = true)) ∧ (key ≠ "file") then
      continue
    for name in Rs.split value (Rs.pChar ',') do
      let optional := Rs.startsWith name (Rs.pChar '@')
      let name'1 := Rs.trimStartMatches name (Rs.pChar '@')
      if (¬ (name'1.isEmpty = true)) ∧ (¬ ((out.any (fun ((n, _) : (String × Bool)) => decide (n = name'1))) = true)) then
        out := out.push (name'1, optional)
  return out

@[nospecialize] def Gen.bin.serve.operation_json {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (op : (Gen.api.transformer.OperationInfo α)) : String :=
  (let grids := ((Gen.bin.serve.grids_of (α := α)) ((Gen.api.transformer.OperationInfo.proj_string' (α := α) op).getD "")).map (fun ((g, optional) : (String × Bool)) => "{\"name\":" ++ ((Gen.bin.serve.js (α := α)) g) ++ ",\"optional\":" ++ (toString optional) ++ ",\"local\":" ++ (toString ((Gen.bin.serve.grid_is_local (α := α)) state g)) ++ "}"); "{\"name\":" ++ ((Option.map (Gen.bin.serve.js (α := α)) (Gen.api.transformer.OperationInfo.name' (α := α) op)).getD ((fun (_ : Unit) => "null") ())) ++ ",\"accuracy\":" ++ ((Option.map (Gen.bin.serve.num (α := α)) (Gen.api.transformer.OperationInfo.accuracy' (α := α) op)).getD ((fun (_ : Unit) => "null") ())) ++ ",\"proj\":" ++ ((Option.map (Gen.bin.serve.js (α := α)) (Gen.api.transformer.OperationInfo.proj_string' (α := α) op)).getD ((fun (_ : Unit) => "null") ())) ++ ",\"ballpark\":" ++ (toString (Gen.api.transformer.OperationInfo.is_ballpark (α := α) op)) ++ ",\"grids\":[" ++ (Rs.join grids ",") ++ "]}")

@[nospecialize] def Gen.bin.serve.HEMISPHERES {α : Type} [Num α] : String :=
  "NSEWnsew"

@[nospecialize] def Gen.bin.serve.has_unsigned_group {α : Type} [Num α] (text : String) : Bool :=
  (let words := Rs.words text; (Rs.windowsA words (2 : Int)).any (fun (pair : (Array String)) => (Rs.endsWith (Rs.idx pair (0 : Int)) (Rs.pFn (fun (c : Char) => (Rs.isDigit (Rs.cp c)) || (decide (c = '.'))))) && (Rs.startsWith (Rs.idx pair (1 : Int)) (Rs.pFn (fun (c : Char) => (Rs.isDigit (Rs.cp c)) || (decide (c = '.')))))))

@[nospecialize] def Gen.bin.serve.angle {α : Type} [Num α] (text : String) : (Option α) := Id.run do
  match (Gen.bin.serve.number (α := α)) text with
  | some v =>
    return some v
  | _ =>
    pure ()
  let mut s := String.ofList ((Rs.chars (Rs.trim text)).map (fun (c : Char) => match c with | '°' | 'º' => 'd' | '′' | '’' | '‘' | '´' => '\'' | '″' | '”' | '“' => '"' | ',' => '.' | c'1 => c'1)).toList
  match (Rs.getO (Rs.chars s) 0).filter (fun (c : Char) => Rs.contains (Gen.bin.serve.HEMISPHERES (α := α) : String) (Rs.pChar c)) with
  | some first =>
    s := (Rs.trim (Rs.sliceStr s (1 : Int) (Rs.slen s))) ++ (String.singleton first)
  | _ =>
    pure ()
  if ¬ ((Rs.contains s (Rs.pAny #['d', 'D', '\'', '"'])) = true) then
    let (groups, hemisphere) := (let t'2 := (Rs.chars s).back?; match t'2 with | some c => (if ((Rs.contains (Gen.bin.serve.HEMISPHERES (α := α) : String) (Rs.pChar c)) = true) then (Rs.trim (Rs.sliceStr s 0 ((Rs.slen s) - (1 : Int))), String.singleton c) else (match t'2 with | _ => (s, ""))) | _ => (match t'2 with | _ => (s, "")))
    let parts := Rs.words groups
    if (parts.isEmpty = true) ∨ ((Int.ofNat parts.size) > (3 : Int)) then
      return none
    s := Rs.join ((parts.zip #["d", "'", "\""]).map (fun ((p, m) : (String × String)) => p ++ m)) ""
    s := s ++ hemisphere
  if ((Gen.bin.serve.has_unsigned_group (α := α)) s) = true then
    return none
  let s'3 := Rs.replace s (Rs.pChar ' ') ""
  let (radians, end') := (Gen.dms.dmstor_with_end (α := α)) (Rs.bytes s'3)
  return if ((decide (end' = (Rs.slen s'3))) && (Num.isFinite radians)) then some (Rs.toDegrees radians) else none

@[nospecialize] def Gen.bin.serve.fields3 {α : Type} [Num α] (line : String) : (Array (Option String)) := Id.run do
  let mut out := Array.replicate (Int.toNat (3 : Int)) none
  if (Rs.contains line (Rs.pChar '\t')) = true then
    for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat out.size) (Int.ofNat (Rs.split line (Rs.pChar '\t')).size)) do
      let t'5 := t'2
      let field := Rs.idx (Rs.split line (Rs.pChar '\t')) t'2
      out := Rs.setIdx out t'5 (some field)
  else
    for t'7 in Rs.rangeI 0 (Rs.imin (Int.ofNat out.size) (Int.ofNat (Rs.words line).size)) do
      let t'10 := t'7
      let field := Rs.idx (Rs.words line) t'7
      out := Rs.setIdx out t'10 (some field)
  return out

@[nospecialize] def Gen.bin.serve.parse_batch {α : Type} [Num α] (body : String) (epoch : (Option α)) (errors : (Array String)) : (((Array (Gen.api.point.Point α)) × (Array Bool)) × (Array String)) := Id.run do
  let mut errors := errors
  let mut points : (Array (Gen.api.point.Point α)) := #[]
  let mut valid : (Array Bool) := #[]
  for (i, line) in (Rs.lines body).mapIdx fun k x => ((k : Int), x) do
    let t'1 := (Gen.bin.serve.fields3 (α := α)) line
    let x := Rs.idx t'1 0
    let y := Rs.idx t'1 1
    let z := Rs.idx t'1 2
    match (x.bind (Gen.bin.serve.angle (α := α)), y.bind (Gen.bin.serve.angle (α := α))) with
    | (some x'2, some y'3) =>
      let mut pt := (Gen.api.point.Point.xyz (α := α)) x'2 y'3 ((z.bind (Gen.bin.serve.number (α := α))).getD (0.0 : α))
      match epoch with
      | some epoch'4 =>
        pt := ({ pt with t := epoch'4 } : (Gen.api.point.Point α))
      | _ =>
        pure ()
      points := points.push pt
      valid := valid.push true
    | _ =>
      valid := valid.push false
      if (Int.ofNat errors.size) < (50 : Int) then
        errors := errors.push ("{\"line\":" ++ (toString (i + (1 : Int))) ++ ",\"error\":\"not a point\"}")
  return ((points, valid), errors)

@[nospecialize] def Gen.bin.serve.batch {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (p : (Array (String × String))) (body : String) : Gen.bin.serve.Reply := Id.run do
  let (some src, some dst) := (Rs.mapGet p "src", Rs.mapGet p "dst")
    | return (Gen.bin.serve.error (α := α)) "src and dst are required"
  let network := if ((Option.map (fun (n : String) => decide (n = "1")) (Rs.mapGet p "network")).getD false) = true then Gen.api.context.Network.Enabled else Gen.api.context.Network.Disabled
  let epoch := (Rs.mapGet p "t").bind (fun (v : String) => (Gen.bin.serve.number (α := α)) v)
  let mut t'1 : (Gen.api.transformer.Transformer α) := default
  match Gen.bin.serve.State.transformer (α := α) state src dst network with
  | .ok t =>
    t'1 := t
  | .error e =>
    return (Gen.bin.serve.error (α := α)) e
  let t := t'1
  let mut errors : (Array String) := #[]
  let (t'2, t'3) := Gen.bin.serve.parse_batch (α := α) body epoch errors
  errors := t'3
  let (points, valid) := t'2
  let mut points := points
  let parsed := (Gen.outside.elapsed (α := α)) (0 : Int)
  let scalar := (Option.map (fun (m : String) => decide (m = "scalar")) (Rs.mapGet p "mode")).getD false
  let mut t'4 : Bool := !scalar
  if t'4 then
    let t'7 := Gen.api.transformer.Transformer.forward_slice (α := α) t points
    match t'7 with
    | .ok t'6 =>
      points := t'6
    | .error _ => pure ()
    t'4 := (Except.map (fun _ => ()) t'7).toOption.isSome
  let sliced := t'4
  if ¬ (sliced = true) then
    if ¬ (scalar = true) then
      errors := #[]
      let (t'8, t'9) := Gen.bin.serve.parse_batch (α := α) body epoch errors
      errors := t'9
      points := t'8.1
    let lines := ((valid.mapIdx fun k x => ((k : Int), x)).filter (fun ((_, ok) : (Int × Bool)) => ok)).map (fun ((i, _) : (Int × Bool)) => i)
    for t'11 in Rs.rangeI 0 (Rs.imin (Int.ofNat points.size) (Int.ofNat lines.size)) do
      let t'14 := t'11
      let line := Rs.idx lines t'11
      match Gen.api.transformer.Transformer.forward (α := α) t (Rs.idx points t'14) with
      | .ok q =>
        points := Rs.setIdx points t'14 q
      | .error e =>
        points := Rs.setIdx points t'14 ((Gen.api.point.Point.xyz (α := α)) (Num.nan : α) (Num.nan : α) (Num.nan : α))
        if (Int.ofNat errors.size) < (50 : Int) then
          errors := errors.push ("{\"line\":" ++ (toString (line + (1 : Int))) ++ ",\"error\":" ++ ((Gen.bin.serve.js (α := α)) ((Gen.api.error.Error.fmt (α := α) e "").toOption.getD "")) ++ "}")
  let transformed := (Gen.outside.elapsed (α := α)) (1 : Int)
  let mut out : (Array Int) := #[]
  let mut dense := points
  for ok in valid do
    let mut t'15 : (Option (Gen.api.point.Point α)) := default
    if ok = true then
      let t'16 := Rs.getO dense 0
      dense := Rs.slice dense 1 (Int.ofNat dense.size)
      t'15 := t'16
    else
      t'15 := none
    let q := t'15
    let q'17 := q.getD ((Gen.api.point.Point.xyz (α := α)) (Num.nan : α) (Num.nan : α) (Num.nan : α))
    for v in #[q'17.x, q'17.y, q'17.z] do
      out := out ++ ((Gen.outside.number_bytes (α := α)) v)
  let used := (Option.map (fun (op : (Gen.api.transformer.OperationInfo α)) => (Gen.bin.serve.operation_json (α := α)) state op) (Gen.api.transformer.Transformer.last_used_operation (α := α) t)).getD ((fun (_ : Unit) => "null") ())
  let serialized := (Gen.outside.elapsed (α := α)) (2 : Int)
  let meta' := "{\"errors\":[" ++ (Rs.join errors ",") ++ "],\"used\":" ++ used ++ ",\"timing\":{\"path\":\"" ++ (if sliced = true then "slice" else "scalar") ++ "\",\"points\":" ++ (toString (Int.ofNat valid.size)) ++ ",\"parse_ms\":" ++ ((Gen.bin.serve.millis (α := α)) parsed) ++ ",\"transform_ms\":" ++ ((Gen.bin.serve.millis (α := α)) (transformed - parsed)) ++ ",\"serialize_ms\":" ++ ((Gen.bin.serve.millis (α := α)) (serialized - transformed)) ++ "}}"
  let mut r := (Gen.bin.serve.reply (α := α)) "200 OK" "application/octet-stream" out
  r := ({ r with extra := "X-Proj-Batch: " ++ ((Gen.bin.serve.header_value (α := α)) meta') ++ "\r\n" } : Gen.bin.serve.Reply)
  return r

@[nospecialize] def Gen.bin.serve.headers {α : Type} [Num α] (stream : Gen.outside.Stream) : (((Option Int) × Bool) × Gen.outside.Stream) := Id.run do
  let mut stream := stream
  let mut length : (Option Int) := none
  let mut expects_continue := false
  for _ in [0:Rs.loopFuel] do
    let mut line : String := ""
    let t'4 := Gen.outside.Stream.read_line (α := α) stream line
    match t'4 with
    | .ok (t'1, t'2, t'3) =>
      stream := t'2
      line := t'3
    | .error _ => pure ()
    let read := (Except.map (fun x => x.1) t'4).toOption.getD (0 : Int)
    if read ≤ (2 : Int) then
      break
    match Rs.splitOnce line (Rs.pChar ':') with
    | some (name, value) =>
      if (Rs.eqIgnoreCase name "content-length") = true then
        let told := (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim value)).toOption.getD ((2 ^ 64 - 1) : Int)
        length := (let t'5 := length; match t'5 with | some before => (if (before ≠ told) then (some ((2 ^ 64 - 1) : Int)) else (match t'5 with | _ => some told)) | _ => (match t'5 with | _ => some told))
      else
        if (Rs.eqIgnoreCase name "expect") = true then
          expects_continue := Rs.eqIgnoreCase (Rs.trim value) "100-continue"
    | _ =>
      pure ()
  return ((length, expects_continue), stream)

@[nospecialize] def Gen.bin.serve.percent_decode {α : Type} [Num α] (text : String) : String := Id.run do
  let bytes := Rs.bytes text
  let mut out : (Array Int) := #[]
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (i < (Int.ofNat bytes.size)) then break
    let hex := ((if ((decide ((Rs.idx bytes i) = (37 : Int))) && (decide ((i + (2 : Int)) < (Int.ofNat bytes.size)))) then some (Rs.fromUtf8 (Rs.slice bytes (i + (1 : Int)) (i + (3 : Int)))).toOption else none).join.filter (fun (h : String) => !(Rs.startsWith h (Rs.pChar '+')))).bind (fun (h : String) => (Rs.parseRadix 0 (2 ^ 8 - 1) h (16 : Int)).toOption)
    match (Rs.idx bytes i, hex) with
    | (_, some b) =>
      out := out.push b
      i := i + (2 : Int)
    | (43, none) =>
      out := out.push (32 : Int)
    | (b, none) =>
      out := out.push b
    i := i + (1 : Int)
  return Rs.fromUtf8Lossy out

@[nospecialize] def Gen.bin.serve.parse_query {α : Type} [Num α] (query : String) : (Array (String × String)) :=
  ((((Rs.split query (Rs.pChar '&')).map (fun (pair : String) => (Rs.splitOnce pair (Rs.pChar '=')).getD (pair, ""))).filter (fun ((k, _) : (String × String)) => !k.isEmpty)).map (fun ((k, v) : (String × String)) => ((Gen.bin.serve.percent_decode (α := α)) k, (Gen.bin.serve.percent_decode (α := α)) v))).foldl (fun m x => Rs.mapPut none m x.1 x.2) #[]

@[nospecialize] def Gen.bin.serve.PAGE {α : Type} [Num α] : String :=
  Rs.fromUtf8Lossy ((Rs.World.files "src/bin/support/serve.html").getD #[])

@[nospecialize] def Gen.bin.serve.bbox_json {α : Type} [Num α] (b : (Option (Gen.api.crs.BBox α))) : String :=
  (Option.map (fun (b'1 : (Gen.api.crs.BBox α)) => "[" ++ ((Gen.bin.serve.num (α := α)) b'1.west) ++ "," ++ ((Gen.bin.serve.num (α := α)) b'1.south) ++ "," ++ ((Gen.bin.serve.num (α := α)) b'1.east) ++ "," ++ ((Gen.bin.serve.num (α := α)) b'1.north) ++ "]") b).getD ((fun (_ : Unit) => "null") ())

@[nospecialize] def Gen.bin.serve.json {α : Type} [Num α] (body : String) : Gen.bin.serve.Reply :=
  (Gen.bin.serve.reply (α := α)) "200 OK" "application/json; charset=utf-8" (Rs.bytes body)

@[nospecialize] def Gen.bin.serve.crs_info {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (p : (Array (String × String))) : Gen.bin.serve.Reply := Id.run do
  let some code := Rs.mapGet p "code"
    | return (Gen.bin.serve.error (α := α)) "code is missing"
  let mut t'1 : (Gen.api.crs.Crs α) := default
  match (Gen.api.crs.Crs.from_user_input (α := α)) state.offline code with
  | .ok c =>
    t'1 := c
  | .error e =>
    return (Gen.bin.serve.error (α := α)) (code ++ " : " ++ ((Gen.api.error.Error.fmt (α := α) e "").toOption.getD ""))
  let crs := t'1
  return (Gen.bin.serve.json (α := α)) ("{\"code\":" ++ ((Gen.bin.serve.js (α := α)) code) ++ ",\"name\":" ++ ((Gen.bin.serve.js (α := α)) (Gen.api.crs.Crs.name (α := α) crs)) ++ ",\"kind\":" ++ ((Gen.bin.serve.js (α := α)) (match (Gen.api.crs.Crs.kind (α := α) crs) with | Gen.api.crs.CrsKind.Geographic => "Geographic" | Gen.api.crs.CrsKind.Geocentric => "Geocentric" | Gen.api.crs.CrsKind.Projected => "Projected" | Gen.api.crs.CrsKind.Vertical => "Vertical" | Gen.api.crs.CrsKind.Compound => "Compound" | Gen.api.crs.CrsKind.Bound => "Bound" | Gen.api.crs.CrsKind.Engineering => "Engineering" | Gen.api.crs.CrsKind.Other => "Other")) ++ ",\"area\":" ++ ((Gen.bin.serve.js (α := α)) ((Gen.api.crs.Crs.area_name (α := α) crs).getD "")) ++ ",\"bbox\":" ++ ((Gen.bin.serve.bbox_json (α := α)) (Gen.api.crs.Crs.area_of_use (α := α) crs)) ++ ",\"proj\":" ++ ((Gen.bin.serve.js (α := α)) ((Gen.api.crs.Crs.to_proj_string (α := α) crs).toOption.getD default)) ++ ",\"wkt\":" ++ ((Gen.bin.serve.js (α := α)) ((Gen.api.crs.Crs.to_wkt (α := α) crs Gen.api.crs.WktVersion.Wkt2019).toOption.getD default)) ++ ",\"projjson\":" ++ ((Gen.bin.serve.js (α := α)) ((Gen.api.crs.Crs.to_projjson (α := α) crs).toOption.getD default)) ++ "}")

@[nospecialize] def Gen.bin.serve.bbox_param {α : Type} [Num α] (p : (Array (String × String))) : (Option (Gen.api.crs.BBox α)) := do
  let f := fun (k : String) => (Rs.mapGet p k).bind (fun (v : String) => (Rs.parseF v : Except Unit α).toOption)
  let t'1 ← f "west"
  let t'2 ← f "south"
  let t'3 ← f "east"
  let t'4 ← f "north"
  some ((Gen.api.crs.BBox.new (α := α)) t'1 t'2 t'3 t'4)

@[nospecialize] def Gen.bin.serve.spans {α : Type} [Num α] (b : (Gen.api.crs.BBox α)) : (Array (α × α)) :=
  if b.west ≤ b.east then #[(b.west, b.east)] else #[(b.west, (180.0 : α)), ((-180.0 : α), b.east)]

@[nospecialize] def Gen.bin.serve.intersects {α : Type} [Num α] (a : (Gen.api.crs.BBox α)) (b : (Gen.api.crs.BBox α)) : Bool :=
  ((decide (a.south ≤ b.north)) && (decide (b.south ≤ a.north))) && (((Gen.bin.serve.spans (α := α)) a).any (fun ((w1, e1) : (α × α)) => ((Gen.bin.serve.spans (α := α)) b).any (fun ((w2, e2) : (α × α)) => (decide (w1 ≤ e2)) && (decide (w2 ≤ e1)))))

@[nospecialize] def Gen.bin.serve.is_horizontal {α : Type} [Num α] (kind : Gen.api.catalog.CatalogKind) : Bool :=
  match kind with | Gen.api.catalog.CatalogKind.Geographic2D | Gen.api.catalog.CatalogKind.Geographic3D | Gen.api.catalog.CatalogKind.Projected | Gen.api.catalog.CatalogKind.DerivedProjected | Gen.api.catalog.CatalogKind.Geocentric | Gen.api.catalog.CatalogKind.Compound => true | _ => false

@[nospecialize] def Gen.bin.serve.kind_name {α : Type} [Num α] (kind : Gen.api.catalog.CatalogKind) : String :=
  match kind with | Gen.api.catalog.CatalogKind.Geographic2D => "geographic 2D" | Gen.api.catalog.CatalogKind.Geographic3D => "geographic 3D" | Gen.api.catalog.CatalogKind.Geocentric => "geocentric" | Gen.api.catalog.CatalogKind.Projected => "projected" | Gen.api.catalog.CatalogKind.DerivedProjected => "derived projected" | Gen.api.catalog.CatalogKind.Vertical => "vertical" | Gen.api.catalog.CatalogKind.Compound => "compound" | Gen.api.catalog.CatalogKind.Engineering => "engineering" | _ => "other"

@[nospecialize] def Gen.bin.serve.words_of {α : Type} [Num α] (p : (Array (String × String))) : (Array String) :=
  (Rs.words ((Option.map (fun (q : String) => Rs.lower q) (Rs.mapGet p "q")).getD default)).map (fun (x__ : String) => x__)

@[nospecialize] def Gen.bin.serve.crs_list {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (p : (Array (String × String))) : String := Id.run do
  let words := (Gen.bin.serve.words_of (α := α)) p
  let scope := (Option.map (fun (x__ : String) => x__) (Rs.mapGet p "scope")).getD "horizontal"
  let area := (((Gen.bin.serve.bbox_param (α := α)) p).or (do
          let f := fun (k : String) => (Rs.mapGet p k).bind (fun (v : String) => (Rs.parseF v : Except Unit α).toOption)
          let t'1 ← f "lon"
          let t'2 ← f "lat"
          let t'3 ← f "lon"
          let t'4 ← f "lat"
          some ((Gen.api.crs.BBox.new (α := α)) t'1 t'2 t'3 t'4)))
  let at_point := Rs.mapHas p "lon"
  let limit := ((Rs.mapGet p "limit").bind (fun (l : String) => (Rs.parseInt 0 (2 ^ 64 - 1) l).toOption)).getD (60 : Int)
  let mut seen : (Array String) := #[]
  let mut exact' : (Array String) := #[]
  let mut rest : (Array String) := #[]
  for e in state.catalog do
    let wanted := match scope with | "vertical" => decide (e.kind = Gen.api.catalog.CatalogKind.Vertical) | "all" => true | _ => (Gen.bin.serve.is_horizontal (α := α)) e.kind
    if (¬ (wanted = true)) ∨ (e.deprecated = true) then
      continue
    let t'5 := (area, e.area_of_use)
    match t'5 with
    | (some a, some b) =>
      if (¬ (((Gen.bin.serve.intersects (α := α)) a b) = true)) then
        continue
      else
        match t'5 with
        | (some _, none) =>
          if (at_point = true) then
            continue
          else
            match t'5 with
            | _ =>
              pure ()
        | _ =>
          match t'5 with
          | _ =>
            pure ()
    | _ =>
      match t'5 with
      | (some _, none) =>
        if (at_point = true) then
          continue
        else
          match t'5 with
          | _ =>
            pure ()
      | _ =>
        match t'5 with
        | _ =>
          pure ()
    let code := e.authority ++ ":" ++ e.code
    let hay := Rs.lower (code ++ " " ++ e.name)
    let mut t'6 : Bool := !(words.all (fun (w : String) => Rs.contains hay (Rs.pStr w)))
    if ¬ t'6 then
      let t'7 := !(seen.contains code)
      seen := Rs.setPut (some Rs.cmpS) seen code
      t'6 := !t'7
    if t'6 = true then
      continue
    let item := "{\"code\":" ++ ((Gen.bin.serve.js (α := α)) code) ++ ",\"name\":" ++ ((Gen.bin.serve.js (α := α)) e.name) ++ ",\"kind\":" ++ ((Gen.bin.serve.js (α := α)) ((Gen.bin.serve.kind_name (α := α)) e.kind)) ++ ",\"area\":" ++ ((Gen.bin.serve.js (α := α)) (e.area_name.getD "")) ++ ",\"bbox\":" ++ ((Gen.bin.serve.bbox_json (α := α)) e.area_of_use) ++ "}"
    let is_exact := (decide ((Int.ofNat words.size) = (1 : Int))) && ((decide ((Rs.lower code) = (Rs.idx words (0 : Int)))) || (decide ((Rs.lower e.code) = (Rs.idx words (0 : Int)))))
    if is_exact = true then
      exact' := exact'.push item
    else
      rest := rest.push item
  exact' := exact' ++ rest
  exact' := Rs.slice exact' 0 limit
  return "[" ++ (Rs.join exact' ",") ++ "]"

@[nospecialize] def Gen.bin.serve.State.grids_changed {α : Type} [Num α] (self : (Gen.bin.serve.State α)) : (Gen.bin.serve.Built α) :=
  (let downloads := (Gen.bin.serve.State.built' (α := α) self).downloads + (1 : Int); ({ ((Gen.bin.serve.Built.new (α := α)) self.offline) with downloads := downloads } : (Gen.bin.serve.Built α)))

@[nospecialize] def Gen.bin.serve.download_grid {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (p : (Array (String × String))) : Gen.bin.serve.Reply := Id.run do
  let name := (Rs.mapGet p "name").filter (fun (n : String) => ((!n.isEmpty) && (!(Rs.contains n (Rs.pAny #['/', '\\'])))) && (!(Rs.contains n (Rs.pStr ".."))))
  let some name'1 := name
    | return (Gen.bin.serve.error (α := α)) "a grid file name is required"
  let dir := Gen.api.context.Context.user_directory (α := α) state.offline
  match (Gen.outside.create_dir_all (α := α)) dir with
  | .error e =>
    return (Gen.bin.serve.error (α := α)) (dir ++ ": " ++ (Gen.outside.IoError.to_string (α := α) e))
  | _ =>
    pure ()
  let url := (Rs.trimEndMatches (Gen.api.context.Context.endpoint (α := α) state.offline) (Rs.pChar '/')) ++ "/" ++ name'1
  match (Gen.projsync.download (α := α)) dir url with
  | .ok path =>
    return (Gen.bin.serve.json (α := α)) ("{\"path\":" ++ ((Gen.bin.serve.js (α := α)) path) ++ "}")
  | .error e =>
    return (Gen.bin.serve.error (α := α)) ("download of " ++ (Gen.projsync.DownloadError.url' (α := α) e) ++ " failed")

@[nospecialize] def Gen.bin.serve.num_f64 {α : Type} [Num α] (n : Int) : α :=
  (Num.ofInt ((if 0 ≤ n ∧ n ≤ (2 ^ 32 - 1) then Except.ok n else Except.error ()).toOption.getD ((2 ^ 32 - 1) : Int)) : α)

@[nospecialize] def Gen.bin.serve.undulation {α : Type} [Num α] (z : α) : α :=
  if (Num.isFinite z) = true then (Num.toF32 ((Num.round (z * (100.0 : α))) / (100.0 : α))) else (Num.nan : α)

@[nospecialize] def Gen.bin.serve.geoid {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (p : (Array (String × String))) : Gen.bin.serve.Reply := Id.run do
  let some name := Rs.mapGet p "grid"
    | return (Gen.bin.serve.error (α := α)) "grid is required"
  if (((Rs.contains name (Rs.pAny #['/', '\\'])) = true) ∨ ((Rs.contains name (Rs.pStr "..")) = true)) ∨ (¬ (((Gen.bin.serve.grid_is_local (α := α)) state name) = true)) then
    return (Gen.bin.serve.error (α := α)) "unknown grid"
  let step := Rs.clampF ((((Rs.mapGet p "step").bind (fun (s : String) => (Gen.bin.serve.number (α := α)) s)).filter (fun (s : α) => Num.isFinite s)).getD (0.5 : α)) (0.1 : α) (2.0 : α)
  let h := Rs.satInt 0 (2 ^ 64 - 1) (Num.round ((180.0 : α) / step))
  let (w, rows) := ((2 : Int) * h, h + (1 : Int))
  let step'1 := (180.0 : α) / ((Gen.bin.serve.num_f64 (α := α)) h)
  let mut builder := Gen.proj.ProjBuilder.new (α := α)
  let t'4 := Gen.proj.ProjBuilder.enable_network (α := α) builder false
  match t'4 with
  | .ok (t'2, t'3) =>
    builder := t'3
  | .error _ => pure ()
  for path in Gen.api.context.Context.search_paths (α := α) state.offline do
    let t'7 := Gen.proj.ProjBuilder.set_search_paths (α := α) builder path
    match t'7 with
    | .ok t'6 =>
      builder := t'6
    | .error _ => pure ()
    if (Except.map (fun _ => ()) t'7).toOption.isNone = true then
      return (Gen.bin.serve.error (α := α)) "a search path is not valid UTF-8"
  let mut t'8 : (Gen.proj.Proj α) := default
  match Gen.proj.ProjBuilder.proj (α := α) builder ("+proj=vgridshift +grids=" ++ name ++ " +multiplier=1") with
  | .ok op =>
    t'8 := op
  | .error e =>
    return (Gen.bin.serve.error (α := α)) (name ++ " is not a vertical grid: " ++ ((Gen.proj.ProjCreateError.fmt (α := α) e "").toOption.getD ""))
  let op := t'8
  let values := (Rs.rangeI (0 : Int) (rows * w)).map (fun (i : Int) => (let lon := Rs.toRadians ((-180.0 : α) + (step'1 * ((Gen.bin.serve.num_f64 (α := α)) (Int.tmod i w)))); let lat := Rs.toRadians ((-90.0 : α) + (step'1 * ((Gen.bin.serve.num_f64 (α := α)) (Int.tdiv i w)))); (Option.map (fun ((_, _, z) : (α × α × α)) => (Gen.bin.serve.undulation (α := α)) z) (Gen.proj.Proj.convert_xyz (α := α) op lon lat (0.0 : α)).toOption).getD (Num.nan : α)))
  let finite := fun (_ : Unit) => values.filter (fun (v : α) => Num.isFinite v)
  let min' := (finite ()).foldl (fun (a : α) (b : α) => if b < a then b else a) (Num.infinity : α)
  let max' := (finite ()).foldl (fun (a : α) (b : α) => if b > a then b else a) (-Num.infinity : α)
  if ¬ ((Num.isFinite min') = true) then
    return (Gen.bin.serve.error (α := α)) (name ++ " has no value on the Earth grid")
  let mut r := (Gen.bin.serve.reply (α := α)) "200 OK" "application/octet-stream" (values.flatMap (fun (v : α) => (Gen.outside.single_bytes (α := α)) v))
  let meta' := "{\"w\":" ++ (toString w) ++ ",\"h\":" ++ (toString rows) ++ ",\"lon0\":-180,\"lat0\":-90,\"step\":" ++ ((Gen.bin.serve.num (α := α)) step'1) ++ ",\"min\":" ++ (Num.disp min') ++ ",\"max\":" ++ (Num.disp max') ++ "}"
  r := ({ r with extra := "X-Geoid: " ++ ((Gen.bin.serve.header_value (α := α)) meta') ++ "\r\n" } : Gen.bin.serve.Reply)
  return r

@[nospecialize] def Gen.bin.serve.GRID_EXTENSIONS {α : Type} [Num α] : (Array String) :=
  #["tif", "tiff", "gtx", "gsb", "byn", "ct2",
    "lla", "json", "gvb"]

structure Gen.bin.serve.GridFile where
  path : String
  dir : String
  name : String
  ext : String
  size : Int
  modified : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.serve.grid_item {α : Type} [Num α] (f : Gen.bin.serve.GridFile) : String :=
  (let (format_name, extent) := match (Gen.info.grid_info (α := α)) f.name with | some g => (let deg := fun (v : α) => if (Num.abs v) ≤ (Rs.tau : α) then (Rs.toDegrees v) else v; let extent := "[" ++ ((Gen.bin.serve.num (α := α)) (deg g.lower_left.lon)) ++ "," ++ ((Gen.bin.serve.num (α := α)) (deg g.lower_left.lat)) ++ "," ++ ((Gen.bin.serve.num (α := α)) (deg g.upper_right.lon)) ++ "," ++ ((Gen.bin.serve.num (α := α)) (deg g.upper_right.lat)) ++ "]"; (g.format, extent)) | none => (f.ext, "null"); let vertical := ((Gen.projections.gridshift.public'.VerticalShiftGridSet.open' (α := α)) f.name).toOption.isSome; "{\"name\":" ++ ((Gen.bin.serve.js (α := α)) f.name) ++ ",\"dir\":" ++ ((Gen.bin.serve.js (α := α)) f.dir) ++ ",\"size\":" ++ (toString f.size) ++ ",\"modified\":" ++ (toString f.modified) ++ ",\"format\":" ++ ((Gen.bin.serve.js (α := α)) format_name) ++ ",\"extent\":" ++ extent ++ ",\"vertical\":" ++ (toString vertical) ++ "}")

@[nospecialize] def Gen.bin.serve.local_grids {α : Type} [Num α] (state : (Gen.bin.serve.State α)) : String := Id.run do
  let mut found : (Array Gen.bin.serve.GridFile) := #[]
  for dir in (Gen.bin.serve.grid_dirs (α := α)) state do
    let some read := (Gen.outside.entries (α := α)) dir
      | continue
    let mut files := read.filter (fun (name : String) => (Gen.outside.is_file (α := α)) (Rs.pathJoin dir name))
    files := Rs.sortBy Rs.cmpS files
    for name in files do
      let path := Rs.pathJoin dir name
      let ext : String := (Option.map (fun (e : String) => Rs.lower e) ((Gen.outside.extension (α := α)) path)).getD default
      if (¬ (((Gen.bin.serve.GRID_EXTENSIONS (α := α) : (Array String)).contains ext) = true)) ∨ (name = "files.geojson") then
        continue
      let size := (Option.map (fun (bytes : (Array Int)) => Int.ofNat bytes.size) ((Gen.outside.file_bytes (α := α)) path)).getD (0 : Int)
      let modified := ((Gen.outside.modified (α := α)) path).getD (0 : Int)
      found := found.push ({ path := path, dir := dir, name := name, ext := ext, size := size, modified := modified } : Gen.bin.serve.GridFile)
  let cached := fun (f : Gen.bin.serve.GridFile) => Option.map (fun (c : (Int × Int × String)) => c.2.2) ((Rs.mapGet state.grids f.path).filter (fun (c : (Int × Int × String)) => decide ((c.1, c.2.1) = (f.size, f.modified))))
  let items := found.map (fun (f : Gen.bin.serve.GridFile) => (cached f).getD ((Gen.bin.serve.grid_item (α := α)) f))
  return "[" ++ (Rs.join items ",") ++ "]"

@[nospecialize] def Gen.bin.serve.index {α : Type} [Num α] (state : (Gen.bin.serve.State α)) : (Except String (Gen.projsync.Index α)) := do
  let dir := Gen.api.context.Context.user_directory (α := α) state.offline
  let t'1 ← Except.mapError (fun (e : Gen.outside.IoError) => dir ++ ": " ++ (Gen.outside.IoError.to_string (α := α) e)) ((Gen.outside.create_dir_all (α := α)) dir)
  let path := Rs.pathJoin dir (Gen.projsync.INDEX_FILE_NAME (α := α) : String)
  let now := Gen.outside.unix_seconds (α := α)
  let fresh := (Option.map (fun (at' : Int) => (decide (at' ≤ now)) && (decide ((now - at') < (86400 : Int)))) ((Gen.outside.modified (α := α)) path)).getD false
  if ¬ (fresh = true) then
    let url := (Rs.trimEndMatches (Gen.api.context.Context.endpoint (α := α) state.offline) (Rs.pChar '/')) ++ "/" ++ (Gen.projsync.INDEX_FILE_NAME (α := α) : String)
    let t'2 ← Except.mapError (fun (e : Gen.projsync.DownloadError) => "download of " ++ (Gen.projsync.DownloadError.url' (α := α) e) ++ " failed") ((Gen.projsync.download (α := α)) dir url)
  let t'3 ← Except.mapError (fun (e : Gen.outside.IoError) => Gen.outside.IoError.to_string (α := α) e) ((Gen.outside.read_to_string (α := α)) path)
  let text := t'3
  Except.mapError (fun (e : Gen.projsync.IndexError) => "IndexError(" ++ (Rs.quoted ((Gen.projsync.IndexError.fmt (α := α) e "").toOption.getD "")) ++ ")") ((Gen.projsync.Index.parse (α := α)) text)

@[nospecialize] def Gen.bin.serve.remote_grids {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (p : (Array (String × String))) : Gen.bin.serve.Reply := Id.run do
  let mut t'1 : (Gen.projsync.Index α) := default
  match (Gen.bin.serve.index (α := α)) state with
  | .ok i =>
    t'1 := i
  | .error e =>
    return (Gen.bin.serve.error (α := α)) e
  let index := t'1
  let words := (Gen.bin.serve.words_of (α := α)) p
  let area := (Gen.bin.serve.bbox_param (α := α)) p
  let dirs := (Gen.bin.serve.grid_dirs (α := α)) state
  let mut items : (Array String) := #[]
  for e in Gen.projsync.Index.entries' (α := α) index do
    if (e.version_removed.isSome = true) ∨ ((Rs.endsWith e.name (Rs.pStr ".txt")) = true) then
      continue
    let bbox := match e.geometry with | Gen.projsync.Geometry.Bounds west south east north => some ((Gen.api.crs.BBox.new (α := α)) west south east north) | Gen.projsync.Geometry.World south north => some ((Gen.api.crs.BBox.new (α := α)) (-180.0 : α) south (180.0 : α) north) | _ => none
    match (area, bbox) with
    | (some a, some b) =>
      if ¬ (((Gen.bin.serve.intersects (α := α)) a b) = true) then
        continue
    | _ =>
      pure ()
    let hay := Rs.lower (e.name ++ " " ++ (e.source_id.getD "") ++ " " ++ (e.area_of_use.getD ""))
    if ¬ ((words.all (fun (w : String) => Rs.contains hay (Rs.pStr w))) = true) then
      continue
    items := items.push ("{\"name\":" ++ ((Gen.bin.serve.js (α := α)) e.name) ++ ",\"source\":" ++ ((Gen.bin.serve.js (α := α)) (e.source_id.getD "")) ++ ",\"area\":" ++ ((Gen.bin.serve.js (α := α)) (e.area_of_use.getD "")) ++ ",\"size\":" ++ (toString e.file_size) ++ ",\"bbox\":" ++ ((Gen.bin.serve.bbox_json (α := α)) bbox) ++ ",\"local\":" ++ (toString (dirs.any (fun (d : String) => Gen.outside.is_file (α := α) (Rs.pathJoin d e.name)))) ++ "}")
    if (Int.ofNat items.size) ≥ (300 : Int) then
      break
  return (Gen.bin.serve.json (α := α)) ("[" ++ (Rs.join items ",") ++ "]")

@[nospecialize] def Gen.bin.serve.status {α : Type} [Num α] (state : (Gen.bin.serve.State α)) : String :=
  (let paths := (Gen.api.context.Context.search_paths (α := α) state.offline).map (fun (p : String) => (Gen.bin.serve.js (α := α)) p); "{\"proj\":" ++ ((Gen.bin.serve.js (α := α)) ((Gen.api.metadata.ProjVersion.fmt (α := α) (Gen.api.metadata.proj_version (α := α)) "").toOption.getD "")) ++ ",\"version\":" ++ ((Gen.bin.serve.js (α := α)) ((Rs.World.builtWith "CARGO_PKG_VERSION").getD "")) ++ ",\"network_feature\":" ++ (toString false) ++ ",\"user_directory\":" ++ ((Gen.bin.serve.js (α := α)) (Gen.api.context.Context.user_directory (α := α) state.offline)) ++ ",\"search_paths\":[" ++ (Rs.join paths ",") ++ "],\"endpoint\":" ++ ((Gen.bin.serve.js (α := α)) (Gen.api.context.Context.endpoint (α := α) state.offline)) ++ ",\"crs_count\":" ++ (toString (Int.ofNat state.catalog.size)) ++ "}")

@[nospecialize] def Gen.bin.serve.lonlat {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (crs : String) (point : (Gen.api.point.Point α)) (network : Gen.api.context.Network) : String :=
  (let to_wgs84 := (Gen.bin.serve.State.transformer (α := α) state crs "EPSG:4326" network).bind (fun (t : (Gen.api.transformer.Transformer α)) => Except.mapError (fun (e : Gen.api.error.Error) => (Gen.api.error.Error.fmt (α := α) e "").toOption.getD "") (Gen.api.transformer.Transformer.forward (α := α) t point)); (let t'1 := to_wgs84; match t'1 with | .ok q => (if (((Num.isFinite q.x) = true) ∧ ((Num.isFinite q.y) = true)) then ("[" ++ ((Gen.bin.serve.num (α := α)) q.x) ++ "," ++ ((Gen.bin.serve.num (α := α)) q.y) ++ "]") else (match t'1 with | _ => "null")) | _ => (match t'1 with | _ => "null")))

@[nospecialize] def Gen.bin.serve.transform {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (p : (Array (String × String))) : Gen.bin.serve.Reply := Id.run do
  let (some src, some dst) := (Rs.mapGet p "src", Rs.mapGet p "dst")
    | return (Gen.bin.serve.error (α := α)) "src and dst are required"
  let mut t'1 : (α × α) := default
  match ((Rs.mapGet p "x").bind (fun (v : String) => (Gen.bin.serve.angle (α := α)) v), (Rs.mapGet p "y").bind (fun (v : String) => (Gen.bin.serve.angle (α := α)) v)) with
  | (some x, some y) =>
    t'1 := (x, y)
  | _ =>
    return (Gen.bin.serve.error (α := α)) "x and y must be numbers, or angles such as 48°51'24\"N"
  let (x, y) := t'1
  let mut t'2 : α := default
  match (Rs.mapGet p "z").filter (fun (v : String) => !(Rs.trim v).isEmpty) with
  | none =>
    t'2 := (0.0 : α)
  | some v =>
    match (Gen.bin.serve.number (α := α)) v with
    | some z =>
      t'2 := z
    | none =>
      return (Gen.bin.serve.error (α := α)) "the height must be a number"
  let z := t'2
  let mut t'3 : (Option α) := default
  match (Rs.mapGet p "t").filter (fun (v : String) => !(Rs.trim v).isEmpty) with
  | none =>
    t'3 := none
  | some v =>
    match (Gen.bin.serve.number (α := α)) v with
    | some t =>
      t'3 := some t
    | none =>
      return (Gen.bin.serve.error (α := α)) "the epoch must be a decimal year, such as 2024.5"
  let epoch := t'3
  let network := if ((Option.map (fun (n : String) => decide (n = "1")) (Rs.mapGet p "network")).getD false) = true then Gen.api.context.Network.Enabled else Gen.api.context.Network.Disabled
  let mut t'4 : (Gen.api.transformer.Transformer α) := default
  match Gen.bin.serve.State.transformer (α := α) state src dst network with
  | .ok t =>
    t'4 := t
  | .error e =>
    return (Gen.bin.serve.error (α := α)) e
  let t := t'4
  let mut input := (Gen.api.point.Point.xyz (α := α)) x y z
  match epoch with
  | some epoch'5 =>
    input := ({ input with t := epoch'5 } : (Gen.api.point.Point α))
  | _ =>
    pure ()
  let mut t'8 : (Gen.api.point.Point α) := default
  match Gen.api.transformer.Transformer.forward (α := α) t input with
  | .ok q =>
    t'8 := q
  | .error e =>
    return (Gen.bin.serve.error (α := α)) ((Gen.api.error.Error.fmt (α := α) e "").toOption.getD "")
  let out := t'8
  let used := (Option.map (fun (op : (Gen.api.transformer.OperationInfo α)) => (Gen.bin.serve.operation_json (α := α)) state op) (Gen.api.transformer.Transformer.last_used_operation (α := α) t)).getD ((fun (_ : Unit) => "null") ())
  let candidates : (Array String) := ((Gen.api.transformer.Transformer.operations (α := α) t).toOption.getD default).map (fun (op : (Gen.api.transformer.OperationInfo α)) => (Gen.bin.serve.operation_json (α := α)) state op)
  return (Gen.bin.serve.json (α := α)) ("{\"x\":" ++ ((Gen.bin.serve.num (α := α)) out.x) ++ ",\"y\":" ++ ((Gen.bin.serve.num (α := α)) out.y) ++ ",\"z\":" ++ ((Gen.bin.serve.num (α := α)) out.z) ++ ",\"used\":" ++ used ++ ",\"candidates\":[" ++ (Rs.join candidates ",") ++ "],\"src_lonlat\":" ++ ((Gen.bin.serve.lonlat (α := α)) state src input network) ++ ",\"dst_lonlat\":" ++ ((Gen.bin.serve.lonlat (α := α)) state dst out network) ++ "}")

@[nospecialize] def Gen.bin.serve.route {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (path : String) (p : (Array (String × String))) : Gen.bin.serve.Reply :=
  match path with | "/" | "/index.html" => (Gen.bin.serve.reply (α := α)) "200 OK" "text/html; charset=utf-8" (Rs.bytes (Gen.bin.serve.PAGE (α := α) : String)) | "/api/status" => (Gen.bin.serve.json (α := α)) ((Gen.bin.serve.status (α := α)) state) | "/api/crs" => (Gen.bin.serve.json (α := α)) ((Gen.bin.serve.crs_list (α := α)) state p) | "/api/crs/info" => (Gen.bin.serve.crs_info (α := α)) state p | "/api/transform" => (Gen.bin.serve.transform (α := α)) state p | "/api/grids" => (Gen.bin.serve.json (α := α)) ((Gen.bin.serve.local_grids (α := α)) state) | "/api/geoid" => (Gen.bin.serve.geoid (α := α)) state p | "/api/grids/remote" => (Gen.bin.serve.remote_grids (α := α)) state p | "/api/grids/download" => (Gen.bin.serve.download_grid (α := α)) state p | _ => (Gen.bin.serve.reply (α := α)) "404 Not Found" "text/plain; charset=utf-8" (Rs.bytes "not found")

@[nospecialize] def Gen.bin.serve.handle {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (stream : Gen.outside.Stream) : Gen.outside.Stream := Id.run do
  let mut stream := stream
  let mut first : String := ""
  let t'4 := Gen.outside.Stream.read_line (α := α) stream first
  match t'4 with
  | .ok (t'1, t'2, t'3) =>
    stream := t'2
    first := t'3
  | .error _ => pure ()
  if (Except.map (fun x => x.1) t'4).toOption.isNone = true then
    return stream
  let (t'5, t'6) := Gen.bin.serve.headers (α := α) stream
  stream := t'6
  let (length, expects_continue) := t'5
  if expects_continue = true then
    let t'9 := Gen.outside.Stream.write_all (α := α) stream (Rs.bytes "HTTP/1.1 100 Continue\r\n\r\n")
    match t'9 with
    | .ok t'8 =>
      stream := t'8
    | .error _ => pure ()
  let mut parts := Rs.words first
  let t'10 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let t'11 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let (method, target) := (t'10.getD "", t'11.getD "/")
  let (path, query) := (Rs.splitOnce target (Rs.pChar '?')).getD (target, "")
  let params := (Gen.bin.serve.parse_query (α := α)) query
  let length'12 := length.getD (0 : Int)
  let mut t'13 : Gen.bin.serve.Reply := default
  let t'14 := method
  match t'14 with
  | "GET" =>
    t'13 := (Gen.bin.serve.route (α := α)) state path params
  | "POST" =>
    if ((path = "/api/transform/batch") ∧ (length'12 ≤ (Gen.bin.serve.MAX_BODY (α := α) : Int))) then
      let t'19 := Gen.outside.Stream.read_exact_len (α := α) stream length'12
      match t'19 with
      | .ok (t'17, t'18) =>
        stream := t'18
      | .error _ => pure ()
      match Except.map (fun x => x.1) t'19 with
      | .ok body =>
        t'13 := (Gen.bin.serve.batch (α := α)) state params (Rs.fromUtf8Lossy body)
      | .error e =>
        t'13 := (Gen.bin.serve.error (α := α)) (Gen.outside.IoError.to_string (α := α) e)
    else
      match t'14 with
      | _ =>
        t'13 := (Gen.bin.serve.error (α := α)) "unsupported request"
  | _ =>
    match t'14 with
    | _ =>
      t'13 := (Gen.bin.serve.error (α := α)) "unsupported request"
  let reply := t'13
  let head := "HTTP/1.1 " ++ reply.status ++ "\r\nContent-Type: " ++ reply.content_type ++ "\r\nContent-Length: " ++ (toString (Int.ofNat reply.body.size)) ++ "\r\nCache-Control: no-store\r\nConnection: close\r\n" ++ reply.extra ++ "\r\n"
  let t'24 := Gen.outside.Stream.write_all (α := α) stream (Rs.bytes head)
  match t'24 with
  | .ok t'23 =>
    stream := t'23
  | .error _ => pure ()
  if (Except.map (fun _ => ()) t'24).toOption.isSome = true then
    let t'27 := Gen.outside.Stream.write_all (α := α) stream reply.body
    match t'27 with
    | .ok t'26 =>
      stream := t'26
    | .error _ => pure ()
  return stream

@[nospecialize] def Gen.bin.serve.served {α : Type} [Num α] (state : (Gen.bin.serve.State α)) (callers : (Array Gen.outside.Stream)) : (Array Gen.outside.Stream) := Id.run do
  let mut done : (Array Gen.outside.Stream) := #[]
  for caller in callers do
    let mut stream := caller
    let t'2 := Gen.bin.serve.handle (α := α) state stream
    stream := t'2
    done := done.push stream
  return done

@[nospecialize] def Gen.bin.serve.run {α : Type} [Num α] (args : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut port := (Gen.bin.serve.DEFAULT_PORT (α := α) : Int)
  let mut open' := false
  let mut it := args
  for _ in [0:Rs.loopFuel] do
    let t'1 := Rs.getO it 0
    it := Rs.slice it 1 (Int.ofNat it.size)
    let some arg := t'1
      | break
    match arg with
    | "--port" =>
      let t'3 := Rs.getO it 0
      it := Rs.slice it 1 (Int.ofNat it.size)
      match t'3.bind (fun (p : String) => (Rs.parseInt 0 (2 ^ 16 - 1) p).toOption) with
      | some p =>
        port := p
      | none =>
        let t'5 := Gen.outside.Sink.print (α := α) err_stream "proj-rs serve: --port takes a number\n"
        err_stream := t'5
        return ((1 : Int), out_stream, err_stream)
    | "--open" =>
      open' := true
    | "-h" | "--help" =>
      let t'9 := Gen.outside.Sink.print (α := α) out_stream ("usage: proj-rs serve [--port N] [--open]\n\nServes a conversion page on http://localhost:N/ (default " ++ (toString (Gen.bin.serve.DEFAULT_PORT (α := α) : Int)) ++ ").\n")
      out_stream := t'9
      return ((0 : Int), out_stream, err_stream)
    | other =>
      let t'12 := Gen.outside.Sink.print (α := α) err_stream ("proj-rs serve: unknown argument '" ++ other ++ "'\n")
      err_stream := t'12
      return ((1 : Int), out_stream, err_stream)
  let mut t'13 : (Array Gen.outside.Stream) := default
  match (Gen.outside.listen (α := α)) port with
  | .ok callers =>
    t'13 := callers
  | .error e =>
    let why := Gen.outside.IoError.to_string (α := α) e
    let t'15 := Gen.outside.Sink.print (α := α) err_stream ("proj-rs serve: cannot listen on 127.0.0.1:" ++ (toString port) ++ ": " ++ why ++ "\n")
    err_stream := t'15
    return ((1 : Int), out_stream, err_stream)
  let callers := t'13
  let url := "http://127.0.0.1:" ++ (toString port) ++ "/"
  let t'17 := Gen.outside.Sink.print (α := α) out_stream ("proj-rs serve: " ++ url ++ " (Ctrl+C to stop)\n")
  out_stream := t'17
  if open' = true then
    let t'19 := Gen.bin.serve.open_browser (α := α) url err_stream
    err_stream := t'19
  return ((0 : Int), out_stream, err_stream)

@[nospecialize] def Gen.bin.serve.download_grid_without_network {α : Type} [Num α] (_ : (Gen.bin.serve.State α)) (_ : (Array (String × String))) : Gen.bin.serve.Reply :=
  (Gen.bin.serve.error (α := α)) "proj-rs was built without the `network` feature"

@[nospecialize] def Gen.bin.serve.remote_grids_without_network {α : Type} [Num α] (_ : (Gen.bin.serve.State α)) (_ : (Array (String × String))) : Gen.bin.serve.Reply :=
  (Gen.bin.serve.error (α := α)) "proj-rs was built without the `network` feature"

end ProjModel
