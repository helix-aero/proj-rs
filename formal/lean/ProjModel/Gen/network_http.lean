-- Written by formal/extract from src/network_http.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network_http.HttpReply where
  status : Int
  headers : (Array (String × String))
  body : (Array Int)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.network_http.header_value {α : Type} [Num α] (headers : (Array (String × String))) (name : String) : (Option String) :=
  Option.map (fun ((_, value) : (String × String)) => value) (headers.find? (fun ((key, _) : (String × String)) => decide (key = name)))

structure Gen.network_http.HttpTarget where
  https : Bool
  host : String
  port : Int
  path : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.network_http.bypasses_proxy {α : Type} [Num α] (host : String) : Bool := Id.run do
  let some list := ((Gen.network.nonempty_env (α := α)) "no_proxy").or ((Gen.network.nonempty_env (α := α)) "NO_PROXY")
    | return false
  let host'1 := Rs.lower host
  return (((Rs.split list (Rs.pChar ',')).map (fun (entry : String) => Rs.lower (Rs.trimStartMatches (Rs.trim entry) (Rs.pChar '.')))).filter (fun (entry : String) => !entry.isEmpty)).any (fun (entry : String) => ((decide (entry = "*")) || (decide (host'1 = entry))) || (Rs.endsWith host'1 (Rs.pStr ("." ++ entry))))

@[nospecialize] def Gen.network_http.split_host_port {α : Type} [Num α] (authority : String) (default_port : Int) : (Option (String × Int)) := do
  match Rs.stripPrefix authority (Rs.pChar '[') with
  | some rest =>
    let t'1 ← Rs.splitOnce rest (Rs.pChar ']')
    let (host, tail) := t'1
    if host.isEmpty = true then
      return (← none)
    let mut t'2 : Int := default
    match Rs.stripPrefix tail (Rs.pChar ':') with
    | some port =>
      if port.isEmpty = true then
        return (← none)
      let t'3 ← (Rs.parseInt 0 (2 ^ 16 - 1) port).toOption
      t'2 := t'3
    | _ =>
      if tail.isEmpty = true then
        t'2 := default_port
      else
        return (← none)
    let port := t'2
    return (← some (host, port))
  | _ =>
    pure ()
  match Rs.rsplitOnce authority (Rs.pChar ':') with
  | some (host, port) =>
    if ((¬ (host.isEmpty = true)) ∧ (¬ (port.isEmpty = true))) ∧ (((Rs.bytes port).all (fun (byte : Int) => Rs.isDigit byte)) = true) then
      let t'4 ← (Rs.parseInt 0 (2 ^ 16 - 1) port).toOption
      return (← some (host, t'4))
  | _ =>
    pure ()
  if authority.isEmpty = true then
    return (← none)
  some (authority, default_port)

@[nospecialize] def Gen.network_http.https_proxy {α : Type} [Num α] (target : Gen.network_http.HttpTarget) : (Option (String × Int)) := do
  if (¬ (target.https = true)) ∨ (((Gen.network_http.bypasses_proxy (α := α)) target.host) = true) then
    return (← none)
  let t'1 ← ((Gen.network.nonempty_env (α := α)) "https_proxy").or ((Gen.network.nonempty_env (α := α)) "HTTPS_PROXY")
  let value := t'1
  let rest := ((Rs.stripPrefix value (Rs.pStr "http://")).or (Rs.stripPrefix value (Rs.pStr "https://"))).getD value
  let t'2 ← Rs.getO (Rs.split rest (Rs.pChar '/')) 0
  let authority := t'2
  if (authority.isEmpty = true) ∨ ((Rs.contains authority (Rs.pChar '@')) = true) then
    return (← none)
  (Gen.network_http.split_host_port (α := α)) authority (80 : Int)

@[nospecialize] def Gen.network_http.note_transient {α : Type} [Num α] : Bool :=
  true

@[nospecialize] def Gen.network_http.io_step {α : Type} [Num α] {T' : Type} [Inhabited T'] (result : (Except Gen.outside.IoError T')) : ((Option T') × Bool) :=
  match result with | .ok value => (some value, false) | .error error => (let transient := match Gen.outside.IoError.kind (α := α) error with | Gen.outside.ErrorKind.ConnectionReset | Gen.outside.ErrorKind.ConnectionAborted | Gen.outside.ErrorKind.BrokenPipe | Gen.outside.ErrorKind.TimedOut | Gen.outside.ErrorKind.WouldBlock | Gen.outside.ErrorKind.UnexpectedEof => true | _ => false; (none, transient && (Gen.network_http.note_transient (α := α))))

@[nospecialize] def Gen.network_http.HttpTarget.uri_host {α : Type} [Num α] (self : Gen.network_http.HttpTarget) : String :=
  if (Rs.contains self.host (Rs.pChar ':')) = true then ("[" ++ self.host ++ "]") else self.host

@[nospecialize] def Gen.network_http.tunnel_status {α : Type} [Num α] (head : (Array Int)) : (Option String) := do
  let t'1 ← (Rs.fromUtf8 head).toOption
  let text := t'1
  let t'2 ← Rs.getO (Rs.lines text) 0
  let line := t'2
  Option.map (fun (x__ : String) => x__) (Rs.getO (Rs.words line) (1 : Int))

@[nospecialize] def Gen.network_http.open_tunnel {α : Type} [Num α] (stream : Gen.outside.Stream) (target : Gen.network_http.HttpTarget) : ((Option Gen.outside.Stream) × Bool) := Id.run do
  let mut stream := stream
  let request := "CONNECT " ++ (Gen.network_http.HttpTarget.uri_host (α := α) target) ++ ":" ++ (toString target.port) ++ " HTTP/1.1\r\nHost: " ++ (Gen.network_http.HttpTarget.uri_host (α := α) target) ++ ":" ++ (toString target.port) ++ "\r\nUser-Agent: proj-rs\r\n\r\n"
  let t'3 := Gen.outside.Stream.write_all (α := α) stream (Rs.bytes request)
  match t'3 with
  | .ok t'2 =>
    stream := t'2
  | .error _ => pure ()
  let (sent, lost) := ((Gen.network_http.io_step (α := α)) (Except.map (fun _ => ()) t'3) : ((Option Unit) × Bool))
  if sent.isNone = true then
    return (none, lost)
  let mut head : (Array Int) := #[]
  for _ in [0:Rs.loopFuel] do
    if ¬ (¬ ((#[(13 : Int), (10 : Int), (13 : Int), (10 : Int)].toList.isSuffixOf head.toList) = true)) then break
    if (Int.ofNat head.size) > (16384 : Int) then
      return (none, false)
    let t'6 := Gen.outside.Stream.read_byte (α := α) stream
    match t'6 with
    | .ok (t'4, t'5) =>
      stream := t'5
    | .error _ => pure ()
    let (read, lost'7) := ((Gen.network_http.io_step (α := α)) (Except.map (fun x => x.1) t'6) : ((Option (Option Int)) × Bool))
    let some byte := read
      | return (none, lost'7)
    let some byte'8 := byte
      | return (none, Gen.network_http.note_transient (α := α))
    head := head.push byte'8
  let some status := (Gen.network_http.tunnel_status (α := α)) head
    | return (none, false)
  let lost'9 := (match status with | "429" | "500" | "502" | "503" | "504" => true | _ => false) && (Gen.network_http.note_transient (α := α))
  if ((Rs.slen status) = (3 : Int)) ∧ ((Rs.startsWith status (Rs.pChar '2')) = true) then
    return (some stream, lost'9)
  else
    return (none, lost'9)

@[nospecialize] def Gen.network_http.connect {α : Type} [Num α] (target : Gen.network_http.HttpTarget) : ((Option Gen.outside.Stream) × Bool) := Id.run do
  let proxy := (Gen.network_http.https_proxy (α := α)) target
  let (host, port) := match proxy with | some (host, port) => (host, port) | none => (target.host, target.port)
  let (stream, lost) := ((Gen.network_http.io_step (α := α)) ((Gen.outside.Stream.connect (α := α)) host port) : ((Option Gen.outside.Stream) × Bool))
  let some stream'1 := stream
    | return (none, lost)
  match proxy with
  | some _ =>
    return (Gen.network_http.open_tunnel (α := α)) stream'1 target
  | none =>
    return (some stream'1, lost)

@[nospecialize] def Gen.network_http.decode_chunks {α : Type} [Num α] (bytes : (Array Int)) : (Option (Array Int)) := do
  let mut bytes := bytes
  let mut out := #[]
  for _ in [0:Rs.loopFuel] do
    let t'1 ← ((Rs.windowsA bytes (2 : Int)).findIdx? (fun (mark : (Array Int)) => decide (mark = #[(13 : Int), (10 : Int)]))).map Int.ofNat
    let line_end := t'1
    let t'2 ← (Rs.fromUtf8 (Rs.slice bytes (0 : Int) line_end)).toOption
    let size_text := t'2
    let t'3 ← Rs.getO (Rs.split size_text (Rs.pChar ';')) 0
    let digits := Rs.trim t'3
    if (Rs.startsWith digits (Rs.pChar '+')) = true then
      return (← none)
    let t'4 ← (Rs.parseRadix 0 (2 ^ 64 - 1) digits (16 : Int)).toOption
    let size := t'4
    bytes := Rs.slice bytes (line_end + (2 : Int)) (Int.ofNat bytes.size)
    if size = (0 : Int) then
      return (← some out)
    if (Int.ofNat bytes.size) < size then
      return (← none)
    out := out ++ (Rs.slice bytes (0 : Int) size)
    bytes := Rs.slice bytes size (Int.ofNat bytes.size)
    if ¬ ((#[(13 : Int), (10 : Int)].toList.isPrefixOf bytes.toList) = true) then
      return (← none)
    bytes := Rs.slice bytes (2 : Int) (Int.ofNat bytes.size)
  return default

@[nospecialize] def Gen.network_http.split_http {α : Type} [Num α] (raw : (Array Int)) : (Option Gen.network_http.HttpReply) := do
  let t'1 ← ((Rs.windowsA raw (4 : Int)).findIdx? (fun (mark : (Array Int)) => decide (mark = #[(13 : Int), (10 : Int), (13 : Int), (10 : Int)]))).map Int.ofNat
  let end' := t'1
  let t'2 ← (Rs.fromUtf8 (Rs.slice raw (0 : Int) end')).toOption
  let header_text := t'2
  let mut lines := Rs.split header_text (Rs.pStr "\r\n")
  let t'3 := Rs.getO lines 0
  lines := Rs.slice lines 1 (Int.ofNat lines.size)
  let t'4 ← t'3
  let t'5 ← Rs.getO (Rs.words t'4) (1 : Int)
  let t'6 ← (Rs.parseInt 0 (2 ^ 16 - 1) t'5).toOption
  let status := t'6
  let mut headers : (Array (String × String)) := #[]
  for line in lines do
    let some (name, value) := Rs.splitOnce line (Rs.pChar ':')
      | continue
    headers := headers.push (Rs.lower (Rs.trim name), Rs.trim value)
  let mut body := Rs.slice raw (end' + (4 : Int)) (Int.ofNat raw.size)
  if ((Option.map (fun (value : String) => Rs.contains (Rs.lower value) (Rs.pStr "chunked")) ((Gen.network_http.header_value (α := α)) headers "transfer-encoding")).getD false) = true then
    let t'7 ← (Gen.network_http.decode_chunks (α := α)) body
    body := t'7
  else
    match (Gen.network_http.header_value (α := α)) headers "content-length" with
    | some length =>
      let t'8 ← (Rs.parseInt 0 (2 ^ 64 - 1) length).toOption
      let length'9 := t'8
      if (Int.ofNat body.size) < length'9 then
        return (← none)
      body := Rs.slice body 0 length'9
    | _ =>
      pure ()
  some ({ status := status, headers := headers, body := body } : Gen.network_http.HttpReply)

@[nospecialize] def Gen.network_http.read_http {α : Type} [Num α] (stream : Gen.outside.Stream) (target : Gen.network_http.HttpTarget) (range : (Option String)) : ((Option Gen.network_http.HttpReply) × Bool) := Id.run do
  let mut stream := stream
  let host := if ((target.https = true) ∧ (target.port = (443 : Int))) ∨ ((¬ (target.https = true)) ∧ (target.port = (80 : Int))) then (Gen.network_http.HttpTarget.uri_host (α := α) target) else ((Gen.network_http.HttpTarget.uri_host (α := α) target) ++ ":" ++ (toString target.port))
  let range'2 := (Option.map (fun (range'1 : String) => "Range: " ++ range'1 ++ "\r\n") range).getD ((fun (_ : Unit) => "") ())
  let request := "GET " ++ target.path ++ " HTTP/1.1\r\nHost: " ++ host ++ "\r\nUser-Agent: proj-rs\r\n" ++ range'2 ++ "Connection: close\r\n\r\n"
  let t'5 := Gen.outside.Stream.write_all (α := α) stream (Rs.bytes request)
  match t'5 with
  | .ok t'4 =>
    stream := t'4
  | .error _ => pure ()
  let (sent, lost) := ((Gen.network_http.io_step (α := α)) (Except.map (fun _ => ()) t'5) : ((Option Unit) × Bool))
  if sent.isNone = true then
    return (none, lost)
  let (t'6, t'7) := Gen.outside.File.read_at_most (α := α) stream.answer (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Gen.network.MAX_GRID_BYTES (α := α) : Int) + (65536 : Int))))
  stream := ({ stream with answer := t'7 } : Gen.outside.Stream)
  let raw := t'6
  let some reply := (Gen.network_http.split_http (α := α)) raw
    | return (none, Gen.network_http.note_transient (α := α))
  if (Int.ofNat reply.body.size) > (Gen.network.MAX_GRID_BYTES (α := α) : Int) then
    return (none, lost)
  return (some reply, lost)

@[nospecialize] def Gen.network_http.http_exchange {α : Type} [Num α] (target : Gen.network_http.HttpTarget) (range : (Option String)) : ((Option Gen.network_http.HttpReply) × Bool) := Id.run do
  let (stream, lost) := (Gen.network_http.connect (α := α)) target
  let some stream'1 := stream
    | return (none, lost)
  if target.https = true then
    match Gen.outside.Stream.secure (α := α) stream'1 target.host with
    | .ok tls =>
      let (reply, cut) := (Gen.network_http.read_http (α := α)) tls target range
      return (reply, lost || cut)
    | .error why =>
      return (none, lost || ((!(Rs.contains why (Rs.pStr "certificate"))) && (Gen.network_http.note_transient (α := α))))
  else
    let (reply, cut) := (Gen.network_http.read_http (α := α)) stream'1 target range
    return (reply, lost || cut)

@[nospecialize] def Gen.network_http.parse_http_url {α : Type} [Num α] (url : String) : (Option Gen.network_http.HttpTarget) := do
  let mut t'1 : (Bool × String) := default
  match Rs.stripPrefix url (Rs.pStr "https://") with
  | some rest =>
    t'1 := (true, rest)
  | _ =>
    let t'2 ← Rs.stripPrefix url (Rs.pStr "http://")
    t'1 := (false, t'2)
  let (https, rest) := t'1
  if (rest.isEmpty = true) ∨ ((Rs.contains rest (Rs.pAny #['\r', '\n', ' '])) = true) then
    return (← none)
  let (authority, path) := match Rs.splitOnce rest (Rs.pChar '/') with | some (authority, path) => (authority, "/" ++ path) | none => (rest, "/")
  if (authority.isEmpty = true) ∨ ((Rs.contains authority (Rs.pChar '@')) = true) then
    return (← none)
  let t'3 ← (Gen.network_http.split_host_port (α := α)) authority (if https = true then (443 : Int) else (80 : Int))
  let (host, port) := t'3
  some ({ https := https, host := host, port := port, path := path } : Gen.network_http.HttpTarget)

@[nospecialize] def Gen.network_http.without_dot_segments {α : Type} [Num α] (path : String) : String := Id.run do
  let mut kept : (Array String) := #[]
  let mut folder := false
  for segment in Rs.slice (Rs.split path (Rs.pChar '/')) (1 : Int) (Int.ofNat (Rs.split path (Rs.pChar '/')).size) do
    folder := match segment with | "." | ".." => true | _ => false
    if segment = ".." then
      let t'1 := kept.back?
      kept := kept.pop
    else
      if segment ≠ "." then
        kept := kept.push segment
  let end' := if (folder = true) ∧ (¬ (kept.isEmpty = true)) then "/" else ""
  return "/" ++ (Rs.join kept "/") ++ end'

@[nospecialize] def Gen.network_http.resolve_location {α : Type} [Num α] (current : Gen.network_http.HttpTarget) (location : String) : (Option String) := Id.run do
  let location'1 := (Option.map (fun ((head, _) : (String × String)) => head) (Rs.splitOnce location (Rs.pChar '#'))).getD location
  if ((Gen.network.is_http (α := α)) location'1) = true then
    return some location'1
  let scheme := if current.https = true then "https" else "http"
  if (Rs.startsWith location'1 (Rs.pStr "//")) = true then
    return some (scheme ++ ":" ++ location'1)
  let base := (Option.map (fun ((path, _) : (String × String)) => path) (Rs.splitOnce current.path (Rs.pChar '?'))).getD current.path
  let (path, query) := match Rs.splitOnce location'1 (Rs.pChar '?') with | some (path, query) => (path, "?" ++ query) | none => (location'1, "")
  let first_segment := (Option.map (fun ((first, _) : (String × String)) => first) (Rs.splitOnce path (Rs.pChar '/'))).getD path
  if (Rs.contains first_segment (Rs.pChar ':')) = true then
    return none
  let path'2 := if location'1.isEmpty = true then current.path else (if path.isEmpty = true then base else (if (Rs.startsWith path (Rs.pChar '/')) = true then ((Gen.network_http.without_dot_segments (α := α)) path) else (let folder := (Option.map (fun ((folder, _) : (String × String)) => folder) (Rs.rsplitOnce base (Rs.pChar '/'))).getD ""; (Gen.network_http.without_dot_segments (α := α)) (folder ++ "/" ++ path))))
  return some (scheme ++ "://" ++ (Gen.network_http.HttpTarget.uri_host (α := α) current) ++ ":" ++ (toString current.port) ++ path'2 ++ query)

@[nospecialize] def Gen.network_http.http_fetch {α : Type} [Num α] (url : String) (range : (Option String)) : ((Option Gen.network_http.HttpReply) × Bool) := Id.run do
  let mut transient := false
  let mut url'1 := url
  for _ in Rs.rangeI (0 : Int) (4 : Int) do
    let some target := (Gen.network_http.parse_http_url (α := α)) url'1
      | return (none, transient)
    let (reply, lost) := (Gen.network_http.http_exchange (α := α)) target range
    transient := transient || lost
    let some reply'2 := reply
      | return (none, transient)
    if ¬ ((decide ((reply'2.status = (301 : Int)) ∨ (reply'2.status = (302 : Int)) ∨ (reply'2.status = (303 : Int)) ∨ (reply'2.status = (307 : Int)) ∨ (reply'2.status = (308 : Int)))) = true) then
      return (some reply'2, transient)
    let some location := (Gen.network_http.header_value (α := α)) reply'2.headers "location"
      | return (none, transient)
    let some next := (Gen.network_http.resolve_location (α := α)) target location
      | return (none, transient)
    url'1 := next
  return (none, transient)

@[nospecialize] def Gen.network_http.LAST_TRANSIENT {α : Type} [Num α] : Bool :=
  false

@[nospecialize] def Gen.network_http.http_get_validated {α : Type} [Num α] (url : String) : (Option Gen.network_cache.Fetched) := do
  let t'1 ← ((Gen.network_http.http_fetch (α := α)) url none).1
  let reply := t'1
  if (reply.status ≠ (200 : Int)) ∨ (reply.body.isEmpty = true) then
    return (← none)
  let validator := fun name => ((Gen.network_http.header_value (α := α)) reply.headers name).getD ""
  some ({ last_modified := validator "last-modified", etag := validator "etag", body := reply.body } : Gen.network_cache.Fetched)

@[nospecialize] def Gen.network_http.last_fetch_transient {α : Type} [Num α] : Bool :=
  (Gen.network_http.LAST_TRANSIENT (α := α) : Bool)

end ProjModel
