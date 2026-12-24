-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.network_cache

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network.FileFinder where
  f0 : (String → (Option String))
deriving Inhabited

def Gen.network.CDN_ENDPOINT {α : Type} [Num α] : String :=
  "https://cdn.proj.org"

def Gen.network.DEFAULT_CACHE_MAX_BYTES {α : Type} [Num α] : Int :=
  ((300 : Int) * (1024 : Int)) * (1024 : Int)

def Gen.network.DEFAULT_CACHE_TTL_SECONDS {α : Type} [Num α] : Int :=
  (Gen.network_cache.DEFAULT_TTL_SECONDS (α := α) : Int)

structure Gen.network.Download where
  url : String
deriving Inhabited, Repr, DecidableEq

structure Gen.network.IniSkip where
  network : Bool
  endpoint : Bool
  only_best : Bool
deriving Inhabited, Repr, DecidableEq

def Gen.network.MAX_GRID_BYTES {α : Type} [Num α] : Int :=
  ((512 : Int) * (1024 : Int)) * (1024 : Int)

def Gen.network.NO_NETWORK {α : Type} [Num α] : String :=
  "Network functionality not available"

inductive Gen.network.NetworkError where
  | Open (f0 : String)
  | ReadRange (f0 : String)
deriving Inhabited, Repr, DecidableEq

def Gen.network.NetworkError.fmt {α : Type} [Num α] (self : Gen.network.NetworkError) (formatter : String) : (Except Unit String) := do
  let mut formatter := formatter
  match self with
  | Gen.network.NetworkError.Open message =>
    let t'2 := formatter
    formatter := formatter ++ ("cannot open the remote file: " ++ message)
    .ok ()
    return formatter
  | Gen.network.NetworkError.ReadRange message =>
    let t'4 := formatter
    formatter := formatter ++ ("cannot read the remote file: " ++ message)
    .ok ()
    return formatter

structure Gen.network.NetworkHandle where
  f0 : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.network.NoNetwork where
deriving Inhabited, Repr, DecidableEq

def Gen.network.NoNetwork.close {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_handle : Gen.network.NetworkHandle) : Unit :=
  ()

structure Gen.network.OpenReply where
  handle : Gen.network.NetworkHandle
  data : (Array Int)
deriving Inhabited, Repr, DecidableEq

def Gen.network.NoNetwork.open' {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_url : String) (u_offset : Int) (u_size : Int) : (Except Gen.network.NetworkError Gen.network.OpenReply) :=
  .error (Gen.network.NetworkError.Open (Gen.network.NO_NETWORK (α := α) : String))

def Gen.network.NoNetwork.read_range {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_h : Gen.network.NetworkHandle) (u_o : Int) (u_n : Int) : (Except Gen.network.NetworkError (Array Int)) :=
  .error (Gen.network.NetworkError.ReadRange (Gen.network.NO_NETWORK (α := α) : String))

def Gen.network.is_explicit_path {α : Type} [Num α] (name : String) : Bool := Id.run do
  let bytes := Rs.bytes name
  if ((Option.map (fun (byte : Int) => (decide (byte = (47 : Int))) || (decide (byte = (92 : Int)))) (Rs.getO bytes 0)).getD false) = true then
    return true
  if ((((((Rs.startsWith name (Rs.pStr "./")) = true) ∨ ((Rs.startsWith name (Rs.pStr ".\\")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "../")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "..\\")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "~/")) = true)) ∨ ((Rs.startsWith name (Rs.pStr "~\\")) = true) then
    return true
  return (((decide ((Int.ofNat bytes.size) ≥ (3 : Int))) && (Rs.isAlpha (Rs.idx bytes (0 : Int)))) && (decide ((Rs.idx bytes (1 : Int)) = (58 : Int)))) && ((decide ((Rs.idx bytes (2 : Int)) = (92 : Int))) || (decide ((Rs.idx bytes (2 : Int)) = (47 : Int))))

def Gen.network.is_http {α : Type} [Num α] (name : String) : Bool :=
  (Rs.startsWith name (Rs.pStr "http://")) || (Rs.startsWith name (Rs.pStr "https://"))

def Gen.network.plain_name {α : Type} [Num α] (name : String) : Bool :=
  ((((!name.isEmpty) && (!(Rs.contains name (Rs.pChar '/')))) && (!(Rs.contains name (Rs.pChar '\\')))) && (!((Gen.network.is_http (α := α)) name))) && (!((Gen.network.is_explicit_path (α := α)) name))

def Gen.network.bare_short_name {α : Type} [Num α] (name : String) : Bool :=
  ((Gen.network.plain_name (α := α)) name) && (!(Rs.contains name (Rs.pStr ".tif")))

def Gen.network.cache_file_name {α : Type} [Num α] (name : String) : (Option String) := do
  if ((name.isEmpty = true) ∨ ((Rs.contains name (Rs.pChar '\x00')) = true)) ∨ (((Rs.split name (Rs.pAny #['/', '\\'])).any (fun (part : String) => decide (part = ".."))) = true) then
    return (← none)
  let t'1 ← Rs.getO (Rs.split name (Rs.pAny #['/', '\\', '?'])).reverse 0
  let file := t'1
  if ((file.isEmpty = true) ∨ (file = ".")) ∨ (file = "..") then
    none
  else
    some file

def Gen.network.content_range_total {α : Type} [Num α] (value : String) : (Option Int) := do
  let t'1 ← Rs.rsplitOnce value (Rs.pChar '/')
  (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim t'1.2)).toOption

def Gen.network.http_get_validated {α : Type} [Num α] (u_url : String) : (Option Gen.network_cache.Fetched) :=
  none

def Gen.network.join_endpoint {α : Type} [Num α] (endpoint : String) (file : String) : (Option String) := Id.run do
  if ((endpoint.isEmpty = true) ∨ (file.isEmpty = true)) ∨ ((Rs.contains file (Rs.pChar '\x00')) = true) then
    return none
  if (Rs.endsWith endpoint (Rs.pChar '/')) = true then
    return some (endpoint ++ file)
  else
    return some (endpoint ++ "/" ++ file)

def Gen.network.truthy {α : Type} [Num α] (value : String) : Bool :=
  ((Rs.eqIgnoreCase value "on") || (Rs.eqIgnoreCase value "yes")) || (Rs.eqIgnoreCase value "true")

def Gen.network.only_best_from_env {α : Type} [Num α] (value : (Option String)) : (Option Bool) :=
  Option.map (fun (value'2 : String) => (Gen.network.truthy (α := α)) value'2) (value.filter (fun (value'1 : String) => !value'1.isEmpty))

end ProjModel
