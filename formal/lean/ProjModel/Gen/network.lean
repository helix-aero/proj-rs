-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.network_cache

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.network

def CDN_ENDPOINT {α : Type} [Num α] : String :=
  "https://cdn.proj.org"

def DEFAULT_CACHE_MAX_BYTES {α : Type} [Num α] : Int :=
  ((300 : Int) * (1024 : Int)) * (1024 : Int)

def DEFAULT_CACHE_TTL_SECONDS {α : Type} [Num α] : Int :=
  (Gen.network_cache.DEFAULT_TTL_SECONDS (α := α) : Int)

structure Download where
  url : String
deriving Inhabited, Repr, DecidableEq

structure IniSkip where
  network : Bool
  endpoint : Bool
  only_best : Bool
deriving Inhabited, Repr, DecidableEq

def MAX_GRID_BYTES {α : Type} [Num α] : Int :=
  ((512 : Int) * (1024 : Int)) * (1024 : Int)

def NO_NETWORK {α : Type} [Num α] : String :=
  "Network functionality not available"

inductive NetworkError where
  | Open (f0 : String)
  | ReadRange (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure NetworkHandle where
  f0 : Int
deriving Inhabited, Repr, DecidableEq

structure NoNetwork where
deriving Inhabited, Repr, DecidableEq

def NoNetwork.close {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_handle : Gen.network.NetworkHandle) : Unit :=
  ()

structure OpenReply where
  handle : Gen.network.NetworkHandle
  data : (Array Int)
deriving Inhabited, Repr, DecidableEq

def NoNetwork.open' {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_url : String) (u_offset : Int) (u_size : Int) : (Except Gen.network.NetworkError Gen.network.OpenReply) :=
  .error (Gen.network.NetworkError.Open (Gen.network.NO_NETWORK (α := α) : String))

def NoNetwork.read_range {α : Type} [Num α] (self : Gen.network.NoNetwork) (u_h : Gen.network.NetworkHandle) (u_o : Int) (u_n : Int) : (Except Gen.network.NetworkError (Array Int)) :=
  .error (Gen.network.NetworkError.ReadRange (Gen.network.NO_NETWORK (α := α) : String))

def http_get_validated {α : Type} [Num α] (u_url : String) : (Option Gen.network_cache.Fetched) :=
  none

def is_http {α : Type} [Num α] (name : String) : Bool :=
  (name.startsWith "http://") || (name.startsWith "https://")

end Gen.network

end ProjModel
