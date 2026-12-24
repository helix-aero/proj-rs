-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.network

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.network_chunks

def CACHE_MAX_BYTES {α : Type} [Num α] : Int :=
  ((300 : Int) * (1024 : Int)) * (1024 : Int)

def CHUNK_SIZE {α : Type} [Num α] : Int :=
  (16384 : Int)

def MAX_CHUNKS {α : Type} [Num α] : Int :=
  (64 : Int)

structure Validators where
  size : Int
  last_modified : String
  etag : String
deriving Inhabited, Repr, DecidableEq

def chunk_bytes {α : Type} [Num α] : Int :=
  (if 0 ≤ (Gen.network_chunks.CHUNK_SIZE (α := α) : Int) ∧ (Gen.network_chunks.CHUNK_SIZE (α := α) : Int) ≤ (2 ^ 64 - 1) then Except.ok (Gen.network_chunks.CHUNK_SIZE (α := α) : Int) else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

def len_u64 {α : Type} [Num α] (bytes : (Array Int)) : Int :=
  (if 0 ≤ (Int.ofNat bytes.size) ∧ (Int.ofNat bytes.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat bytes.size) else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

def short_reply {α : Type} [Num α] (url : String) (offset : Int) : Gen.network.NetworkError :=
  (Gen.network.NetworkError.ReadRange "{url}: short range reply at offset {offset}")

end Gen.network_chunks

end ProjModel
