-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network_chunks.Validators where
  size : Int
  last_modified : String
  etag : String
deriving Inhabited, Repr, DecidableEq

structure Gen.network_chunks.ChunkCache where
  chunks : (Array (String × (Array (Int × (Array Int)))))
  properties : (Array (String × Gen.network_chunks.Validators))
  bytes : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.network_chunks.CHUNK_SIZE {α : Type} [Num α] : Int :=
  (16384 : Int)

@[nospecialize] def Gen.network_chunks.CACHE_MAX_BYTES {α : Type} [Num α] : Int :=
  ((300 : Int) * (1024 : Int)) * (1024 : Int)

@[nospecialize] def Gen.network_chunks.ChunkCache.trim {α : Type} [Num α] (self : Gen.network_chunks.ChunkCache) : Gen.network_chunks.ChunkCache := Id.run do
  let mut self := self
  if self.bytes > (Gen.network_chunks.CACHE_MAX_BYTES (α := α) : Int) then
    self := ({ self with chunks := #[] } : Gen.network_chunks.ChunkCache)
    self := ({ self with bytes := (0 : Int) } : Gen.network_chunks.ChunkCache)
  return self

@[nospecialize] def Gen.network_chunks.ChunkCache.get {α : Type} [Num α] (self : Gen.network_chunks.ChunkCache) (url : String) (index : Int) : (Option (Array Int)) := do
  let t'1 ← Rs.mapGet self.chunks url
  Option.map (fun (x__ : (Array Int)) => x__) (Rs.mapGet t'1 index)

@[nospecialize] def Gen.network_chunks.MAX_CHUNKS {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.network_chunks.ChunkCache.store {α : Type} [Num α] (self : Gen.network_chunks.ChunkCache) (url : String) (first : Int) (data : (Array Int)) : Gen.network_chunks.ChunkCache := Id.run do
  let mut self := self
  let t'2 := url
  if ¬ Rs.mapHas self.chunks t'2 then
    self := ({ self with chunks := Rs.mapPut none self.chunks t'2 default } : Gen.network_chunks.ChunkCache)
  let t'5 := t'2
  for (position, piece) in (Rs.chunksUp data (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)).mapIdx fun k x => ((k : Int), x) do
    let .ok offset := if 0 ≤ position ∧ position ≤ (2 ^ 64 - 1) then Except.ok position else Except.error ()
      | break
    let t'6 := Rs.mapGet ((Rs.mapGet self.chunks t'5).getD default) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (first + offset)))
    self := ({ self with chunks := Rs.mapPut none self.chunks t'5 (Rs.mapPut none ((Rs.mapGet self.chunks t'5).getD default) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (first + offset))) piece) } : Gen.network_chunks.ChunkCache)
    match t'6 with
    | some old =>
      self := ({ self with bytes := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.bytes - (Int.ofNat old.size))) } : Gen.network_chunks.ChunkCache)
    | _ =>
      pure ()
    self := ({ self with bytes := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.bytes + (Int.ofNat piece.size))) } : Gen.network_chunks.ChunkCache)
  return self

@[nospecialize] def Gen.network_chunks.ChunkCache.forget_chunks {α : Type} [Num α] (self : Gen.network_chunks.ChunkCache) (url : String) : Gen.network_chunks.ChunkCache := Id.run do
  let mut self := self
  let t'1 := Rs.mapGet self.chunks url
  self := ({ self with chunks := Rs.mapDel self.chunks url } : Gen.network_chunks.ChunkCache)
  match t'1 with
  | some file =>
    let freed := Rs.sumI ((file.map fun e => e.2).map (fun (x__ : (Array Int)) => Int.ofNat x__.size))
    self := ({ self with bytes := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.bytes - freed)) } : Gen.network_chunks.ChunkCache)
  | _ =>
    pure ()
  return self

@[nospecialize] def Gen.network_chunks.ChunkCache.set_properties {α : Type} [Num α] (self : Gen.network_chunks.ChunkCache) (url : String) (now : Gen.network_chunks.Validators) : Gen.network_chunks.ChunkCache := Id.run do
  let mut self := self
  if (Rs.mapGet self.properties url) = (some now) then
    return self
  let t'2 := Gen.network_chunks.ChunkCache.forget_chunks (α := α) self url
  self := t'2
  let t'3 := Rs.mapGet self.properties url
  self := ({ self with properties := Rs.mapPut none self.properties url now } : Gen.network_chunks.ChunkCache)
  return self

@[nospecialize] def Gen.network_chunks.chunk_bytes {α : Type} [Num α] : Int :=
  (if 0 ≤ (Gen.network_chunks.CHUNK_SIZE (α := α) : Int) ∧ (Gen.network_chunks.CHUNK_SIZE (α := α) : Int) ≤ (2 ^ 64 - 1) then Except.ok (Gen.network_chunks.CHUNK_SIZE (α := α) : Int) else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

@[nospecialize] def Gen.network_chunks.len_u64 {α : Type} [Num α] (bytes : (Array Int)) : Int :=
  (if 0 ≤ (Int.ofNat bytes.size) ∧ (Int.ofNat bytes.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat bytes.size) else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

@[nospecialize] def Gen.network_chunks.MAX_WHOLE_READS {α : Type} [Num α] : Int :=
  (3 : Int)

end ProjModel
