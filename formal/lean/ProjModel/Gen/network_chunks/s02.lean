-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network_cache
import ProjModel.Gen.network_chunks.s00
import ProjModel.Gen.network_chunks.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network_chunks.RemoteFile (α : Type) where
  url : String
  callbacks : (Gen.network.Callbacks α)
  handle : (Option Gen.network.NetworkHandle)
  total : (Option Int)
  changed : Bool
  disk : (Option Gen.network_cache.Settings)
  blocks : Int
  last_downloaded : (Option Int)
deriving Inhabited

def Gen.network_chunks.RemoteFile.release {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let mut self := self
  let t'1 := self.handle
  self := ({ self with handle := none } : (Gen.network_chunks.RemoteFile α))
  match t'1 with
  | some handle =>
    pure ()
  | _ =>
    pure ()
  self := ({ self with blocks := (1 : Int) } : (Gen.network_chunks.RemoteFile α))
  self := ({ self with last_downloaded := none } : (Gen.network_chunks.RemoteFile α))
  return self

def Gen.network_chunks.RemoteFile.cache {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : Gen.network_chunks.ChunkCache :=
  (.ok self.callbacks.chunks : Except Unit _).toOption.getD default

def Gen.network_chunks.RemoteFile.load_from_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (first : Int) (last : Int) : Unit := Id.run do
  let some settings := self.disk
    | return ()
  let mut t'2 : (Array Int) := default
  if True then
    let cache := Gen.network_chunks.RemoteFile.cache (α := α) self
    if ¬ ((Rs.mapHas cache.properties self.url) = true) then
      return ()
    t'2 := (Rs.rangeI first (last + 1)).filter (fun (index : Int) => (Gen.network_chunks.ChunkCache.get (α := α) cache self.url index).isNone)
  let missing := t'2
  if missing.isEmpty = true then
    return ()
  let some disk := (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path
    | return ()
  for index in missing do
    match Gen.network_cache.DiskChunkCache.chunk (α := α) disk self.url index with
    | some chunk =>
      let t'4 := Gen.network_chunks.ChunkCache.store (α := α) (Gen.network_chunks.RemoteFile.cache (α := α) self) self.url index chunk
    | _ =>
      pure ()
  return ()

def Gen.network_chunks.RemoteFile.properties_to_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (now : Gen.network_chunks.Validators) : Unit := Id.run do
  let some settings := self.disk
    | return ()
  let some disk := (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path
    | return ()
  let u_stored := Gen.network_cache.DiskChunkCache.insert_properties (α := α) disk self.url ({ size := now.size, last_checked := Gen.network_cache.unix_now (α := α), last_modified := now.last_modified, etag := now.etag } : Gen.network_cache.FileProperties)
  return ()

def Gen.network_chunks.RemoteFile.observe {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (handle : Gen.network.NetworkHandle) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let mut self := self
  if self.changed = true then
    return self
  let imp := Gen.network.Callbacks.imp' (α := α) self.callbacks
  let total := (imp.header handle "Content-Range").bind (fun (value : String) => (Gen.network.content_range_total (α := α)) value)
  let last_modified := imp.header handle "Last-Modified"
  let etag := imp.header handle "ETag"
  let some size := total
    | return self
  self := ({ self with total := some size } : (Gen.network_chunks.RemoteFile α))
  let now : Gen.network_chunks.Validators := ({ size := size, last_modified := last_modified.getD default, etag := etag.getD default } : Gen.network_chunks.Validators)
  let shared := self.callbacks.chunks
  let mut cache : Gen.network_chunks.ChunkCache := (.ok shared : Except Unit _).toOption.getD default
  let known := Rs.mapGet cache.properties self.url
  let differs := (Option.map (fun (known'1 : Gen.network_chunks.Validators) => decide (known'1 ≠ now)) known).getD false
  if ¬ (differs = true) then
    let t'2 := Rs.mapGet cache.properties self.url
    cache := ({ cache with properties := Rs.mapPut none cache.properties self.url now } : Gen.network_chunks.ChunkCache)
  else
    if ¬ (self.changed = true) then
      self := ({ self with changed := true } : (Gen.network_chunks.RemoteFile α))
      let t'4 := Gen.network_chunks.ChunkCache.forget_chunks (α := α) cache self.url
      cache := t'4
      let t'5 := Rs.mapGet cache.properties self.url
      cache := ({ cache with properties := Rs.mapPut none cache.properties self.url now } : Gen.network_chunks.ChunkCache)
  if (known.isNone = true) ∨ (differs = true) then
    pure ()
  return self

def Gen.network_chunks.RemoteFile.store_on_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (first : Int) (data : (Array Int)) : Unit := Id.run do
  let some settings := self.disk
    | return ()
  let some disk := (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path
    | return ()
  for (position, piece) in (Rs.chunksUp data (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)).mapIdx fun k x => ((k : Int), x) do
    let index := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (first + ((if 0 ≤ position ∧ position ≤ (2 ^ 64 - 1) then Except.ok position else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int))))
    let u_stored := Gen.network_cache.DiskChunkCache.insert_chunk (α := α) disk self.url index piece settings.max_bytes
  return ()

def Gen.network_chunks.RemoteFile.fetch {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (low : Int) (high : Int) : (Except Gen.network.NetworkError ((Array Int) × (Gen.network_chunks.RemoteFile α))) := do
  let mut self := self
  let chunk := Gen.network_chunks.chunk_bytes (α := α)
  let start := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (low * chunk))
  if self.last_downloaded = (some start) then
    if self.blocks < (100 : Int) then
      self := ({ self with blocks := self.blocks * (2 : Int) } : (Gen.network_chunks.RemoteFile α))
  else
    self := ({ self with blocks := (1 : Int) } : (Gen.network_chunks.RemoteFile α))
  let needed := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (high - low))) + (1 : Int)))
  self := ({ self with blocks := Rs.imax self.blocks needed } : (Gen.network_chunks.RemoteFile α))
  let cached_at := ((Rs.rangeI (1 : Int) self.blocks).find? (fun (step : Int) => (Id.run do
          let index := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (low + step))
          return (Gen.network_chunks.ChunkCache.get (α := α) (Gen.network_chunks.RemoteFile.cache (α := α) self) self.url index).isSome)))
  match cached_at with
  | some step =>
    self := ({ self with blocks := step } : (Gen.network_chunks.RemoteFile α))
  | _ =>
    pure ()
  if self.blocks > (Gen.network_chunks.MAX_CHUNKS (α := α) : Int) then
    self := ({ self with blocks := (Gen.network_chunks.MAX_CHUNKS (α := α) : Int) } : (Gen.network_chunks.RemoteFile α))
  let high'3 := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (low + self.blocks))) - (1 : Int)))
  let stop := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (high'3 + (1 : Int)))) * chunk))
  if (((Option.map (fun (total : Int) => decide (start ≥ total)) self.total).getD false) = true) ∨ (stop ≤ start) then
    return (#[], self)
  let size := (if 0 ≤ (stop - start) ∧ (stop - start) ≤ (2 ^ 64 - 1) then Except.ok (stop - start) else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)
  let mut t'4 : (Gen.network.NetworkHandle × (Array Int)) := default
  match self.handle with
  | some handle =>
    let t'6 ← (Gen.network.Callbacks.imp' (α := α) self.callbacks).read_range handle start size
    t'4 := (handle, t'6)
  | none =>
    let t'8 ← (Gen.network.Callbacks.imp' (α := α) self.callbacks).open' self.url start size
    let reply := t'8
    self := ({ self with handle := some reply.handle } : (Gen.network_chunks.RemoteFile α))
    t'4 := (reply.handle, reply.data)
  let (handle, data) := t'4
  let first_open := self.total.isNone
  match self.total with
  | some total =>
    let wanted := Rs.imin (stop - start) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (total - start)))
    if ((Gen.network_chunks.len_u64 (α := α)) data) < wanted then
      throw ((Gen.network_chunks.short_reply (α := α)) self.url start)
  | _ =>
    pure ()
  let t'12 := Gen.network_chunks.RemoteFile.observe (α := α) self handle
  self := t'12
  if (first_open = true) ∧ (self.total.isNone = true) then
    let t'14 := Gen.network_chunks.RemoteFile.release (α := α) self
    self := t'14
    throw (Gen.network.NetworkError.Open (self.url ++ ": no Content-Range in the reply"))
  if (self.total.isNone = true) ∧ ((Int.ofNat data.size) < size) then
    self := ({ self with total := some (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (start + ((if 0 ≤ (Int.ofNat data.size) ∧ (Int.ofNat data.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat data.size) else Except.error ()).toOption.getD (0 : Int))))) } : (Gen.network_chunks.RemoteFile α))
  self := ({ self with last_downloaded := some (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (start + ((Gen.network_chunks.len_u64 (α := α)) data)))) } : (Gen.network_chunks.RemoteFile α))
  let t'16 := Gen.network_chunks.ChunkCache.store (α := α) (Gen.network_chunks.RemoteFile.cache (α := α) self) self.url low data
  return (data, self)

def Gen.network_chunks.RemoteFile.read_at {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (offset : Int) (len : Int) : (Except Gen.network.NetworkError ((Array Int) × (Gen.network_chunks.RemoteFile α))) := do
  let mut self := self
  if len = (0 : Int) then
    return (#[], self)
  let mut left := (if 0 ≤ len ∧ len ≤ (2 ^ 64 - 1) then Except.ok len else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)
  match self.total with
  | some total =>
    if offset ≥ total then
      return (#[], self)
    left := Rs.imin left (total - offset)
  | _ =>
    pure ()
  let t'4 := Gen.network_chunks.ChunkCache.trim (α := α) (Gen.network_chunks.RemoteFile.cache (α := α) self)
  let chunk := Gen.network_chunks.chunk_bytes (α := α)
  let mut out : (Array Int) := #[]
  let mut at' := offset
  for _ in [0:Rs.loopFuel] do
    if ¬ (left > (0 : Int)) then break
    let index := Int.tdiv at' chunk
    let cached := Option.map (fun x => x) (Gen.network_chunks.ChunkCache.get (α := α) (Gen.network_chunks.RemoteFile.cache (α := α) self) self.url index)
    let mut t'5 : (Array Int) := default
    match cached with
    | some piece =>
      t'5 := piece
    | none =>
      let (t'8, t'9) ← Gen.network_chunks.RemoteFile.fetch (α := α) self index (Int.tdiv ((at' + left) - (1 : Int)) chunk)
      self := t'9
      t'5 := t'8
    let region := t'5
    let skip := at' - (index * chunk)
    let available := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (((Gen.network_chunks.len_u64 (α := α)) region) - skip))
    if available = (0 : Int) then
      break
    let count := Rs.imin left available
    let (.ok from', .ok until') := (if 0 ≤ skip ∧ skip ≤ (2 ^ 64 - 1) then Except.ok skip else Except.error (), if 0 ≤ (skip + count) ∧ (skip + count) ≤ (2 ^ 64 - 1) then Except.ok (skip + count) else Except.error ())
      | break
    out := out ++ (Rs.slice region from' until')
    at' := at' + count
    left := left - count
    if ((Int.ofNat region.size) < (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)) ∧ (left ≠ (0 : Int)) then
      break
  return (out, self)

def Gen.network_chunks.RemoteFile.read_whole {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (max' : Int) : ((Option (Array Int)) × (Gen.network_chunks.RemoteFile α)) := Id.run do
  let mut self := self
  let t'3 := Gen.network_chunks.RemoteFile.read_at (α := α) self (0 : Int) (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)
  match t'3 with
  | .ok (t'1, t'2) =>
    self := t'2
  | .error _ => pure ()
  let t'6 := Gen.network_chunks.RemoteFile.read_at (α := α) self (0 : Int) (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)
  match t'6 with
  | .ok (t'4, t'5) =>
    self := t'5
  | .error _ => pure ()
  let some t'7 := (Except.map (fun x => x.1) t'6).toOption
    | return (none, self)
  let some t'8 := self.total
    | return (none, self)
  let total := t'8
  if total > max' then
    return (none, self)
  let some t'9 := (if 0 ≤ total ∧ total ≤ (2 ^ 64 - 1) then Except.ok total else Except.error ()).toOption
    | return (none, self)
  let t'12 := Gen.network_chunks.RemoteFile.read_at (α := α) self (0 : Int) t'9
  match t'12 with
  | .ok (t'10, t'11) =>
    self := t'11
  | .error _ => pure ()
  let some t'13 := (if 0 ≤ total ∧ total ≤ (2 ^ 64 - 1) then Except.ok total else Except.error ()).toOption
    | return (none, self)
  let t'16 := Gen.network_chunks.RemoteFile.read_at (α := α) self (0 : Int) t'13
  match t'16 with
  | .ok (t'14, t'15) =>
    self := t'15
  | .error _ => pure ()
  let some t'17 := (Except.map (fun x => x.1) t'16).toOption
    | return (none, self)
  let bytes := t'17
  return (if ((!bytes.isEmpty) && (decide (((Gen.network_chunks.len_u64 (α := α)) bytes) = total))) then some bytes else none, self)

def Gen.network_chunks.RemoteFile.url' {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : String :=
  self.url

def Gen.network_chunks.RemoteFile.properties_from_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let mut self := self
  let some settings := self.disk
    | return self
  let mut settings := settings
  let some cache := (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path
    | return self
  let some props := Gen.network_cache.DiskChunkCache.properties (α := α) cache self.url
    | return self
  if ((Gen.network_cache.is_expired (α := α)) props settings.ttl_seconds) = true then
    return self
  self := ({ self with total := some props.size } : (Gen.network_chunks.RemoteFile α))
  let t'2 := Rs.mapGet (Gen.network_chunks.RemoteFile.cache (α := α) self).properties self.url
  return self

def Gen.network_chunks.RemoteFile.has_changed {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : Bool :=
  self.changed

def Gen.network_chunks.RemoteFile.size {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Option Int) :=
  self.total

def Gen.network_chunks.RemoteFile.drop {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let mut self := self
  let t'2 := Gen.network_chunks.RemoteFile.release (α := α) self
  self := t'2
  return self

end ProjModel
