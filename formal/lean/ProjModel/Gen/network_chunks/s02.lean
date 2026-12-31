-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.network_cache.s01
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
  version : (Option Gen.network_chunks.Validators)
  changed : Bool
  disk : (Option Gen.network_cache.Settings)
  short_replies : Int
  blocks : Int
  last_downloaded : (Option Int)
deriving Inhabited

@[nospecialize] def Gen.network_chunks.RemoteFile.cache {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : Gen.network_chunks.ChunkCache :=
  (.ok self.callbacks.chunks : Except Unit _).toOption.getD default

@[nospecialize] def Gen.network_chunks.RemoteFile.cached {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (index : Int) : (Except Gen.network.NetworkError ((Option (Array Int)) × (Gen.network_chunks.RemoteFile α))) := do
  let mut self := self
  let shared := self.callbacks.chunks
  let cache : Gen.network_chunks.ChunkCache := (.ok shared : Except Unit _).toOption.getD default
  match Rs.mapGet cache.properties self.url with
  | some known =>
    if self.version ≠ (some known) then
      self := ({ self with total := some known.size } : (Gen.network_chunks.RemoteFile α))
      let t'1 := self.version
      self := ({ self with version := some known } : (Gen.network_chunks.RemoteFile α))
      if t'1.isSome = true then
        self := ({ self with changed := true } : (Gen.network_chunks.RemoteFile α))
        throw (Gen.network.NetworkError.ReadRange (self.url ++ ": changed"))
  | _ =>
    pure ()
  return (Option.map (fun x => x) (Gen.network_chunks.ChunkCache.get (α := α) cache self.url index), self)

@[nospecialize] def Gen.network_chunks.RemoteFile.store_on_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (first : Int) (data : (Array Int)) (reply : Gen.network_chunks.Validators) : (Array (Int × (Array Int))) := Id.run do
  let some settings := self.disk
    | return #[]
  let some disk := (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path
    | return #[]
  if (Option.map (Gen.network_chunks.Validators.from_FileProperties (α := α)) (Gen.network_cache.DiskChunkCache.properties (α := α) disk self.url)) ≠ (some reply) then
    return #[]
  let mut out : (Array (Int × (Array Int))) := #[]
  for (position, piece) in (Rs.chunksUp data (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)).mapIdx fun k x => ((k : Int), x) do
    let index := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (first + ((if 0 ≤ position ∧ position ≤ (2 ^ 64 - 1) then Except.ok position else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int))))
    if (Gen.network_cache.DiskChunkCache.insert_chunk (α := α) disk self.url index piece settings.max_bytes).toOption.isSome = true then
      out := out.push (index, piece)
  return out

@[nospecialize] def Gen.network_chunks.RemoteFile.keep {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (low : Int) (data : (Array Int)) : (Gen.network_chunks.ChunkCache × (Array (Int × (Array Int)))) := Id.run do
  let mut cache := Gen.network_chunks.RemoteFile.cache (α := α) self
  if (Rs.mapGet cache.properties self.url) ≠ self.version then
    return (cache, #[])
  let t'2 := Gen.network_chunks.ChunkCache.store (α := α) cache self.url low data
  cache := t'2
  let stored := match self.version with | some version => Gen.network_chunks.RemoteFile.store_on_disk (α := α) self low data version | none => #[]
  return (cache, stored)

@[nospecialize] def Gen.network_chunks.RemoteFile.load_from_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (first : Int) (last : Int) : Gen.network_chunks.ChunkCache := Id.run do
  let some settings := self.disk
    | return Gen.network_chunks.RemoteFile.cache (α := α) self
  let mut t'2 : (Gen.network_chunks.Validators × (Array Int)) := default
  if True then
    let cache := Gen.network_chunks.RemoteFile.cache (α := α) self
    let some known := Rs.mapGet cache.properties self.url
      | return Gen.network_chunks.RemoteFile.cache (α := α) self
    let missing := (Rs.rangeI first (last + 1)).filter (fun (index : Int) => (Gen.network_chunks.ChunkCache.get (α := α) cache self.url index).isNone)
    t'2 := (known, missing)
  let (known, missing) := t'2
  if missing.isEmpty = true then
    return Gen.network_chunks.RemoteFile.cache (α := α) self
  let some disk := (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path
    | return Gen.network_chunks.RemoteFile.cache (α := α) self
  if (Option.map (Gen.network_chunks.Validators.from_FileProperties (α := α)) (Gen.network_cache.DiskChunkCache.properties (α := α) disk self.url)) ≠ (some known) then
    return Gen.network_chunks.RemoteFile.cache (α := α) self
  let mut cache := Gen.network_chunks.RemoteFile.cache (α := α) self
  for index in missing do
    match Gen.network_cache.DiskChunkCache.chunk (α := α) disk self.url index with
    | some chunk =>
      if (Rs.mapGet cache.properties self.url) = (some known) then
        let t'4 := Gen.network_chunks.ChunkCache.store (α := α) cache self.url index chunk
        cache := t'4
    | _ =>
      pure ()
  return cache

@[nospecialize] def Gen.network_chunks.RemoteFile.properties_to_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (now : Gen.network_chunks.Validators) : (Option Gen.network_cache.FileProperties) := do
  let some settings := self.disk
    | return (← none)
  let some disk := (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path
    | return (← none)
  let properties := ({ size := now.size, last_checked := Gen.network_cache.unix_now (α := α), last_modified := now.last_modified, etag := now.etag } : Gen.network_cache.FileProperties)
  let t'2 ← (Gen.network_cache.DiskChunkCache.insert_properties (α := α) disk self.url properties).toOption
  some properties

@[nospecialize] def Gen.network_chunks.RemoteFile.observe {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (handle : Gen.network.NetworkHandle) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let mut self := self
  let imp := Gen.network.Callbacks.imp' (α := α) self.callbacks
  let total := (imp.header handle "Content-Range").bind (fun (value : String) => (Gen.network.content_range_total (α := α)) value)
  let last_modified := imp.header handle "Last-Modified"
  let etag := imp.header handle "ETag"
  let some size := total
    | return self
  self := ({ self with total := some size } : (Gen.network_chunks.RemoteFile α))
  let now : Gen.network_chunks.Validators := ({ size := size, last_modified := last_modified.getD default, etag := etag.getD default } : Gen.network_chunks.Validators)
  let t'1 := self.version
  self := ({ self with version := some now } : (Gen.network_chunks.RemoteFile α))
  let before := t'1
  if before = (some now) then
    return self
  if before.isSome = true then
    self := ({ self with changed := true } : (Gen.network_chunks.RemoteFile α))
  let mut cache := Gen.network_chunks.RemoteFile.cache (α := α) self
  let new := decide ((Rs.mapGet cache.properties self.url) ≠ (some now))
  let t'3 := Gen.network_chunks.ChunkCache.set_properties (α := α) cache self.url now
  cache := t'3
  self := ({ self with callbacks := ({ self.callbacks with chunks := cache } : (Gen.network.Callbacks α)) } : (Gen.network_chunks.RemoteFile α))
  if new = true then
    pure ()
  return self

@[nospecialize] def Gen.network_chunks.RemoteFile.release {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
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

@[nospecialize] def Gen.network_chunks.RemoteFile.short_reply {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let mut self := self
  self := ({ self with short_replies := self.short_replies + (1 : Int) } : (Gen.network_chunks.RemoteFile α))
  if (self.short_replies < (2 : Int)) ∨ (self.version.isNone = true) then
    return self
  self := ({ self with changed := true } : (Gen.network_chunks.RemoteFile α))
  if True then
    let mut cache := Gen.network_chunks.RemoteFile.cache (α := α) self
    if (Rs.mapGet cache.properties self.url) ≠ self.version then
      return self
    let t'2 := Gen.network_chunks.ChunkCache.forget_chunks (α := α) cache self.url
    cache := t'2
    let t'3 := Rs.mapGet cache.properties self.url
    cache := ({ cache with properties := Rs.mapDel cache.properties self.url } : Gen.network_chunks.ChunkCache)
  match self.disk with
  | some settings =>
    match (Gen.network_cache.DiskChunkCache.open' (α := α)) settings.path with
    | some disk =>
      let u_expired := Gen.network_cache.DiskChunkCache.expire (α := α) disk self.url
    | _ =>
      pure ()
  | _ =>
    pure ()
  return self

@[nospecialize] def Gen.network_chunks.RemoteFile.fetch {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (low : Int) (high : Int) : (Except Gen.network.NetworkError ((Array Int) × (Gen.network_chunks.RemoteFile α))) := do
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
  let mut cached_at : (Option Int) := none
  for step in Rs.rangeI (1 : Int) (Rs.imin self.blocks (Gen.network_chunks.MAX_CHUNKS (α := α) : Int)) do
    let index := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (low + step))
    self := ({ self with callbacks := ({ self.callbacks with chunks := Gen.network_chunks.RemoteFile.load_from_disk (α := α) self index index } : (Gen.network.Callbacks α)) } : (Gen.network_chunks.RemoteFile α))
    if (Gen.network_chunks.ChunkCache.get (α := α) (Gen.network_chunks.RemoteFile.cache (α := α) self) self.url index).isSome = true then
      cached_at := some step
      break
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
  let mut data := data
  let first_open := self.total.isNone
  match self.total with
  | some total =>
    let wanted := Rs.imin (stop - start) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (total - start)))
    if ((Gen.network_chunks.len_u64 (α := α)) data) < wanted then
      data := Rs.slice data 0 ((Int.ofNat data.size) - (Int.tmod (Int.ofNat data.size) (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)))
      if data.isEmpty = true then
        let t'11 := Gen.network_chunks.RemoteFile.short_reply (α := α) self
        self := t'11
        throw ((Gen.network_chunks.short_reply (α := α)) self.url start)
  | _ =>
    pure ()
  self := ({ self with short_replies := (0 : Int) } : (Gen.network_chunks.RemoteFile α))
  let t'14 := Gen.network_chunks.RemoteFile.observe (α := α) self handle
  self := t'14
  if (first_open = true) ∧ (self.total.isNone = true) then
    let t'16 := Gen.network_chunks.RemoteFile.release (α := α) self
    self := t'16
    throw (Gen.network.NetworkError.Open (self.url ++ ": no Content-Range in the reply"))
  if (self.total.isNone = true) ∧ ((Int.ofNat data.size) < size) then
    self := ({ self with total := some (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (start + ((if 0 ≤ (Int.ofNat data.size) ∧ (Int.ofNat data.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat data.size) else Except.error ()).toOption.getD (0 : Int))))) } : (Gen.network_chunks.RemoteFile α))
  self := ({ self with last_downloaded := some (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (start + ((Gen.network_chunks.len_u64 (α := α)) data)))) } : (Gen.network_chunks.RemoteFile α))
  let (chunks, u_stored) := Gen.network_chunks.RemoteFile.keep (α := α) self low data
  self := ({ self with callbacks := ({ self.callbacks with chunks := chunks } : (Gen.network.Callbacks α)) } : (Gen.network_chunks.RemoteFile α))
  return (data, self)

@[nospecialize] def Gen.network_chunks.RemoteFile.is_cut {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (index : Int) (piece : (Array Int)) (until' : Int) : Bool :=
  (let chunk := Gen.network_chunks.chunk_bytes (α := α); (Option.map (fun (total : Int) => (let held := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (total - (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (index * chunk)))))) chunk; decide (((Gen.network_chunks.len_u64 (α := α)) piece) < (Rs.imin held until')))) self.total).getD false)

@[nospecialize] def Gen.network_chunks.RemoteFile.read_at {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (offset : Int) (len : Int) : (Except Gen.network.NetworkError ((Array Int) × (Gen.network_chunks.RemoteFile α))) := do
  let mut self := self
  if len = (0 : Int) then
    return (#[], self)
  let mut left := Rs.imin ((if 0 ≤ len ∧ len ≤ (2 ^ 64 - 1) then Except.ok len else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)) (((2 ^ 64 - 1) : Int) - offset)
  match self.total with
  | some total =>
    if offset ≥ total then
      return (#[], self)
    left := Rs.imin left (total - offset)
  | _ =>
    pure ()
  let mut trimmed := Gen.network_chunks.RemoteFile.cache (α := α) self
  let t'4 := Gen.network_chunks.ChunkCache.trim (α := α) trimmed
  trimmed := t'4
  self := ({ self with callbacks := ({ self.callbacks with chunks := trimmed } : (Gen.network.Callbacks α)) } : (Gen.network_chunks.RemoteFile α))
  let chunk := Gen.network_chunks.chunk_bytes (α := α)
  let mut out : (Array Int) := #[]
  let mut at' := offset
  for _ in [0:Rs.loopFuel] do
    if ¬ (left > (0 : Int)) then break
    let index := Int.tdiv at' chunk
    self := ({ self with callbacks := ({ self.callbacks with chunks := Gen.network_chunks.RemoteFile.load_from_disk (α := α) self index index } : (Gen.network.Callbacks α)) } : (Gen.network_chunks.RemoteFile α))
    let last := Int.tdiv ((at' + left) - (1 : Int)) chunk
    let mut t'5 : (Array Int) := default
    let (t'6, t'7) ← Gen.network_chunks.RemoteFile.cached (α := α) self index
    self := t'7
    match t'6 with
    | some piece =>
      t'5 := piece
    | none =>
      let (t'8, t'9) ← Gen.network_chunks.RemoteFile.fetch (α := α) self index last
      self := t'9
      t'5 := t'8
    let mut region := t'5
    let skip := at' - (index * chunk)
    if (Gen.network_chunks.RemoteFile.is_cut (α := α) self index region (skip + left)) = true then
      let (t'10, t'11) ← Gen.network_chunks.RemoteFile.fetch (α := α) self index last
      self := t'11
      region := t'10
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

@[nospecialize] def Gen.network_chunks.RemoteFile.first_chunk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Except Gen.network.NetworkError ((Array Int) × (Gen.network_chunks.RemoteFile α))) := do
  let mut self := self
  let mut trimmed := Gen.network_chunks.RemoteFile.cache (α := α) self
  let t'2 := Gen.network_chunks.ChunkCache.trim (α := α) trimmed
  trimmed := t'2
  self := ({ self with callbacks := ({ self.callbacks with chunks := trimmed } : (Gen.network.Callbacks α)) } : (Gen.network_chunks.RemoteFile α))
  self := ({ self with callbacks := ({ self.callbacks with chunks := Gen.network_chunks.RemoteFile.load_from_disk (α := α) self (0 : Int) (0 : Int) } : (Gen.network.Callbacks α)) } : (Gen.network_chunks.RemoteFile α))
  let mut t'3 : (Array Int) := default
  let (t'4, t'5) ← Gen.network_chunks.RemoteFile.cached (α := α) self (0 : Int)
  self := t'5
  match t'4 with
  | some piece =>
    t'3 := piece
  | none =>
    let (t'6, t'7) ← Gen.network_chunks.RemoteFile.fetch (α := α) self (0 : Int) (0 : Int)
    self := t'7
    t'3 := t'6
  let mut piece := t'3
  piece := Rs.slice piece 0 (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)
  return (piece, self)

@[nospecialize] def Gen.network_chunks.RemoteFile.read_whole_once {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (max' : Int) : ((Option (Array Int)) × (Gen.network_chunks.RemoteFile α)) := Id.run do
  let mut self := self
  let t'3 := Gen.network_chunks.RemoteFile.first_chunk (α := α) self
  match t'3 with
  | .ok (t'1, t'2) =>
    self := t'2
  | .error _ => pure ()
  let some t'4 := (Except.map (fun x => x.1) t'3).toOption
    | return (none, self)
  let some t'5 := self.total
    | return (none, self)
  let total := t'5
  if total > max' then
    return (none, self)
  let some t'6 := (if 0 ≤ total ∧ total ≤ (2 ^ 64 - 1) then Except.ok total else Except.error ()).toOption
    | return (none, self)
  let t'9 := Gen.network_chunks.RemoteFile.read_at (α := α) self (0 : Int) t'6
  match t'9 with
  | .ok (t'7, t'8) =>
    self := t'8
  | .error _ => pure ()
  let some t'10 := (Except.map (fun x => x.1) t'9).toOption
    | return (none, self)
  let bytes := t'10
  return (if ((!bytes.isEmpty) && (decide (((Gen.network_chunks.len_u64 (α := α)) bytes) = total))) then some bytes else none, self)

@[nospecialize] def Gen.network_chunks.RemoteFile.read_whole {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) (max' : Int) : ((Option (Array Int)) × (Gen.network_chunks.RemoteFile α)) := Id.run do
  let mut self := self
  for _ in Rs.rangeI (0 : Int) (Gen.network_chunks.MAX_WHOLE_READS (α := α) : Int) do
    let (t'1, t'2) := Gen.network_chunks.RemoteFile.read_whole_once (α := α) self max'
    self := t'2
    let bytes := t'1
    if ¬ (self.changed = true) then
      return (bytes, self)
    let t'4 := Gen.network_chunks.RemoteFile.release (α := α) self
    self := t'4
    self := ({ self with changed := false } : (Gen.network_chunks.RemoteFile α))
  return (none, self)

@[nospecialize] def Gen.network_chunks.RemoteFile.url' {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : String :=
  self.url

@[nospecialize] def Gen.network_chunks.RemoteFile.properties_from_disk {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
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
  let known := Gen.network_chunks.Validators.from_FileProperties (α := α) props
  let kept := Rs.mapGet (Gen.network_chunks.RemoteFile.cache (α := α) self).properties self.url
  let mut t'2 : Gen.network_chunks.Validators := default
  match kept with
  | some kept'3 =>
    t'2 := kept'3
  | none =>
    let t'6 := Rs.mapGet (Gen.network_chunks.RemoteFile.cache (α := α) self).properties self.url
    t'2 := known
  let known'7 := t'2
  self := ({ self with total := some known'7.size } : (Gen.network_chunks.RemoteFile α))
  self := ({ self with version := some known'7 } : (Gen.network_chunks.RemoteFile α))
  return self

@[nospecialize] def Gen.network_chunks.RemoteFile.size {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Option Int) :=
  self.total

@[nospecialize] def Gen.network_chunks.RemoteFile.has_changed {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : Bool :=
  self.changed

@[nospecialize] def Gen.network_chunks.RemoteFile.drop {α : Type} [Num α] (self : (Gen.network_chunks.RemoteFile α)) : (Gen.network_chunks.RemoteFile α) := Id.run do
  let mut self := self
  let t'2 := Gen.network_chunks.RemoteFile.release (α := α) self
  self := t'2
  return self

end ProjModel
