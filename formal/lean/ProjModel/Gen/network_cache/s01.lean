-- Written by formal/extract from src/network_cache.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.network_cache.DiskChunkCache (α : Type) where
  conn : (Gen.outside.Connection α)
deriving Inhabited

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.store_chunk.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) (a3 : (Array Int)) (a4 : (Option Int)) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::store_chunk" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.store_chunk.hit] opaque Gen.network_cache.DiskChunkCache.store_chunk {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) (a3 : (Array Int)) (a4 : (Option Int)) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.whole.hit {α : Type} [Num α] {T' : Type} [Inhabited T'] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : (Unit → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T') :=
  dbgTrace "opaque network_cache::DiskChunkCache::whole" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.whole.hit] opaque Gen.network_cache.DiskChunkCache.whole {α : Type} [Num α] {T' : Type} [Inhabited T'] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : (Unit → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T')

@[nospecialize] def Gen.network_cache.DiskChunkCache.insert_chunk {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (index : Int) (data : (Array Int)) (max_bytes : (Option Int)) : (Except Gen.outside.SqlError Unit) :=
  (Gen.network_cache.DiskChunkCache.whole (α := α) self (fun (_ : Unit) => Gen.network_cache.DiskChunkCache.store_chunk (α := α) self url index data max_bytes) : (Except Gen.outside.SqlError Unit))

@[nospecialize] def Gen.network_cache.DiskChunkCache.open' {α : Type} [Num α] (path : String) : (Option (Gen.network_cache.DiskChunkCache α)) :=
  none

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.properties.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Option Gen.network_cache.FileProperties) :=
  dbgTrace "opaque network_cache::DiskChunkCache::properties" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.properties.hit] opaque Gen.network_cache.DiskChunkCache.properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Option Gen.network_cache.FileProperties)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.chunk.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) : (Option (Array Int)) :=
  dbgTrace "opaque network_cache::DiskChunkCache::chunk" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.chunk.hit] opaque Gen.network_cache.DiskChunkCache.chunk {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) : (Option (Array Int))

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.replace_properties.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::replace_properties" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.replace_properties.hit] opaque Gen.network_cache.DiskChunkCache.replace_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit)

@[nospecialize] def Gen.network_cache.DiskChunkCache.insert_properties {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (props : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) :=
  (Gen.network_cache.DiskChunkCache.whole (α := α) self (fun (_ : Unit) => Gen.network_cache.DiskChunkCache.replace_properties (α := α) self url props) : (Except Gen.outside.SqlError Unit))

@[nospecialize] def Gen.network_cache.unix_now {α : Type} [Num α] : Int :=
  Rs.wrapI 64 (Gen.outside.unix_seconds (α := α))

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.expire.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::expire" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.expire.hit] opaque Gen.network_cache.DiskChunkCache.expire {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.download_properties.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Option Gen.network_cache.FileProperties) :=
  dbgTrace "opaque network_cache::DiskChunkCache::download_properties" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.download_properties.hit] opaque Gen.network_cache.DiskChunkCache.download_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Option Gen.network_cache.FileProperties)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.drop.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) : (Gen.network_cache.DiskChunkCache α) :=
  dbgTrace "opaque network_cache::DiskChunkCache::drop" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.drop.hit] opaque Gen.network_cache.DiskChunkCache.drop {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) : (Gen.network_cache.DiskChunkCache α)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.forget_download.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::forget_download" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.forget_download.hit] opaque Gen.network_cache.DiskChunkCache.forget_download {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.move_to_head.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : Int) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::move_to_head" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.move_to_head.hit] opaque Gen.network_cache.DiskChunkCache.move_to_head {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : Int) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.move_to_tail.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : Int) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::move_to_tail" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.move_to_tail.hit] opaque Gen.network_cache.DiskChunkCache.move_to_tail {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : Int) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.set_download_last_checked.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::set_download_last_checked" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.set_download_last_checked.hit] opaque Gen.network_cache.DiskChunkCache.set_download_last_checked {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.set_download_properties.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::set_download_properties" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.set_download_properties.hit] opaque Gen.network_cache.DiskChunkCache.set_download_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.DiskChunkCache.set_properties.hit {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) :=
  dbgTrace "opaque network_cache::DiskChunkCache::set_properties" fun _ => default
@[implemented_by Gen.network_cache.DiskChunkCache.set_properties.hit] opaque Gen.network_cache.DiskChunkCache.set_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit)

@[noinline, nospecialize] def Gen.network_cache.clear.hit {α : Type} [Num α] (a0 : String) : (Except Gen.outside.IoError Unit) :=
  dbgTrace "opaque network_cache::clear" fun _ => default
@[implemented_by Gen.network_cache.clear.hit] opaque Gen.network_cache.clear {α : Type} [Num α] (a0 : String) : (Except Gen.outside.IoError Unit)

@[noinline, nospecialize] def Gen.network_cache.is_busy.hit {α : Type} [Num α] (a0 : Gen.outside.SqlError) : Bool :=
  dbgTrace "opaque network_cache::is_busy" fun _ => default
@[implemented_by Gen.network_cache.is_busy.hit] opaque Gen.network_cache.is_busy {α : Type} [Num α] (a0 : Gen.outside.SqlError) : Bool

@[nospecialize] def Gen.network_cache.is_expired {α : Type} [Num α] (props : Gen.network_cache.FileProperties) (ttl_seconds : Int) : Bool :=
  (Gen.network_cache.expired (α := α)) props ttl_seconds (Gen.network_cache.unix_now (α := α))

@[nospecialize] def Gen.network_cache.lock_max_iterations {α : Type} [Num α] : Int :=
  (let t'1 := (Gen.outside.var (α := α)) "PROJ_LOCK_MAX_ITERS"; match t'1 with | .ok value => (if (¬ (value.isEmpty = true)) then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Rs.trim value)).toOption.getD (0 : Int)) else (match t'1 with | _ => (Gen.network_cache.DEFAULT_LOCK_ITERATIONS (α := α) : Int))) | _ => (match t'1 with | _ => (Gen.network_cache.DEFAULT_LOCK_ITERATIONS (α := α) : Int)))

end ProjModel
