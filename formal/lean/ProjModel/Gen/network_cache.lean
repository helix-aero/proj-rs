-- Written by formal/extract from src/network_cache.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.network_cache.DEFAULT_FILE_NAME {α : Type} [Num α] : String :=
  "cache.db"

structure Gen.network_cache.Settings where
  path : String
  max_bytes : (Option Int)
  ttl_seconds : Int
deriving Inhabited, Repr, DecidableEq

def Gen.network_cache.DEFAULT_TTL_SECONDS {α : Type} [Num α] : Int :=
  (86400 : Int)

structure Gen.network_cache.DiskChunkCache (α : Type) where
  conn : (Gen.outside.Connection α)
deriving Inhabited

opaque Gen.network_cache.DiskChunkCache.chunk {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) : (Option (Array Int))

def Gen.network_cache.DiskChunkCache.open' {α : Type} [Num α] (path : String) : (Option (Gen.network_cache.DiskChunkCache α)) :=
  none

structure Gen.network_cache.FileProperties where
  size : Int
  last_checked : Int
  last_modified : String
  etag : String
deriving Inhabited, Repr, DecidableEq

opaque Gen.network_cache.DiskChunkCache.insert_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit)

def Gen.network_cache.unix_now {α : Type} [Num α] : Int :=
  Rs.wrapI 64 (Gen.outside.unix_seconds (α := α))

opaque Gen.network_cache.DiskChunkCache.store_chunk {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) (a3 : (Array Int)) (a4 : (Option Int)) : (Except Gen.outside.SqlError Unit)

def Gen.network_cache.DiskChunkCache.insert_chunk {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (index : Int) (data : (Array Int)) (max_bytes : (Option Int)) : (Except Gen.outside.SqlError Unit) :=
  Gen.network_cache.DiskChunkCache.store_chunk (α := α) self url index data max_bytes

opaque Gen.network_cache.DiskChunkCache.properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Option Gen.network_cache.FileProperties)

def Gen.network_cache.expired {α : Type} [Num α] (props : Gen.network_cache.FileProperties) (ttl_seconds : Int) (now : Int) : Bool :=
  (decide (ttl_seconds > (0 : Int))) && (decide (now > (Rs.imax (-(2 ^ 63)) (Rs.imin (2 ^ 63 - 1) (props.last_checked + ttl_seconds)))))

def Gen.network_cache.is_expired {α : Type} [Num α] (props : Gen.network_cache.FileProperties) (ttl_seconds : Int) : Bool :=
  (Gen.network_cache.expired (α := α)) props ttl_seconds (Gen.network_cache.unix_now (α := α))

structure Gen.network_cache.Fetched where
  body : (Array Int)
  last_modified : String
  etag : String
deriving Inhabited, Repr, DecidableEq

def Gen.network_cache.CHUNK_SIZE {α : Type} [Num α] : Int :=
  (16 : Int) * (1024 : Int)

def Gen.network_cache.DEFAULT_LOCK_ITERATIONS {α : Type} [Num α] : Int :=
  (30 : Int)

opaque Gen.network_cache.DiskChunkCache.download_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) : (Option Gen.network_cache.FileProperties)

opaque Gen.network_cache.DiskChunkCache.drop {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) : (Gen.network_cache.DiskChunkCache α)

opaque Gen.network_cache.DiskChunkCache.move_to_head {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : Int) : (Except Gen.outside.SqlError Unit)

opaque Gen.network_cache.DiskChunkCache.move_to_tail {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : Int) : (Except Gen.outside.SqlError Unit)

opaque Gen.network_cache.DiskChunkCache.set_download_last_checked {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Int) : (Except Gen.outside.SqlError Unit)

opaque Gen.network_cache.DiskChunkCache.set_download_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit)

opaque Gen.network_cache.DiskChunkCache.set_properties {α : Type} [Num α] (a0 : (Gen.network_cache.DiskChunkCache α)) (a1 : String) (a2 : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit)

def Gen.network_cache.INVALIDATED {α : Type} [Num α] : String :=
  "invalidated"

def Gen.network_cache.SCHEMA {α : Type} [Num α] : String :=
  "CREATE TABLE properties(url          TEXT PRIMARY KEY NOT NULL,lastChecked  TIMESTAMP NOT NULL,fileSize     INTEGER NOT NULL,lastModified TEXT,etag         TEXT);CREATE TABLE downloaded_file_properties(url          TEXT PRIMARY KEY NOT NULL,lastChecked  TIMESTAMP NOT NULL,fileSize     INTEGER NOT NULL,lastModified TEXT,etag         TEXT);CREATE TABLE chunk_data(id        INTEGER PRIMARY KEY AUTOINCREMENT CHECK (id > 0),data      BLOB NOT NULL);CREATE TABLE chunks(id        INTEGER PRIMARY KEY AUTOINCREMENT CHECK (id > 0),url       TEXT NOT NULL,offset    INTEGER NOT NULL,data_id   INTEGER NOT NULL,data_size INTEGER NOT NULL,CONSTRAINT fk_chunks_url FOREIGN KEY (url) REFERENCES properties(url),CONSTRAINT fk_chunks_data FOREIGN KEY (data_id) REFERENCES chunk_data(id));CREATE INDEX idx_chunks ON chunks(url, offset);CREATE TABLE linked_chunks(id        INTEGER PRIMARY KEY AUTOINCREMENT CHECK (id > 0),chunk_id  INTEGER NOT NULL,prev      INTEGER,next      INTEGER,CONSTRAINT fk_links_chunkid FOREIGN KEY (chunk_id) REFERENCES chunks(id),CONSTRAINT fk_links_prev FOREIGN KEY (prev) REFERENCES linked_chunks(id),CONSTRAINT fk_links_next FOREIGN KEY (next) REFERENCES linked_chunks(id));CREATE INDEX idx_linked_chunks_chunk_id ON linked_chunks(chunk_id);CREATE TABLE linked_chunks_head_tail(head       INTEGER,tail       INTEGER,CONSTRAINT lht_head FOREIGN KEY (head) REFERENCES linked_chunks(id),CONSTRAINT lht_tail FOREIGN KEY (tail) REFERENCES linked_chunks(id));INSERT INTO linked_chunks_head_tail VALUES (NULL, NULL);"

opaque Gen.network_cache.clear {α : Type} [Num α] (a0 : String) : (Except Gen.outside.IoError Unit)

opaque Gen.network_cache.is_busy {α : Type} [Num α] (a0 : Gen.outside.SqlError) : Bool

def Gen.network_cache.lock_max_iterations {α : Type} [Num α] : Int :=
  (let t'1 := (Gen.outside.var (α := α)) "PROJ_LOCK_MAX_ITERS"; match t'1 with | .ok value => (if (¬ (value.isEmpty = true)) then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Rs.trim value)).toOption.getD (0 : Int)) else (match t'1 with | _ => (Gen.network_cache.DEFAULT_LOCK_ITERATIONS (α := α) : Int))) | _ => (match t'1 with | _ => (Gen.network_cache.DEFAULT_LOCK_ITERATIONS (α := α) : Int)))

def Gen.network_cache.to_usize {α : Type} [Num α] (value : Int) : Int :=
  (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

end ProjModel
