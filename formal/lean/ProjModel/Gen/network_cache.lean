-- Written by formal/extract from src/network_cache.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.network_cache

def DEFAULT_TTL_SECONDS {α : Type} [Num α] : Int :=
  (86400 : Int)

structure Fetched where
  body : (Array Int)
  last_modified : String
  etag : String
deriving Inhabited, Repr, DecidableEq

def CHUNK_SIZE {α : Type} [Num α] : Int :=
  (16 : Int) * (1024 : Int)

def DEFAULT_FILE_NAME {α : Type} [Num α] : String :=
  "cache.db"

def DEFAULT_LOCK_ITERATIONS {α : Type} [Num α] : Int :=
  (30 : Int)

structure FileProperties where
  size : Int
  last_checked : Int
  last_modified : String
  etag : String
deriving Inhabited, Repr, DecidableEq

def INVALIDATED {α : Type} [Num α] : String :=
  "invalidated"

def SCHEMA {α : Type} [Num α] : String :=
  "CREATE TABLE properties(url          TEXT PRIMARY KEY NOT NULL,lastChecked  TIMESTAMP NOT NULL,fileSize     INTEGER NOT NULL,lastModified TEXT,etag         TEXT);CREATE TABLE downloaded_file_properties(url          TEXT PRIMARY KEY NOT NULL,lastChecked  TIMESTAMP NOT NULL,fileSize     INTEGER NOT NULL,lastModified TEXT,etag         TEXT);CREATE TABLE chunk_data(id        INTEGER PRIMARY KEY AUTOINCREMENT CHECK (id > 0),data      BLOB NOT NULL);CREATE TABLE chunks(id        INTEGER PRIMARY KEY AUTOINCREMENT CHECK (id > 0),url       TEXT NOT NULL,offset    INTEGER NOT NULL,data_id   INTEGER NOT NULL,data_size INTEGER NOT NULL,CONSTRAINT fk_chunks_url FOREIGN KEY (url) REFERENCES properties(url),CONSTRAINT fk_chunks_data FOREIGN KEY (data_id) REFERENCES chunk_data(id));CREATE INDEX idx_chunks ON chunks(url, offset);CREATE TABLE linked_chunks(id        INTEGER PRIMARY KEY AUTOINCREMENT CHECK (id > 0),chunk_id  INTEGER NOT NULL,prev      INTEGER,next      INTEGER,CONSTRAINT fk_links_chunkid FOREIGN KEY (chunk_id) REFERENCES chunks(id),CONSTRAINT fk_links_prev FOREIGN KEY (prev) REFERENCES linked_chunks(id),CONSTRAINT fk_links_next FOREIGN KEY (next) REFERENCES linked_chunks(id));CREATE INDEX idx_linked_chunks_chunk_id ON linked_chunks(chunk_id);CREATE TABLE linked_chunks_head_tail(head       INTEGER,tail       INTEGER,CONSTRAINT lht_head FOREIGN KEY (head) REFERENCES linked_chunks(id),CONSTRAINT lht_tail FOREIGN KEY (tail) REFERENCES linked_chunks(id));INSERT INTO linked_chunks_head_tail VALUES (NULL, NULL);"

def expired {α : Type} [Num α] (props : Gen.network_cache.FileProperties) (ttl_seconds : Int) (now : Int) : Bool :=
  (decide (ttl_seconds > (0 : Int))) && (decide (now > (Rs.imax (-(2 ^ 63)) (Rs.imin (2 ^ 63 - 1) (props.last_checked + ttl_seconds)))))

def to_usize {α : Type} [Num α] (value : Int) : Int :=
  (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

end Gen.network_cache

end ProjModel
