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

@[nospecialize] def Gen.network_cache.DiskChunkCache.move_to_head {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (chunk_id : Int) : (Except Gen.outside.SqlError Unit) := do
  let t'4 ← (Gen.outside.Connection.query_row (α := α) self.conn "SELECT id, prev, next FROM linked_chunks WHERE chunk_id = ?1" #[(Gen.outside.ValueRef.Integer chunk_id)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
          let t'2 ← Gen.outside.Row.get_int_opt (α := α) row (1 : Int)
          let t'3 ← Gen.outside.Row.get_int_opt (α := α) row (2 : Int)
          return (t'1, t'2, t'3))) : (Except Gen.outside.SqlError (Int × (Option Int) × (Option Int))))
  let (link, prev, next) := t'4
  let t'7 ← (Gen.outside.Connection.query_row (α := α) self.conn "SELECT head, tail FROM linked_chunks_head_tail" #[] (fun (row : (Gen.outside.Row α)) => (do
          let t'5 ← Gen.outside.Row.get_int_opt (α := α) row (0 : Int)
          let t'6 ← Gen.outside.Row.get_int_opt (α := α) row (1 : Int)
          return (t'5, t'6))) : (Except Gen.outside.SqlError ((Option Int) × (Option Int))))
  let (head, tail) := t'7
  if head = (some link) then
    return ()
  match prev with
  | some previous =>
    let t'9 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET next = ?1 WHERE id = ?2" #[(match next with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null), (Gen.outside.ValueRef.Integer previous)]
  | _ =>
    pure ()
  match next with
  | some following =>
    let t'12 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET prev = ?1 WHERE id = ?2" #[(match prev with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null), (Gen.outside.ValueRef.Integer following)]
  | _ =>
    pure ()
  let tail'14 := if tail = (some link) then prev else tail
  let t'15 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET prev = NULL, next = ?1 WHERE id = ?2" #[(match head with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null), (Gen.outside.ValueRef.Integer link)]
  match head with
  | some old_head =>
    let t'17 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET prev = ?1 WHERE id = ?2" #[(Gen.outside.ValueRef.Integer link), (Gen.outside.ValueRef.Integer old_head)]
  | _ =>
    pure ()
  let t'19 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks_head_tail SET head = ?1, tail = ?2" #[(Gen.outside.ValueRef.Integer link), (match (tail'14.or (some link)) with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null)]
  return ()

@[nospecialize] def Gen.network_cache.DiskChunkCache.store_chunk {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (index : Int) (data : (Array Int)) (max_bytes : (Option Int)) : (Except Gen.outside.SqlError Unit) := do
  let offset := (if (-(2 ^ 63)) ≤ (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (index * (Gen.network_cache.CHUNK_SIZE (α := α) : Int)))) ∧ (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (index * (Gen.network_cache.CHUNK_SIZE (α := α) : Int)))) ≤ (2 ^ 63 - 1) then Except.ok (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (index * (Gen.network_cache.CHUNK_SIZE (α := α) : Int)))) else Except.error ()).toOption.getD ((2 ^ 63 - 1) : Int)
  let mut blob := data
  blob := Rs.slice blob 0 ((Gen.network_cache.to_usize (α := α)) (Gen.network_cache.CHUNK_SIZE (α := α) : Int)) ++ Array.replicate (((Gen.network_cache.to_usize (α := α)) (Gen.network_cache.CHUNK_SIZE (α := α) : Int)).toNat - blob.size) (0 : Int)
  let size := (if (-(2 ^ 63)) ≤ (Int.ofNat data.size) ∧ (Int.ofNat data.size) ≤ (2 ^ 63 - 1) then Except.ok (Int.ofNat data.size) else Except.error ()).toOption.getD ((2 ^ 63 - 1) : Int)
  let t'5 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) self.conn "SELECT id, data_id FROM chunks WHERE url = ?1 AND offset = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes url)), (Gen.outside.ValueRef.Integer offset)] (fun (row : (Gen.outside.Row α)) => (do
          let t'3 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
          let t'4 ← Gen.outside.Row.get_int (α := α) row (1 : Int)
          return (t'3, t'4))) : (Except Gen.outside.SqlError (Int × Int))))
  let existing := t'5
  match existing with
  | some (chunk_id, data_id) =>
    let t'7 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE chunk_data SET data = ?1 WHERE id = ?2" #[(Gen.outside.ValueRef.Blob blob), (Gen.outside.ValueRef.Integer data_id)]
    return (← Gen.network_cache.DiskChunkCache.move_to_head (α := α) self chunk_id)
  | _ =>
    pure ()
  let t'15 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) self.conn "SELECT chunks.id, chunks.data_id, chunks.url FROM chunks JOIN linked_chunks ON linked_chunks.chunk_id = chunks.id WHERE linked_chunks.id = (SELECT tail FROM linked_chunks_head_tail)" #[] (fun (row : (Gen.outside.Row α)) => (do
          let t'12 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
          let t'13 ← Gen.outside.Row.get_int (α := α) row (1 : Int)
          let t'14 ← Gen.outside.Row.get_text (α := α) row (2 : Int)
          return (t'12, t'13, t'14))) : (Except Gen.outside.SqlError (Int × Int × String))))
  let tail := t'15
  let mut t'16 : Bool := default
  let t'17 := max_bytes
  match t'17 with
  | some max' =>
    if (max' > (0 : Int)) then
      let t'19 ← (Gen.outside.Connection.query_row (α := α) self.conn "SELECT COUNT(*) FROM chunks" #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_int (α := α) row (0 : Int)) : (Except Gen.outside.SqlError Int))
      let count := t'19
      t'16 := decide ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (((if 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) then Except.ok count else Except.error ()).toOption.getD (0 : Int)) * (Gen.network_cache.CHUNK_SIZE (α := α) : Int)))) ≥ max')
    else
      match t'17 with
      | _ =>
        t'16 := false
  | _ =>
    match t'17 with
    | _ =>
      t'16 := false
  let full := t'16
  match tail with
  | some (chunk_id, data_id, tail_url) =>
    if (tail_url = (Gen.network_cache.INVALIDATED (α := α) : String)) ∨ (full = true) then
      let t'23 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE chunk_data SET data = ?1 WHERE id = ?2" #[(Gen.outside.ValueRef.Blob blob), (Gen.outside.ValueRef.Integer data_id)]
      let t'24 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE chunks SET url = ?1, offset = ?2, data_size = ?3, data_id = ?4 WHERE id = ?5" #[(Gen.outside.ValueRef.Text (Rs.bytes url)), (Gen.outside.ValueRef.Integer offset), (Gen.outside.ValueRef.Integer size), (Gen.outside.ValueRef.Integer data_id), (Gen.outside.ValueRef.Integer chunk_id)]
      return (← Gen.network_cache.DiskChunkCache.move_to_head (α := α) self chunk_id)
  | _ =>
    pure ()
  let t'26 ← Gen.outside.Connection.execute (α := α) self.conn "INSERT INTO chunk_data(data) VALUES (?1)" #[(Gen.outside.ValueRef.Blob blob)]
  let data_id := Gen.outside.Connection.last_insert_rowid (α := α) self.conn
  let t'27 ← Gen.outside.Connection.execute (α := α) self.conn "INSERT INTO chunks(url, offset, data_id, data_size) VALUES (?1, ?2, ?3, ?4)" #[(Gen.outside.ValueRef.Text (Rs.bytes url)), (Gen.outside.ValueRef.Integer offset), (Gen.outside.ValueRef.Integer data_id), (Gen.outside.ValueRef.Integer size)]
  let chunk_id := Gen.outside.Connection.last_insert_rowid (α := α) self.conn
  let t'28 ← Gen.outside.Connection.execute (α := α) self.conn "INSERT INTO linked_chunks(chunk_id, prev, next) VALUES (?1, NULL, NULL)" #[(Gen.outside.ValueRef.Integer chunk_id)]
  Gen.network_cache.DiskChunkCache.move_to_head (α := α) self chunk_id

@[nospecialize] def Gen.network_cache.DiskChunkCache.whole {α : Type} [Num α] {T' : Type} [Inhabited T'] (self : (Gen.network_cache.DiskChunkCache α)) (body : (Unit → (Except Gen.outside.SqlError T'))) : (Except Gen.outside.SqlError T') := do
  let t'1 ← Gen.outside.Connection.execute_batch (α := α) self.conn "SAVEPOINT whole"
  let answer := body ()
  let t'2 ← Gen.outside.Connection.execute_batch (α := α) self.conn (if answer.toOption.isSome = true then "RELEASE whole" else "ROLLBACK TO whole; RELEASE whole")
  answer

@[nospecialize] def Gen.network_cache.DiskChunkCache.insert_chunk {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (index : Int) (data : (Array Int)) (max_bytes : (Option Int)) : (Except Gen.outside.SqlError Unit) :=
  (Gen.network_cache.DiskChunkCache.whole (α := α) self (fun (_ : Unit) => Gen.network_cache.DiskChunkCache.store_chunk (α := α) self url index data max_bytes) : (Except Gen.outside.SqlError Unit))

@[nospecialize] def Gen.network_cache.DiskChunkCache.open' {α : Type} [Num α] (path : String) : (Option (Gen.network_cache.DiskChunkCache α)) := Id.run do
  if ¬ (((Gen.outside.cache_opens (α := α)) path) = true) then
    return none
  return some ({ conn := (Gen.outside.cache_base (α := α)) path } : (Gen.network_cache.DiskChunkCache α))

@[nospecialize] def Gen.network_cache.properties_of {α : Type} [Num α] (row : (Gen.outside.Row α)) : (Except Gen.outside.SqlError Gen.network_cache.FileProperties) := do
  let t'1 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
  let t'2 ← Gen.outside.Row.get_int (α := α) row (1 : Int)
  let t'3 ← Gen.outside.Row.get_text_opt (α := α) row (2 : Int)
  let t'4 ← Gen.outside.Row.get_text_opt (α := α) row (3 : Int)
  return ({ last_checked := t'1, size := (if 0 ≤ t'2 ∧ t'2 ≤ (2 ^ 64 - 1) then Except.ok t'2 else Except.error ()).toOption.getD (0 : Int), last_modified := t'3.getD default, etag := t'4.getD default } : Gen.network_cache.FileProperties)

@[nospecialize] def Gen.network_cache.DiskChunkCache.properties {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) : (Option Gen.network_cache.FileProperties) :=
  (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) self.conn "SELECT lastChecked, fileSize, lastModified, etag FROM properties WHERE url = ?1" #[(Gen.outside.ValueRef.Text (Rs.bytes url))] (fun (row : (Gen.outside.Row α)) => (Gen.network_cache.properties_of (α := α)) row) : (Except Gen.outside.SqlError Gen.network_cache.FileProperties))).toOption.join

@[nospecialize] def Gen.network_cache.DiskChunkCache.chunk {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (index : Int) : (Option (Array Int)) := do
  let t'1 ← Rs.checkedI 0 (2 ^ 64 - 1) (index * (Gen.network_cache.CHUNK_SIZE (α := α) : Int))
  let t'2 ← (if (-(2 ^ 63)) ≤ t'1 ∧ t'1 ≤ (2 ^ 63 - 1) then Except.ok t'1 else Except.error ()).toOption
  let offset := t'2
  let t'9 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) self.conn "SELECT chunks.id, chunks.data_size, chunk_data.data FROM chunks JOIN chunk_data ON chunks.data_id = chunk_data.id WHERE chunks.url = ?1 AND chunks.offset = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes url)), (Gen.outside.ValueRef.Integer offset)] (fun (row : (Gen.outside.Row α)) => (do
          let t'6 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
          let t'7 ← Gen.outside.Row.get_int (α := α) row (1 : Int)
          let t'8 ← Gen.outside.Row.get_bytes (α := α) row (2 : Int)
          return (t'6, t'7, t'8))) : (Except Gen.outside.SqlError (Int × Int × (Array Int))))).toOption.join
  let (chunk_id, size, data) := t'9
  let t'10 ← (if 0 ≤ size ∧ size ≤ (2 ^ 64 - 1) then Except.ok size else Except.error ()).toOption
  let size'11 := t'10
  let t'12 ← (if 0 ≤ size'11 ∧ size'11 ≤ (2 ^ 64 - 1) then Except.ok size'11 else Except.error ()).toOption
  if (t'12 > (Gen.network_cache.CHUNK_SIZE (α := α) : Int)) ∨ ((Int.ofNat data.size) < size'11) then
    return (← none)
  let u_moved := (Gen.network_cache.DiskChunkCache.whole (α := α) self (fun (_ : Unit) => Gen.network_cache.DiskChunkCache.move_to_head (α := α) self chunk_id) : (Except Gen.outside.SqlError Unit))
  some (Rs.slice data (0 : Int) size'11)

@[nospecialize] def Gen.network_cache.DiskChunkCache.move_to_tail {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (chunk_id : Int) : (Except Gen.outside.SqlError Unit) := do
  let t'4 ← (Gen.outside.Connection.query_row (α := α) self.conn "SELECT id, prev, next FROM linked_chunks WHERE chunk_id = ?1" #[(Gen.outside.ValueRef.Integer chunk_id)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
          let t'2 ← Gen.outside.Row.get_int_opt (α := α) row (1 : Int)
          let t'3 ← Gen.outside.Row.get_int_opt (α := α) row (2 : Int)
          return (t'1, t'2, t'3))) : (Except Gen.outside.SqlError (Int × (Option Int) × (Option Int))))
  let (link, prev, next) := t'4
  let t'7 ← (Gen.outside.Connection.query_row (α := α) self.conn "SELECT head, tail FROM linked_chunks_head_tail" #[] (fun (row : (Gen.outside.Row α)) => (do
          let t'5 ← Gen.outside.Row.get_int_opt (α := α) row (0 : Int)
          let t'6 ← Gen.outside.Row.get_int_opt (α := α) row (1 : Int)
          return (t'5, t'6))) : (Except Gen.outside.SqlError ((Option Int) × (Option Int))))
  let (head, tail) := t'7
  if tail = (some link) then
    return ()
  match prev with
  | some previous =>
    let t'9 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET next = ?1 WHERE id = ?2" #[(match next with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null), (Gen.outside.ValueRef.Integer previous)]
  | _ =>
    pure ()
  match next with
  | some following =>
    let t'12 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET prev = ?1 WHERE id = ?2" #[(match prev with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null), (Gen.outside.ValueRef.Integer following)]
  | _ =>
    pure ()
  match tail with
  | some old_tail =>
    let t'15 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET next = ?1 WHERE id = ?2" #[(Gen.outside.ValueRef.Integer link), (Gen.outside.ValueRef.Integer old_tail)]
  | _ =>
    pure ()
  let t'17 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks SET prev = ?1, next = NULL WHERE id = ?2" #[(match tail with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null), (Gen.outside.ValueRef.Integer link)]
  let head'18 := if head = (some link) then next else head
  let t'19 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE linked_chunks_head_tail SET head = ?1, tail = ?2" #[(match head'18 with | some v => (Gen.outside.ValueRef.Integer v) | none => Gen.outside.ValueRef.Null), (Gen.outside.ValueRef.Integer link)]
  return ()

@[nospecialize] def Gen.network_cache.DiskChunkCache.set_properties {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (props : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) := do
  let size := (if (-(2 ^ 63)) ≤ props.size ∧ props.size ≤ (2 ^ 63 - 1) then Except.ok props.size else Except.error ()).toOption.getD ((2 ^ 63 - 1) : Int)
  let t'1 ← Gen.outside.Connection.execute (α := α) self.conn "INSERT INTO properties (url, lastChecked, fileSize, lastModified, etag) VALUES (?1, ?2, ?3, ?4, ?5) ON CONFLICT(url) DO UPDATE SET lastChecked = excluded.lastChecked, fileSize = excluded.fileSize, lastModified = excluded.lastModified, etag = excluded.etag" #[(Gen.outside.ValueRef.Text (Rs.bytes url)), (Gen.outside.ValueRef.Integer props.last_checked), (Gen.outside.ValueRef.Integer size), (Gen.outside.ValueRef.Text (Rs.bytes props.last_modified)), (Gen.outside.ValueRef.Text (Rs.bytes props.etag))]
  return ()

@[nospecialize] def Gen.network_cache.DiskChunkCache.replace_properties {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (props : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) := do
  match Gen.network_cache.DiskChunkCache.properties (α := α) self url with
  | some cached =>
    let differs := ((decide (cached.size ≠ props.size)) || (decide (cached.last_modified ≠ props.last_modified))) || (decide (cached.etag ≠ props.etag))
    if differs = true then
      let t'1 ← Gen.outside.Connection.prepare (α := α) self.conn "SELECT id FROM chunks WHERE url = ?1"
      let mut statement := t'1
      let t'2 ← (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes url))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_int (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError Int))))
      let t'3 ← Rs.sequence t'2
      let ids := t'3
      for id' in ids do
        let t'4 ← Gen.network_cache.DiskChunkCache.move_to_tail (α := α) self id'
      let t'5 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE chunks SET url = ?1, offset = -1, data_size = 0 WHERE url = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes (Gen.network_cache.INVALIDATED (α := α) : String))), (Gen.outside.ValueRef.Text (Rs.bytes url))]
  | _ =>
    pure ()
  Gen.network_cache.DiskChunkCache.set_properties (α := α) self url props

@[nospecialize] def Gen.network_cache.DiskChunkCache.insert_properties {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (props : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) :=
  (Gen.network_cache.DiskChunkCache.whole (α := α) self (fun (_ : Unit) => Gen.network_cache.DiskChunkCache.replace_properties (α := α) self url props) : (Except Gen.outside.SqlError Unit))

@[nospecialize] def Gen.network_cache.unix_now {α : Type} [Num α] : Int :=
  Rs.wrapI 64 (Gen.outside.unix_seconds (α := α))

@[nospecialize] def Gen.network_cache.DiskChunkCache.expire {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) : (Except Gen.outside.SqlError Unit) := do
  let t'1 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE properties SET lastChecked = 0 WHERE url = ?1" #[(Gen.outside.ValueRef.Text (Rs.bytes url))]
  return ()

@[nospecialize] def Gen.network_cache.is_expired {α : Type} [Num α] (props : Gen.network_cache.FileProperties) (ttl_seconds : Int) : Bool :=
  (Gen.network_cache.expired (α := α)) props ttl_seconds (Gen.network_cache.unix_now (α := α))

@[nospecialize] def Gen.network_cache.DiskChunkCache.forget_download {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) : (Except Gen.outside.SqlError Unit) := do
  let t'1 ← Gen.outside.Connection.execute (α := α) self.conn "DELETE FROM downloaded_file_properties WHERE url = ?1" #[(Gen.outside.ValueRef.Text (Rs.bytes url))]
  let t'2 ← Gen.outside.Connection.pragma_update (α := α) self.conn none "locking_mode" "EXCLUSIVE"
  Gen.outside.Connection.execute_batch (α := α) self.conn "COMMIT; BEGIN EXCLUSIVE"

@[nospecialize] def Gen.network_cache.DiskChunkCache.set_download_properties {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (props : Gen.network_cache.FileProperties) : (Except Gen.outside.SqlError Unit) := do
  let size := (if (-(2 ^ 63)) ≤ props.size ∧ props.size ≤ (2 ^ 63 - 1) then Except.ok props.size else Except.error ()).toOption.getD ((2 ^ 63 - 1) : Int)
  let t'1 ← Gen.outside.Connection.execute (α := α) self.conn "INSERT INTO downloaded_file_properties (url, lastChecked, fileSize, lastModified, etag) VALUES (?1, ?2, ?3, ?4, ?5) ON CONFLICT(url) DO UPDATE SET lastChecked = excluded.lastChecked, fileSize = excluded.fileSize, lastModified = excluded.lastModified, etag = excluded.etag" #[(Gen.outside.ValueRef.Text (Rs.bytes url)), (Gen.outside.ValueRef.Integer props.last_checked), (Gen.outside.ValueRef.Integer size), (Gen.outside.ValueRef.Text (Rs.bytes props.last_modified)), (Gen.outside.ValueRef.Text (Rs.bytes props.etag))]
  return ()

@[nospecialize] def Gen.network_cache.DiskChunkCache.download_properties {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) : (Option Gen.network_cache.FileProperties) :=
  (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) self.conn "SELECT lastChecked, fileSize, lastModified, etag FROM downloaded_file_properties WHERE url = ?1" #[(Gen.outside.ValueRef.Text (Rs.bytes url))] (fun (row : (Gen.outside.Row α)) => (Gen.network_cache.properties_of (α := α)) row) : (Except Gen.outside.SqlError Gen.network_cache.FileProperties))).toOption.join

@[nospecialize] def Gen.network_cache.DiskChunkCache.drop {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) : (Gen.network_cache.DiskChunkCache α) := Id.run do
  let mut self := self
  let u_committed := Gen.outside.Connection.execute_batch (α := α) self.conn "COMMIT"
  return self

@[nospecialize] def Gen.network_cache.is_busy {α : Type} [Num α] (error : Gen.outside.SqlError) : Bool :=
  match error with | Gen.outside.SqlError.SqliteFailure code _ => (if (code.code = Gen.outside.ErrorCode.DatabaseBusy) then true else (match error with | _ => false)) | _ => (match error with | _ => false)

@[nospecialize] def Gen.network_cache.lock_max_iterations {α : Type} [Num α] : Int :=
  (let t'1 := (Gen.outside.var (α := α)) "PROJ_LOCK_MAX_ITERS"; match t'1 with | .ok value => (if (¬ (value.isEmpty = true)) then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Rs.trim value)).toOption.getD (0 : Int)) else (match t'1 with | _ => (Gen.network_cache.DEFAULT_LOCK_ITERATIONS (α := α) : Int))) | _ => (match t'1 with | _ => (Gen.network_cache.DEFAULT_LOCK_ITERATIONS (α := α) : Int)))

@[nospecialize] def Gen.network_cache.DiskChunkCache.open_written {α : Type} [Num α] (path : String) : (Option (Gen.network_cache.DiskChunkCache α)) := do
  match Rs.parent path with
  | some parent =>
    if ¬ (parent.isEmpty = true) then
      let u_created := (Gen.outside.create_dir_all (α := α)) parent
  | _ =>
    pure ()
  let t'3 ← ((Gen.outside.Connection.open' (α := α)) path).toOption
  let conn := t'3
  let t'4 ← (Gen.outside.Connection.pragma_update (α := α) conn none "foreign_keys" "0").toOption
  let max_attempts := Gen.network_cache.lock_max_iterations (α := α)
  let mut attempt := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    let t'5 := Gen.outside.Connection.execute_batch (α := α) conn "BEGIN EXCLUSIVE"
    match t'5 with
    | .ok () =>
      break
    | .error error =>
      if (((Gen.network_cache.is_busy (α := α)) error) = true) then
        if attempt ≥ max_attempts then
          return (← none)
        attempt := attempt + (1 : Int)
      else
        match t'5 with
        | .error _ =>
          return (← none)
        | _ =>
          return default
    | _ =>
      match t'5 with
      | .error _ =>
        return (← none)
      | _ =>
        return default
  let cache := ({ conn := conn } : (Gen.network_cache.DiskChunkCache α))
  let t'6 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) cache.conn "SELECT 1 FROM sqlite_master WHERE name = 'properties'" #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_int (α := α) row (0 : Int)) : (Except Gen.outside.SqlError Int))).toOption
  let has_structure := t'6.isSome
  if ¬ (has_structure = true) then
    let t'7 ← (Gen.outside.Connection.execute_batch (α := α) cache.conn (Gen.network_cache.SCHEMA (α := α) : String)).toOption
  some cache

@[nospecialize] def Gen.network_cache.DiskChunkCache.set_download_last_checked {α : Type} [Num α] (self : (Gen.network_cache.DiskChunkCache α)) (url : String) (checked : Int) : (Except Gen.outside.SqlError Unit) := do
  let t'1 ← Gen.outside.Connection.execute (α := α) self.conn "UPDATE downloaded_file_properties SET lastChecked = ?1 WHERE url = ?2" #[(Gen.outside.ValueRef.Integer checked), (Gen.outside.ValueRef.Text (Rs.bytes url))]
  return ()

@[nospecialize] def Gen.network_cache.clear {α : Type} [Num α] (path : String) : (Except Gen.outside.IoError Unit) := do
  for suffix in #["", "-journal", "-wal", "-shm"] do
    let mut name := path
    name := name ++ suffix
    let t'1 := (Gen.outside.remove_file (α := α)) name
    match t'1 with
    | .ok () =>
      pure ()
    | .error error =>
      if ((Gen.outside.IoError.kind (α := α) error) = Gen.outside.ErrorKind.NotFound) then
        pure ()
      else
        match t'1 with
        | .error error =>
          throw error
        | _ =>
          throw default
    | _ =>
      match t'1 with
      | .error error =>
        throw error
      | _ =>
        throw default
  return ()

@[nospecialize] def Gen.network_cache.unix_now_written {α : Type} [Num α] : Int :=
  ((Gen.outside.since_epoch (α := α)).toOption.bind (fun (elapsed : Int) => (if (-(2 ^ 63)) ≤ (Int.tdiv elapsed 1000) ∧ (Int.tdiv elapsed 1000) ≤ (2 ^ 63 - 1) then Except.ok (Int.tdiv elapsed 1000) else Except.error ()).toOption)).getD (0 : Int)

end ProjModel
