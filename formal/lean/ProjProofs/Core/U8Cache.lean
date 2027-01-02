import ProjProofs.Core.T5Cache
import ProjProofs.Core.T5Pieces

/-! # `cache.db`: a chunk and the properties of a file, written whole, and read back -/

namespace ProjModel.U8Cache

open ProjModel LotC Gen.network_cache Gen.outside T5Pieces

variable {α : Type} [Num α]

/-- What the base is asked to keep a piece: the piece known at this place gets the new bytes and goes first; else the last one of the list is used
again when it is worth nothing or the cache is full; else a new piece is added. Each statement is taken. -/
def u8_kept (c : DiskChunkCache α) (url : String) (index : ℤ) (data : Array ℤ) (most : Option ℤ) : Prop :=
  (∃ id place, T5Known c url index (some (id, place)) ∧
    T5Takes c "UPDATE chunk_data SET data = ?1 WHERE id = ?2" #[.Blob (t5_blob data), .Integer place] ∧ c.move_to_head id = .ok ()) ∨
  (T5Known c url index none ∧ ∃ last full, T5Last c last ∧ T5Full c most full ∧
    match last with
    | some (id, place, old) => if old = "invalidated" ∨ full = true then T5Reused c url index data id place else T5Added c url index data
    | none => T5Added c url index data)

/-- Writing a piece of at most 16384 bytes at a place under `2^63`, for any database: it goes well exactly when the start of a change is taken, then
every statement that keeps the piece, then its end. When a statement of the change is refused, the base is asked to go back to the start, and the
answer is a failure: a piece is never kept by half. -/
theorem u8_insert_chunk (c : DiskChunkCache α) (url : String) (index : ℤ) (data : Array ℤ) (most : Option ℤ)
    (h0 : 0 ≤ index) (h1 : index * 16384 < 2 ^ 63) (h2 : data.size ≤ 16384) :
    (c.insert_chunk url index data most = .ok () ↔
      T5Takes c "SAVEPOINT whole" #[] ∧ u8_kept c url index data most ∧ T5Takes c "RELEASE whole" #[]) ∧
    (T5Takes c "SAVEPOINT whole" #[] → ¬ u8_kept c url index data most → ∃ e, c.store_chunk url index data most = .error e ∧
      c.insert_chunk url index data most = (c.conn.execute_batch "ROLLBACK TO whole; RELEASE whole" >>= fun _ => .error e)) := by
  have key := t5_store_chunk c url index data most h0 h1 h2
  have w := T5Cache.t5_whole c (fun _ => c.store_chunk url index data most)
  refine ⟨?_, fun s n => ?_⟩
  · refine (w.1 ()).trans ?_
    exact and_congr_right fun _ => and_congr_left fun _ => key
  · cases h : c.store_chunk url index data most with
    | ok v => exact absurd (key.1 h) n
    | error e => exact ⟨e, rfl, w.2 e s h⟩

/-- Writing the properties of a file, for any database: it goes well exactly when the start of a change is taken, then, when the base has another size,
date or tag for this address, all the pieces of the old version are put last and taken off the address, then the properties are written, then the end
is taken. When a part is refused the base is asked to go back to the start: the new properties are never kept with the pieces of the old version. -/
theorem u8_insert_properties (c : DiskChunkCache α) (url : String) (p : FileProperties) :
    (c.insert_properties url p = .ok () ↔ T5Takes c "SAVEPOINT whole" #[] ∧
      ((∀ old, c.properties url = some old → ¬ (old.size = p.size ∧ old.last_modified = p.last_modified ∧ old.etag = p.etag) →
        ∃ (rows : Array (Row α)) (ids : List ℤ), c.conn.ask "SELECT id FROM chunks WHERE url = ?1" #[.Text (Rs.bytes url)] = .ok rows ∧
          rows.toList.map (fun row => row.cells[0]?) = ids.map (fun id => some (.Integer id)) ∧ (∀ id ∈ ids, c.move_to_tail id = .ok ()) ∧
          T5Takes c "UPDATE chunks SET url = ?1, offset = -1, data_size = 0 WHERE url = ?2" #[.Text (Rs.bytes "invalidated"), .Text (Rs.bytes url)]) ∧
        c.set_properties url p = .ok ()) ∧ T5Takes c "RELEASE whole" #[]) ∧
    (∀ e, T5Takes c "SAVEPOINT whole" #[] → c.replace_properties url p = .error e →
      c.insert_properties url p = (c.conn.execute_batch "ROLLBACK TO whole; RELEASE whole" >>= fun _ => .error e)) := by
  have w := T5Cache.t5_whole c (fun _ => c.replace_properties url p)
  refine ⟨?_, fun e s h => w.2 e s h⟩
  refine (w.1 ()).trans ?_
  exact and_congr_right fun _ => and_congr_left fun _ => t5_replace_properties c url p

/-- A piece written is read back byte for byte: when the row of this address and this place has the size and the bytes that writing gives to the base,
the zeros after a short piece included, reading gives the piece that was written, for every piece of at most 16384 bytes. -/
theorem u8_chunk_back (c : DiskChunkCache α) (url : String) (index id : ℤ) (data : Array ℤ) (row : Row α)
    (h0 : 0 ≤ index) (h1 : index * 16384 < 2 ^ 63) (h2 : data.size ≤ 16384)
    (h : T5Row c "SELECT chunks.id, chunks.data_size, chunk_data.data FROM chunks JOIN chunk_data ON chunks.data_id = chunk_data.id WHERE chunks.url = ?1 AND chunks.offset = ?2"
      #[.Text (Rs.bytes url), .Integer (index * 16384)] row)
    (cells : row.cells = #[.Integer id, .Integer data.size, .Blob (t5_blob data)]) : c.chunk url index = some data := by
  refine (t5_chunk c url index data).2 ⟨h0, by omega, row, id, data.size, t5_blob data, h, by rw [cells]; rfl, by rw [cells]; rfl, by rw [cells]; rfl,
    by omega, by omega, by simp [t5_blob], ?_⟩
  unfold t5_blob
  rw [Int.toNat_natCast, Array.extract_append]
  simp

end ProjModel.U8Cache
