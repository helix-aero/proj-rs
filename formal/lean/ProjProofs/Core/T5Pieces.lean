import ProjProofs.LemmasC
import ProjModel.Gen.network_cache.s01

/-! # `cache.db`: the pieces of the files, read, stored, made worthless -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.T5Pieces

open ProjModel LotC Gen.network_cache Gen.outside

variable {α : Type} [Num α]

/-! ## Rows and answers -/

/-- The database accepts this statement with these values. -/
def T5Takes (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) : Prop := ∃ rows, c.conn.ask sql values = .ok rows

/-- The first row the database gives to this question. -/
def T5Row (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) (row : Row α) : Prop :=
  ∃ rows, c.conn.ask sql values = .ok rows ∧ rows[0]? = some row

section answers
variable {T U ε : Type}

theorem t5_bind (x : Except ε T) (k : T → Except ε U) (r : U) : (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => simp [except_bind_error]
  | ok a => simp [except_bind_ok]

theorem t5_pure (a b : T) : ((pure a : Except ε T) = .ok b) ↔ a = b := by simp [except_pure]


/-- A loop that only goes on or fails ends well exactly when each of its rounds does. -/
theorem t5_loop {β : Type} (l : List β) (f : β → PUnit.{1} → Except ε (ForInStep PUnit.{1})) (on : ∀ b r, f b ⟨⟩ = .ok r → r = .yield ⟨⟩) :
    forIn l PUnit.unit f = .ok ⟨⟩ ↔ ∀ b ∈ l, f b ⟨⟩ = .ok (.yield ⟨⟩) := by
  induction l with
  | nil => simp [except_pure]
  | cons a l ih =>
    rw [List.forIn_cons, t5_bind]
    constructor
    · rintro ⟨r, h1, h2⟩
      have e := on a r h1
      subst e
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact ih.1 h2 b hb
    · intro h
      exact ⟨_, h a (by simp), ih.2 fun b hb => h b (by simp [hb])⟩
end answers

theorem t5_ref (row : Row α) (i : ℤ) (v : ValueRef α) : row.get_ref i = .ok v ↔ row.cells[i.toNat]? = some v := by
  unfold Row.get_ref Rs.okOr Rs.getO
  cases row.cells[i.toNat]? <;> simp

theorem t5_int (row : Row α) (i v : ℤ) : row.get_int i = .ok v ↔ row.cells[i.toNat]? = some (.Integer v) := by
  unfold Row.get_int
  rw [t5_bind]
  constructor
  · rintro ⟨a, h1, h2⟩
    rw [t5_ref] at h1
    cases a <;> simp [except_pure, except_throw] at h2
    rw [h1, h2]
  · intro h
    exact ⟨_, (t5_ref row i _).2 h, rfl⟩

theorem t5_text (row : Row α) (i : ℤ) (s : String) :
    row.get_text i = .ok s ↔ ∃ b, row.cells[i.toNat]? = some (.Text b) ∧ s = Rs.fromUtf8Lossy b := by
  unfold Row.get_text
  rw [t5_bind]
  constructor
  · rintro ⟨a, h1, h2⟩
    rw [t5_ref] at h1
    cases a <;> simp [except_pure, except_throw] at h2
    exact ⟨_, h1, h2.symm⟩
  · rintro ⟨b, h, rfl⟩
    exact ⟨_, (t5_ref row i _).2 h, rfl⟩

theorem t5_bytes (row : Row α) (i : ℤ) (v : Array ℤ) : row.get_bytes i = .ok v ↔ row.cells[i.toNat]? = some (.Blob v) := by
  unfold Row.get_bytes
  rw [t5_bind]
  constructor
  · rintro ⟨a, h1, h2⟩
    rw [t5_ref] at h1
    cases a <;> simp [except_pure, except_throw] at h2
    rw [h1, h2]
  · intro h
    exact ⟨_, (t5_ref row i _).2 h, rfl⟩

theorem t5_query_row {T : Type} [Inhabited T] (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) (read : Row α → Except SqlError T) (v : T) :
    c.conn.query_row sql values read = .ok v ↔ ∃ row, T5Row c sql values row ∧ read row = .ok v := by
  unfold Connection.query_row T5Row
  rw [t5_bind]
  constructor
  · rintro ⟨rows, h1, h2⟩
    dsimp only [Rs.getO] at h2
    split at h2
    · rename_i row hr
      exact ⟨row, ⟨rows, h1, hr⟩, h2⟩
    · simp [except_throw] at h2
  · rintro ⟨row, ⟨rows, h1, h2⟩, h3⟩
    refine ⟨rows, h1, ?_⟩
    have h2 : Rs.getO rows 0 = some row := h2
    dsimp only
    rw [h2]; exact h3

theorem t5_optional {T : Type} [Inhabited T] (x : Except SqlError T) (v : T) :
    (Gen.outside.optional (α := α) x).toOption.join = some v ↔ x = .ok v := by
  unfold Gen.outside.optional
  split <;> simp [Except.toOption]

theorem t5_execute (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) :
    (∃ n, c.conn.execute sql values = .ok n) ↔ T5Takes c sql values := by
  unfold Connection.execute T5Takes
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨a, h1, _⟩ := (t5_bind _ _ _).1 h
    exact ⟨a, h1⟩
  · rintro ⟨a, h⟩
    exact ⟨_, (t5_bind _ _ _).2 ⟨a, h, rfl⟩⟩

/-- A statement, then the rest: it goes well when the statement is taken and the rest goes well. -/
theorem t5_then {T : Type} (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) (k : Except SqlError T) (r : T) :
    ((c.conn.execute sql values >>= fun _ => k) = .ok r) ↔ T5Takes c sql values ∧ k = .ok r := by
  rw [t5_bind, ← t5_execute]
  constructor
  · rintro ⟨a, h, k⟩; exact ⟨⟨a, h⟩, k⟩
  · rintro ⟨⟨a, h⟩, k⟩; exact ⟨a, h, k⟩

/-! ## The pieces -/

/-- A piece is served exactly when its place fits a signed number of 64 bits, the base has a row for this address and this place, and the size it tells
is at most 16384 and at most the bytes it holds. The piece is then the first bytes of what is held, as many as this size: never more than 16384.
Whether it could be put first in the list changes nothing. -/
theorem t5_chunk (c : DiskChunkCache α) (url : String) (index : ℤ) (out : Array ℤ) :
    c.chunk url index = some out ↔ 0 ≤ index ∧ index * 16384 ≤ 2 ^ 63 - 1 ∧ ∃ row id size data,
      T5Row c "SELECT chunks.id, chunks.data_size, chunk_data.data FROM chunks JOIN chunk_data ON chunks.data_id = chunk_data.id WHERE chunks.url = ?1 AND chunks.offset = ?2"
        #[.Text (Rs.bytes url), .Integer (index * 16384)] row ∧
      row.cells[0]? = some (.Integer id) ∧ row.cells[1]? = some (.Integer size) ∧ row.cells[2]? = some (.Blob data) ∧
      0 ≤ size ∧ size ≤ 16384 ∧ size ≤ data.size ∧ out = data.extract 0 size.toNat := by
  have cap : ∀ lo hi n v : ℤ, (if lo ≤ n ∧ n ≤ hi then Except.ok n else Except.error () : Except Unit ℤ).toOption = some v ↔
      (lo ≤ n ∧ n ≤ hi) ∧ v = n := by
    intro lo hi n v
    split
    · rename_i h; simp [Except.toOption, h, eq_comm]
    · rename_i h; simp [Except.toOption, h]
  have chk : ∀ lo hi n v : ℤ, Rs.checkedI lo hi n = some v ↔ (lo ≤ n ∧ n ≤ hi) ∧ v = n := by
    intro lo hi n v
    unfold Rs.checkedI
    split
    · rename_i h; simp [h, eq_comm]
    · rename_i h; simp [h]
  have read : ∀ (row : Row α) (a b : ℤ) (d : Array ℤ),
      ((row.get_int 0 >>= fun x => row.get_int 1 >>= fun y => row.get_bytes 2 >>= fun z => pure (x, y, z) : Except SqlError _) = .ok (a, b, d)) ↔
        row.cells[0]? = some (.Integer a) ∧ row.cells[1]? = some (.Integer b) ∧ row.cells[2]? = some (.Blob d) := by
    intro row a b d
    simp only [t5_bind, t5_int, t5_bytes, t5_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨x, h1, y, h2, z, h3, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨a, h1, b, h2, d, h3, rfl, rfl, rfl⟩
  have size : CHUNK_SIZE (α := α) = 16384 := rfl
  unfold DiskChunkCache.chunk
  rw [size]
  constructor
  · intro k0
    obtain ⟨a, h1, k1⟩ := Option.bind_eq_some_iff.1 k0
    clear k0
    obtain ⟨⟨h1, h1'⟩, rfl⟩ := (chk _ _ _ _).1 h1
    obtain ⟨b, h2, k2⟩ := Option.bind_eq_some_iff.1 k1
    clear k1
    obtain ⟨⟨h2, h2'⟩, rfl⟩ := (cap _ _ _ _).1 h2
    obtain ⟨⟨id, n, data⟩, h3, k3⟩ := Option.bind_eq_some_iff.1 k2
    clear k2
    obtain ⟨row, q3, q4⟩ := (t5_query_row _ _ _ _ _).1 ((t5_optional _ _).1 h3)
    obtain ⟨c0, c1, c2⟩ := (read row id n data).1 q4
    obtain ⟨b, h5, k4⟩ := Option.bind_eq_some_iff.1 k3
    clear k3
    obtain ⟨⟨q5, _⟩, e5⟩ := (cap _ _ _ _).1 h5
    obtain ⟨d, h6, k5⟩ := Option.bind_eq_some_iff.1 k4
    clear k4
    obtain ⟨_, e6⟩ := (cap _ _ _ _).1 h6
    dsimp only at k5 e6
    subst e6 e5
    split at k5
    · cases k5
    · rename_i no
      rw [not_or, not_lt, not_lt] at no
      exact ⟨by omega, h2', row, id, _, data, q3, c0, c1, c2, q5, no.1, no.2, (Option.some.inj k5).symm⟩
  · rintro ⟨h1, h2, row, id, n, data, h3, c0, c1, c2, h4, h5, h6, rfl⟩
    refine Option.bind_eq_some_iff.2 ⟨_, (chk _ _ _ _).2 ⟨⟨by omega, by omega⟩, rfl⟩, ?_⟩
    refine Option.bind_eq_some_iff.2 ⟨_, (cap _ _ _ _).2 ⟨⟨by omega, h2⟩, rfl⟩, ?_⟩
    refine Option.bind_eq_some_iff.2 ⟨(id, n, data), (t5_optional _ _).2 ((t5_query_row _ _ _ _ _).2
      ⟨row, h3, (read row id n data).2 ⟨c0, c1, c2⟩⟩), ?_⟩
    refine Option.bind_eq_some_iff.2 ⟨_, (cap _ _ _ _).2 ⟨⟨h4, by omega⟩, rfl⟩, ?_⟩
    refine Option.bind_eq_some_iff.2 ⟨_, (cap _ _ _ _).2 ⟨⟨h4, by omega⟩, rfl⟩, ?_⟩
    dsimp only
    rw [ite_eq_right (by rintro (h | h); exacts [absurd h (not_lt.2 h5), absurd h (not_lt.2 h6)])]
    rfl

/-- The base has no row for this question. -/
def T5None (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) : Prop :=
  (∃ rows, c.conn.ask sql values = .ok rows ∧ rows[0]? = none) ∨ c.conn.ask sql values = .error .QueryReturnedNoRows

private theorem t5_optional_none {T : Type} [Inhabited T] (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α))
    (read : Row α → Except SqlError T) (never : ∀ row, read row ≠ .error .QueryReturnedNoRows) :
    Gen.outside.optional (α := α) (c.conn.query_row sql values read) = .ok none ↔ T5None c sql values := by
  have a : ∀ x : Except SqlError T, Gen.outside.optional (α := α) x = .ok none ↔ x = .error .QueryReturnedNoRows := by
    intro x; unfold Gen.outside.optional; split <;> simp_all
  rw [a]
  unfold Connection.query_row T5None
  cases h : c.conn.ask sql values with
  | error e => simp [except_bind_error]
  | ok rows =>
    rw [except_bind_ok]
    dsimp only [Rs.getO]
    have z : (0 : ℤ).toNat = 0 := rfl
    rw [z]
    cases hr : rows[0]? with
    | none => exact iff_of_true rfl (Or.inl ⟨rows, rfl, hr⟩)
    | some row => exact iff_of_false (never row) (by
        rintro (⟨r, e, e'⟩ | e)
        · cases e; rw [hr] at e'; cases e'
        · cases e)

private theorem t5_optional_some {T : Type} [Inhabited T] (x : Except SqlError T) (v : T) :
    Gen.outside.optional (α := α) x = .ok (some v) ↔ x = .ok v := by
  unfold Gen.outside.optional; split <;> simp

private theorem t5_ref_never (row : Row α) (i : ℤ) : row.get_ref i ≠ .error .QueryReturnedNoRows := by
  unfold Row.get_ref Rs.okOr; split <;> simp

private theorem t5_int_never (row : Row α) (i : ℤ) : row.get_int i ≠ .error .QueryReturnedNoRows := by
  have := t5_ref_never row i
  unfold Row.get_int
  cases h : row.get_ref i with
  | error e => rw [h] at this; rw [except_bind_error]; simpa using this
  | ok v => cases v <;> simp [except_bind_ok, except_pure, except_throw]

private theorem t5_text_never (row : Row α) (i : ℤ) : row.get_text i ≠ .error .QueryReturnedNoRows := by
  have := t5_ref_never row i
  unfold Row.get_text
  cases h : row.get_ref i with
  | error e => rw [h] at this; rw [except_bind_error]; simpa using this
  | ok v => cases v <;> simp [except_bind_ok, except_pure, except_throw]

private theorem t5_never_bind {T U : Type} (x : Except SqlError T) (k : T → Except SqlError U) (h : x ≠ .error .QueryReturnedNoRows)
    (h' : ∀ a, k a ≠ .error .QueryReturnedNoRows) : (x >>= k) ≠ .error .QueryReturnedNoRows := by
  cases x with
  | error e => simpa [except_bind_error] using h
  | ok a => exact h' a

/-- The bytes of a piece as they are kept: always 16384, zeros at the end. -/
def t5_blob (data : Array ℤ) : Array ℤ := data ++ Array.replicate (16384 - data.size) 0

/-- The piece kept at this place, and where its bytes are; `none` when there is none. -/
def T5Known (c : DiskChunkCache α) (url : String) (index : ℤ) : Option (ℤ × ℤ) → Prop
  | some (id, data) => ∃ row, T5Row c "SELECT id, data_id FROM chunks WHERE url = ?1 AND offset = ?2"
      #[.Text (Rs.bytes url), .Integer (index * 16384)] row ∧ row.cells[0]? = some (.Integer id) ∧ row.cells[1]? = some (.Integer data)
  | none => T5None c "SELECT id, data_id FROM chunks WHERE url = ?1 AND offset = ?2" #[.Text (Rs.bytes url), .Integer (index * 16384)]

/-- The last piece of the list, where its bytes are and its address; `none` when the list is empty. -/
def T5Last (c : DiskChunkCache α) : Option (ℤ × ℤ × String) → Prop
  | some (id, data, url) => ∃ row, T5Row c "SELECT chunks.id, chunks.data_id, chunks.url FROM chunks JOIN linked_chunks ON linked_chunks.chunk_id = chunks.id WHERE linked_chunks.id = (SELECT tail FROM linked_chunks_head_tail)"
      #[] row ∧ row.cells[0]? = some (.Integer id) ∧ row.cells[1]? = some (.Integer data) ∧
      ∃ b, row.cells[2]? = some (.Text b) ∧ url = Rs.fromUtf8Lossy b
  | none => T5None c "SELECT chunks.id, chunks.data_id, chunks.url FROM chunks JOIN linked_chunks ON linked_chunks.chunk_id = chunks.id WHERE linked_chunks.id = (SELECT tail FROM linked_chunks_head_tail)" #[]

/-- Whether the cache is full: never without a positive limit; else when the pieces counted, 16384 bytes each, reach it. -/
def T5Full (c : DiskChunkCache α) (most : Option ℤ) (full : Bool) : Prop :=
  if 0 < most.getD 0 then ∃ row n, T5Row c "SELECT COUNT(*) FROM chunks" #[] row ∧ row.cells[0]? = some (.Integer n) ∧
    full = decide (most.getD 0 ≤ Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 0) * 16384)))
  else full = false

/-- A new piece is added: its bytes, then the piece, then its link, which goes first. -/
def T5Added (c : DiskChunkCache α) (url : String) (index : ℤ) (data : Array ℤ) : Prop :=
  T5Takes c "INSERT INTO chunk_data(data) VALUES (?1)" #[.Blob (t5_blob data)] ∧
  T5Takes c "INSERT INTO chunks(url, offset, data_id, data_size) VALUES (?1, ?2, ?3, ?4)"
    #[.Text (Rs.bytes url), .Integer (index * 16384), .Integer c.conn.last_insert_rowid, .Integer data.size] ∧
  T5Takes c "INSERT INTO linked_chunks(chunk_id, prev, next) VALUES (?1, NULL, NULL)" #[.Integer c.conn.last_insert_rowid] ∧
  c.move_to_head c.conn.last_insert_rowid = .ok ()

/-- The last piece is used again for this one: its bytes, then its address, place and size, and it goes first. -/
def T5Reused (c : DiskChunkCache α) (url : String) (index : ℤ) (data : Array ℤ) (id place : ℤ) : Prop :=
  T5Takes c "UPDATE chunk_data SET data = ?1 WHERE id = ?2" #[.Blob (t5_blob data), .Integer place] ∧
  T5Takes c "UPDATE chunks SET url = ?1, offset = ?2, data_size = ?3, data_id = ?4 WHERE id = ?5"
    #[.Text (Rs.bytes url), .Integer (index * 16384), .Integer data.size, .Integer place, .Integer id] ∧
  c.move_to_head id = .ok ()

private theorem t5_known (c : DiskChunkCache α) (url : String) (index : ℤ) (v : Option (ℤ × ℤ)) :
    Gen.outside.optional (α := α) (c.conn.query_row "SELECT id, data_id FROM chunks WHERE url = ?1 AND offset = ?2"
      #[.Text (Rs.bytes url), .Integer (index * 16384)] fun row => (do let a ← row.get_int 0; let b ← row.get_int 1; return (a, b))) = .ok v ↔
      T5Known c url index v := by
  cases v with
  | none =>
    exact t5_optional_none c _ _ _ fun row => t5_never_bind _ _ (t5_int_never row _) fun a => t5_never_bind _ _ (t5_int_never row _) fun b => by
      simp [except_pure]
  | some v =>
    obtain ⟨a, b⟩ := v
    rw [t5_optional_some, t5_query_row]
    refine exists_congr fun row => and_congr_right fun _ => ?_
    simp only [t5_bind, t5_int, t5_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨x, h1, y, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨a, h1, b, h2, rfl, rfl⟩

private theorem t5_last (c : DiskChunkCache α) (v : Option (ℤ × ℤ × String)) :
    Gen.outside.optional (α := α) (c.conn.query_row "SELECT chunks.id, chunks.data_id, chunks.url FROM chunks JOIN linked_chunks ON linked_chunks.chunk_id = chunks.id WHERE linked_chunks.id = (SELECT tail FROM linked_chunks_head_tail)"
      #[] fun row => (do let a ← row.get_int 0; let b ← row.get_int 1; let d ← row.get_text 2; return (a, b, d))) = .ok v ↔ T5Last c v := by
  cases v with
  | none =>
    exact t5_optional_none c _ _ _ fun row => t5_never_bind _ _ (t5_int_never row _) fun a => t5_never_bind _ _ (t5_int_never row _) fun b =>
      t5_never_bind _ _ (t5_text_never row _) fun d => by simp [except_pure]
  | some v =>
    obtain ⟨a, b, d⟩ := v
    rw [t5_optional_some, t5_query_row]
    refine exists_congr fun row => and_congr_right fun _ => ?_
    simp only [t5_bind, t5_int, t5_text, t5_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨x, h1, y, h2, z, h3, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨a, h1, b, h2, d, h3, rfl, rfl, rfl⟩

/-- Storing a piece of at most 16384 bytes at a place under `2^63`. It goes well exactly in these cases. The piece is kept already: its bytes are
replaced and it goes first. It is not: the last of the list is used again when it is worth nothing any more or the cache is full, else a piece is
added. Every statement needed is taken by the base, and no other one is asked. -/
theorem t5_store_chunk (c : DiskChunkCache α) (url : String) (index : ℤ) (data : Array ℤ) (most : Option ℤ)
    (h0 : 0 ≤ index) (h1 : index * 16384 < 2 ^ 63) (h2 : data.size ≤ 16384) :
    c.store_chunk url index data most = .ok () ↔
      (∃ id place, T5Known c url index (some (id, place)) ∧
        T5Takes c "UPDATE chunk_data SET data = ?1 WHERE id = ?2" #[.Blob (t5_blob data), .Integer place] ∧ c.move_to_head id = .ok ()) ∨
      (T5Known c url index none ∧ ∃ last full, T5Last c last ∧ T5Full c most full ∧
        match last with
        | some (id, place, old) => if old = "invalidated" ∨ full = true then T5Reused c url index data id place else T5Added c url index data
        | none => T5Added c url index data) := by
  have size : CHUNK_SIZE (α := α) = 16384 := rfl
  have piece : to_usize (α := α) 16384 = 16384 := by unfold to_usize; decide
  have at1 : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (index * 16384)) = index * 16384 := by unfold Rs.imax Rs.imin; omega
  have at2 : (if (-(2 ^ 63)) ≤ index * 16384 ∧ index * 16384 ≤ (2 ^ 63 - 1) then Except.ok (index * 16384) else Except.error ()).toOption.getD
      ((2 ^ 63 - 1) : ℤ) = index * 16384 := by rw [ite_eq_left (by omega)]; rfl
  have at3 : (if (-(2 ^ 63)) ≤ (Int.ofNat data.size) ∧ (Int.ofNat data.size) ≤ (2 ^ 63 - 1) then Except.ok (Int.ofNat data.size) else
      Except.error ()).toOption.getD ((2 ^ 63 - 1) : ℤ) = data.size := by rw [ite_eq_left (by simp; omega)]; rfl
  have blob : Rs.slice data 0 16384 ++ Array.replicate ((16384 : ℤ).toNat - data.size) (0 : ℤ) = t5_blob data := by
    unfold Rs.slice t5_blob
    have : data.extract (0 : ℤ).toNat (16384 : ℤ).toNat = data := by
      apply Array.ext
      · simp; omega
      · intro i _ _; simp
    rw [this, show (16384 : ℤ).toNat = 16384 from rfl]
  unfold DiskChunkCache.store_chunk
  dsimp only
  rw [size, piece, at1, at2, at3, blob, t5_bind]
  have added : ((c.conn.execute "INSERT INTO chunk_data(data) VALUES (?1)" #[ValueRef.Blob (t5_blob data)] >>= fun _ =>
      c.conn.execute "INSERT INTO chunks(url, offset, data_id, data_size) VALUES (?1, ?2, ?3, ?4)"
        #[.Text (Rs.bytes url), .Integer (index * 16384), .Integer c.conn.last_insert_rowid, .Integer data.size] >>= fun _ =>
      c.conn.execute "INSERT INTO linked_chunks(chunk_id, prev, next) VALUES (?1, NULL, NULL)" #[.Integer c.conn.last_insert_rowid] >>= fun _ =>
      c.move_to_head c.conn.last_insert_rowid) = .ok ()) ↔ T5Added c url index data := by
    simp only [t5_then, T5Added]
  have reused : ∀ id place : ℤ, ((c.conn.execute "UPDATE chunk_data SET data = ?1 WHERE id = ?2" #[.Blob (t5_blob data), .Integer place] >>= fun _ =>
      c.conn.execute "UPDATE chunks SET url = ?1, offset = ?2, data_size = ?3, data_id = ?4 WHERE id = ?5"
        #[.Text (Rs.bytes url), .Integer (index * 16384), .Integer data.size, .Integer place, .Integer id] >>= fun _ =>
      c.move_to_head id) = .ok ()) ↔ T5Reused c url index data id place := by
    intro id place; simp only [t5_then, T5Reused]
  have rest : ∀ (last : Option (ℤ × ℤ × String)) (full : Bool), ((match last with
      | some (chunk_id, data_id, tail_url) => if tail_url = INVALIDATED (α := α) ∨ full = true then
          c.conn.execute "UPDATE chunk_data SET data = ?1 WHERE id = ?2" #[.Blob (t5_blob data), .Integer data_id] >>= fun _ =>
          c.conn.execute "UPDATE chunks SET url = ?1, offset = ?2, data_size = ?3, data_id = ?4 WHERE id = ?5"
            #[.Text (Rs.bytes url), .Integer (index * 16384), .Integer data.size, .Integer data_id, .Integer chunk_id] >>= fun _ =>
          c.move_to_head chunk_id
        else c.conn.execute "INSERT INTO chunk_data(data) VALUES (?1)" #[ValueRef.Blob (t5_blob data)] >>= fun _ =>
          c.conn.execute "INSERT INTO chunks(url, offset, data_id, data_size) VALUES (?1, ?2, ?3, ?4)"
            #[.Text (Rs.bytes url), .Integer (index * 16384), .Integer c.conn.last_insert_rowid, .Integer data.size] >>= fun _ =>
          c.conn.execute "INSERT INTO linked_chunks(chunk_id, prev, next) VALUES (?1, NULL, NULL)" #[.Integer c.conn.last_insert_rowid] >>= fun _ =>
          c.move_to_head c.conn.last_insert_rowid
      | none => c.conn.execute "INSERT INTO chunk_data(data) VALUES (?1)" #[ValueRef.Blob (t5_blob data)] >>= fun _ =>
          c.conn.execute "INSERT INTO chunks(url, offset, data_id, data_size) VALUES (?1, ?2, ?3, ?4)"
            #[.Text (Rs.bytes url), .Integer (index * 16384), .Integer c.conn.last_insert_rowid, .Integer data.size] >>= fun _ =>
          c.conn.execute "INSERT INTO linked_chunks(chunk_id, prev, next) VALUES (?1, NULL, NULL)" #[.Integer c.conn.last_insert_rowid] >>= fun _ =>
          c.move_to_head c.conn.last_insert_rowid : Except SqlError Unit) = .ok ()) ↔
      (match last with
        | some (id, place, old) => if old = "invalidated" ∨ full = true then T5Reused c url index data id place else T5Added c url index data
        | none => T5Added c url index data) := by
    intro last full
    cases last with
    | none => exact added
    | some v =>
      obtain ⟨a, b, u⟩ := v
      dsimp only
      rw [show INVALIDATED (α := α) = "invalidated" from rfl]
      split
      · exact reused a b
      · exact added
  have cap : ∀ n : ℤ, (if 0 ≤ n ∧ n ≤ (2 ^ 64 - 1) then Except.ok n else Except.error ()).toOption.getD (0 : ℤ) =
      if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 0 := by intro n; split <;> rfl
  constructor
  · rintro ⟨v, hv, h⟩
    have k := (t5_known c url index v).1 hv
    cases v with
    | some v =>
      obtain ⟨id, place⟩ := v
      left
      refine ⟨id, place, k, ?_⟩
      simp only [t5_then, bind_pure] at h
      exact h
    | none =>
      right
      refine ⟨k, ?_⟩
      dsimp only at h
      rw [t5_bind] at h
      obtain ⟨last, hl, h⟩ := h
      have l := (t5_last c last).1 hl
      rcases last with _ | ⟨p, q, u⟩
      · cases most with
        | none => exact ⟨none, false, l, by unfold T5Full; rw [ite_eq_right (by simp)], (rest none false).1 h⟩
        | some m =>
          dsimp only at h
          by_cases hm : m > 0
          · rw [ite_eq_left hm, t5_bind] at h
            obtain ⟨n, hn, h⟩ := h
            obtain ⟨row, r1, r2⟩ := (t5_query_row _ _ _ _ _).1 hn
            refine ⟨none, decide (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 0) * 16384)) ≥ m), l, ?_, (rest none (decide (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 0) * 16384)) ≥ m))).1 h⟩
            unfold T5Full
            rw [ite_eq_left (by simpa using hm)]
            refine ⟨row, n, r1, (t5_int _ _ _).1 r2, ?_⟩
            rfl
          · rw [ite_eq_right hm] at h
            exact ⟨none, false, l, by unfold T5Full; rw [ite_eq_right (by simpa using hm)], (rest none false).1 h⟩
      · cases most with
        | none => exact ⟨(some (p, q, u)), false, l, by unfold T5Full; rw [ite_eq_right (by simp)], (rest (some (p, q, u)) false).1 h⟩
        | some m =>
          dsimp only at h
          by_cases hm : m > 0
          · rw [ite_eq_left hm, t5_bind] at h
            obtain ⟨n, hn, h⟩ := h
            obtain ⟨row, r1, r2⟩ := (t5_query_row _ _ _ _ _).1 hn
            rw [cap] at h
            refine ⟨(some (p, q, u)), decide (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 0) * 16384)) ≥ m), l, ?_, (rest (some (p, q, u)) _).1 h⟩
            unfold T5Full
            rw [ite_eq_left (by simpa using hm)]
            refine ⟨row, n, r1, (t5_int _ _ _).1 r2, ?_⟩
            rfl
          · rw [ite_eq_right hm] at h
            exact ⟨(some (p, q, u)), false, l, by unfold T5Full; rw [ite_eq_right (by simpa using hm)], (rest (some (p, q, u)) false).1 h⟩
  · rintro (⟨id, place, k, h⟩ | ⟨k, last, full, l, f, h⟩)
    · refine ⟨_, (t5_known c url index _).2 k, ?_⟩
      simp only [t5_then, bind_pure]
      exact h
    · refine ⟨_, (t5_known c url index _).2 k, ?_⟩
      dsimp only
      rw [t5_bind]
      refine ⟨last, (t5_last c last).2 l, ?_⟩
      have h := (rest last full).2 h
      rcases last with _ | ⟨p, q, u⟩
      · unfold T5Full at f
        cases most with
        | none => rw [ite_eq_right (by simp)] at f; subst f; exact h
        | some m =>
          dsimp only
          by_cases hm : m > 0
          · rw [ite_eq_left (by simpa using hm)] at f
            obtain ⟨row, n, r1, r2, f⟩ := f
            rw [ite_eq_left hm, t5_bind]
            refine ⟨n, (t5_query_row _ _ _ _ _).2 ⟨row, r1, (t5_int _ _ _).2 r2⟩, ?_⟩
            subst f
            exact h
          · rw [ite_eq_right (by simpa using hm)] at f
            subst f
            rw [ite_eq_right hm]
            exact h
      · unfold T5Full at f
        cases most with
        | none => rw [ite_eq_right (by simp)] at f; subst f; exact h
        | some m =>
          dsimp only
          by_cases hm : m > 0
          · rw [ite_eq_left (by simpa using hm)] at f
            obtain ⟨row, n, r1, r2, f⟩ := f
            rw [ite_eq_left hm, t5_bind]
            refine ⟨n, (t5_query_row _ _ _ _ _).2 ⟨row, r1, (t5_int _ _ _).2 r2⟩, ?_⟩
            rw [cap]
            subst f
            exact h
          · rw [ite_eq_right (by simpa using hm)] at f
            subst f
            rw [ite_eq_right hm]
            exact h

private theorem t5_sequence {ε β : Type} (l : List (Except ε β)) (r : Array β) : Rs.sequence l.toArray = .ok r ↔ l = r.toList.map .ok := by
  have stuck : ∀ (l : List (Except ε β)) (e : ε), l.foldl (fun (acc : Except ε (Array β)) x => do let acc ← acc; let x ← x; return acc.push x)
      (.error e) = .error e := by
    intro l e
    induction l with
    | nil => rfl
    | cons x l ih => exact ih
  have go : ∀ (l : List (Except ε β)) (s r : Array β), l.foldl (fun (acc : Except ε (Array β)) x => do let acc ← acc; let x ← x; return acc.push x)
      (.ok s) = .ok r ↔ ∃ t : List β, l = t.map .ok ∧ r.toList = s.toList ++ t := by
    intro l
    induction l with
    | nil =>
      intro s r
      constructor
      · intro h; cases h; exact ⟨[], rfl, by simp⟩
      · rintro ⟨t, h, e⟩
        have : t = [] := by simpa using h.symm
        subst this
        exact congrArg _ (Array.toList_inj.1 (by simpa using e.symm))
    | cons x l ih =>
      intro s r
      rw [List.foldl_cons]
      cases x with
      | error e =>
        refine iff_of_false (fun h => ?_) (fun ⟨t, h, _⟩ => ?_)
        · have := (stuck l e).symm.trans h; cases this
        · cases t <;> simp at h
      | ok y =>
        refine (ih (s.push y) r).trans ⟨?_, ?_⟩
        · rintro ⟨t, rfl, e⟩; exact ⟨y :: t, rfl, by simp [e]⟩
        · rintro ⟨t, h, e⟩
          cases t with
          | nil => simp at h
          | cons z t =>
            simp only [List.map_cons, List.cons.injEq, Except.ok.injEq] at h
            obtain ⟨rfl, h⟩ := h
            exact ⟨t, h, by simp [e]⟩
  unfold Rs.sequence
  rw [List.foldl_toArray, go]
  constructor
  · rintro ⟨t, h, e⟩; rw [h]; simp at e; rw [e]
  · intro h; exact ⟨r.toList, h, by simp⟩

/-- New properties of an address. When the base has other ones, of another size, date or tag, every piece it has of this address goes last in the
list, one by one, and then belongs to no address any more, with no byte: none of them can be served for the new file. Then the properties are
replaced. It goes well exactly when all this is taken; with the same size, date and tag, or none before, only the properties are written. -/
theorem t5_replace_properties (c : DiskChunkCache α) (url : String) (p : FileProperties) :
    c.replace_properties url p = .ok () ↔
      (∀ old, c.properties url = some old → ¬ (old.size = p.size ∧ old.last_modified = p.last_modified ∧ old.etag = p.etag) →
        ∃ (rows : Array (Row α)) (ids : List ℤ), c.conn.ask "SELECT id FROM chunks WHERE url = ?1" #[.Text (Rs.bytes url)] = .ok rows ∧
          rows.toList.map (fun row => row.cells[0]?) = ids.map (fun id => some (.Integer id)) ∧ (∀ id ∈ ids, c.move_to_tail id = .ok ()) ∧
          T5Takes c "UPDATE chunks SET url = ?1, offset = -1, data_size = 0 WHERE url = ?2" #[.Text (Rs.bytes "invalidated"), .Text (Rs.bytes url)]) ∧
      c.set_properties url p = .ok () := by
  unfold DiskChunkCache.replace_properties
  cases h : c.properties url with
  | none => simp [except_bind_ok]
  | some old =>
    have d : ((decide (old.size ≠ p.size) || decide (old.last_modified ≠ p.last_modified)) || decide (old.etag ≠ p.etag)) = true ↔
        ¬ (old.size = p.size ∧ old.last_modified = p.last_modified ∧ old.etag = p.etag) := by
      simp; tauto
    dsimp only
    by_cases s : old.size = p.size ∧ old.last_modified = p.last_modified ∧ old.etag = p.etag
    · rw [ite_eq_right (fun k => (d.1 k) s)]
      constructor
      · intro k; exact ⟨fun o ho no => by cases ho; exact absurd s no, k⟩
      · intro k; exact k.2
    · rw [ite_eq_left (d.2 s)]
      have ids : ∀ (rows : Array (Row α)) (r : Array ℤ), Rs.sequence (rows.map fun row => row.get_int 0) = .ok r ↔
          rows.toList.map (fun row => row.cells[0]?) = r.toList.map (fun id => some (.Integer id)) := by
        intro rows r
        rw [show rows.map (fun row => row.get_int 0) = (rows.toList.map fun row => row.get_int 0).toArray from Array.toList_inj.1 (by simp), t5_sequence]
        generalize rows.toList = l
        generalize r.toList = t
        induction l generalizing t with
        | nil => cases t <;> simp
        | cons a l ih =>
          cases t with
          | nil => simp
          | cons b t =>
            simp only [List.map_cons, List.cons.injEq, ih t, t5_int]
            rfl
      have moved : ∀ r : Array ℤ, (∃ u, forIn r PUnit.unit (fun id' (_ : PUnit.{1}) => (do
            let _ ← c.move_to_tail id'
            pure (ForInStep.yield PUnit.unit) : Except SqlError (ForInStep PUnit.{1}))) = .ok u) ↔ ∀ id ∈ r.toList, c.move_to_tail id = .ok () := by
        intro r
        rw [← Array.forIn_toList]
        have one := t5_loop r.toList (fun id' (_ : PUnit.{1}) => (do
            let _ ← c.move_to_tail id'
            pure (ForInStep.yield PUnit.unit) : Except SqlError (ForInStep PUnit.{1}))) (by
              intro b q h
              obtain ⟨_, _, e⟩ := (t5_bind _ _ _).1 h
              exact (Except.ok.inj e).symm)
        refine Iff.trans ⟨fun ⟨u, h⟩ => h, fun h => ⟨_, h⟩⟩ (one.trans (forall_congr' fun b => imp_congr_right fun _ => ?_))
        rw [t5_bind]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
      constructor
      · intro k
        simp only [Connection.prepare, except_bind_ok, bind_assoc] at k
        obtain ⟨rows', k1, k⟩ := (t5_bind _ _ _).1 k
        obtain ⟨rows, k0, e⟩ := (t5_bind _ _ _).1 k1
        cases e
        obtain ⟨r, k2, k⟩ := (t5_bind _ _ _).1 k
        obtain ⟨u, k3, k⟩ := (t5_bind _ _ _).1 k
        have k := (t5_then _ _ _ _ _).1 k
        exact ⟨fun _ _ _ => ⟨rows, r.toList, k0, (ids rows r).1 k2, (moved r).1 ⟨u, k3⟩, k.1⟩, k.2⟩
      · rintro ⟨k, k'⟩
        obtain ⟨rows, l, k0, k2, k3, k4⟩ := k old rfl s
        simp only [Connection.prepare, except_bind_ok, bind_assoc]
        refine (t5_bind _ _ _).2 ⟨_, (t5_bind _ _ _).2 ⟨rows, k0, rfl⟩, ?_⟩
        refine (t5_bind _ _ _).2 ⟨l.toArray, (ids rows l.toArray).2 (by simpa using k2), ?_⟩
        obtain ⟨u, k3⟩ := (moved l.toArray).2 (by simpa using k3)
        refine (t5_bind _ _ _).2 ⟨u, k3, ?_⟩
        exact (t5_then _ _ _ _ _).2 ⟨k4, k'⟩

end ProjModel.T5Pieces
