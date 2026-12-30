import ProjProofs.LemmasC
import ProjModel.Gen.network_cache.s01

/-! # `cache.db`: what is asked of the database and what is made of its answers, for every database -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.T5Cache

open ProjModel LotC Gen.network_cache Gen.outside

variable {α : Type} [Num α]

/-! ## Rows and answers -/

/-- The database accepts this statement with these values. -/
def T5Takes (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) : Prop := ∃ rows, c.conn.ask sql values = .ok rows

/-- The first row the database gives to this question. -/
def T5Row (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) (row : Row α) : Prop :=
  ∃ rows, c.conn.ask sql values = .ok rows ∧ rows[0]? = some row

/-- A cell that holds a number, or is empty. -/
def T5Num (cell : Option (ValueRef α)) (v : Option ℤ) : Prop :=
  (cell = some .Null ∧ v = none) ∨ ∃ n, cell = some (.Integer n) ∧ v = some n

/-- A cell that holds a text; an empty one gives the empty text. -/
def T5Text (cell : Option (ValueRef α)) (s : String) : Prop :=
  (cell = some .Null ∧ s = "") ∨ ∃ b, cell = some (.Text b) ∧ s = Rs.fromUtf8Lossy b

def t5_value (v : Option ℤ) : ValueRef α := match v with | some n => .Integer n | none => .Null

section answers
variable {T U ε : Type}

theorem t5_bind (x : Except ε T) (k : T → Except ε U) (r : U) : (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => simp [except_bind_error]
  | ok a => simp [except_bind_ok]

theorem t5_pure (a b : T) : ((pure a : Except ε T) = .ok b) ↔ a = b := by simp [except_pure]

theorem t5_map (x : Except ε T) (f : T → U) (r : U) : x.map f = .ok r ↔ ∃ a, x = .ok a ∧ f a = r := by
  cases x <;> simp [Except.map]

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

theorem t5_int_opt (row : Row α) (i : ℤ) (v : Option ℤ) : row.get_int_opt i = .ok v ↔ T5Num row.cells[i.toNat]? v := by
  unfold Row.get_int_opt T5Num
  rw [t5_bind]
  constructor
  · rintro ⟨a, h1, h2⟩
    rw [t5_ref] at h1
    cases a <;> simp [except_pure, except_throw] at h2
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr ⟨_, h1, h2.symm⟩
  · rintro (⟨h, rfl⟩ | ⟨n, h, rfl⟩)
    · exact ⟨_, (t5_ref row i _).2 h, rfl⟩
    · exact ⟨_, (t5_ref row i _).2 h, rfl⟩

theorem t5_text_opt (row : Row α) (i : ℤ) (s : String) :
    (∃ v, row.get_text_opt i = .ok v ∧ v.getD default = s) ↔ T5Text row.cells[i.toNat]? s := by
  unfold Row.get_text_opt T5Text
  constructor
  · rintro ⟨v, h, e⟩
    obtain ⟨a, h1, h2⟩ := (t5_bind _ _ _).1 h
    rw [t5_ref] at h1
    cases a <;> simp [except_pure, except_throw] at h2
    · subst h2; exact Or.inl ⟨h1, e.symm⟩
    · subst h2; exact Or.inr ⟨_, h1, e.symm⟩
  · rintro (⟨h, rfl⟩ | ⟨b, h, rfl⟩)
    · exact ⟨none, (t5_bind _ _ _).2 ⟨_, (t5_ref row i _).2 h, rfl⟩, rfl⟩
    · exact ⟨some _, (t5_bind _ _ _).2 ⟨_, (t5_ref row i _).2 h, rfl⟩, rfl⟩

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

theorem t5_batch (c : DiskChunkCache α) (sql : String) : c.conn.execute_batch sql = .ok () ↔ T5Takes c sql #[] := by
  unfold Connection.execute_batch
  rw [t5_bind, ← t5_execute]
  constructor
  · rintro ⟨a, h, _⟩; exact ⟨a, h⟩
  · rintro ⟨a, h⟩; exact ⟨a, h, rfl⟩

/-- A statement, then the rest: it goes well when the statement is taken and the rest goes well. -/
theorem t5_then {T : Type} (c : DiskChunkCache α) (sql : String) (values : Array (ValueRef α)) (k : Except SqlError T) (r : T) :
    ((c.conn.execute sql values >>= fun _ => k) = .ok r) ↔ T5Takes c sql values ∧ k = .ok r := by
  rw [t5_bind, ← t5_execute]
  constructor
  · rintro ⟨a, h, k⟩; exact ⟨⟨a, h⟩, k⟩
  · rintro ⟨⟨a, h⟩, k⟩; exact ⟨a, h, k⟩

/-! ## The properties of a file -/

/-- A row read as the properties of a file: exactly when its first two cells are numbers and the next two are texts or empty. A size below zero
reads as zero, an empty text as no text. -/
theorem t5_properties_of (row : Row α) (p : FileProperties) :
    properties_of row = .ok p ↔ ∃ n, row.cells[0]? = some (.Integer p.last_checked) ∧ row.cells[1]? = some (.Integer n) ∧
      p.size = (if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 0) ∧ T5Text row.cells[2]? p.last_modified ∧ T5Text row.cells[3]? p.etag := by
  have size : ∀ n : ℤ, (if 0 ≤ n ∧ n ≤ (2 ^ 64 - 1) then Except.ok n else Except.error ()).toOption.getD (0 : ℤ) =
      if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 0 := by intro n; split <;> rfl
  unfold properties_of
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := (t5_bind _ _ _).1 h
    obtain ⟨n, hn, h⟩ := (t5_bind _ _ _).1 h
    obtain ⟨m, hm, h⟩ := (t5_bind _ _ _).1 h
    obtain ⟨e, he, h⟩ := (t5_bind _ _ _).1 h
    have h := Except.ok.inj h
    subst h
    exact ⟨n, (t5_int row 0 a).1 ha, (t5_int row 1 n).1 hn, size n, (t5_text_opt row 2 _).1 ⟨m, hm, rfl⟩, (t5_text_opt row 3 _).1 ⟨e, he, rfl⟩⟩
  · rintro ⟨n, h0, h1, h2, h3, h4⟩
    obtain ⟨m, hm, em⟩ := (t5_text_opt row 2 _).2 h3
    obtain ⟨e, he, ee⟩ := (t5_text_opt row 3 _).2 h4
    refine (t5_bind _ _ _).2 ⟨_, (t5_int row 0 _).2 h0, (t5_bind _ _ _).2 ⟨_, (t5_int row 1 _).2 h1, (t5_bind _ _ _).2 ⟨m, hm,
      (t5_bind _ _ _).2 ⟨e, he, ?_⟩⟩⟩⟩
    refine congrArg Except.ok ?_
    obtain ⟨s, l, d, t⟩ := p
    simp only at h2 em ee ⊢
    subst em ee
    rw [size n, ← h2]

/-- The properties the base has of an address, those of its pieces and those of a whole download: exactly what its first row for this address
reads as; none when the base refuses, has no row, or has one that does not read. -/
theorem t5_properties (c : DiskChunkCache α) (url : String) (p : FileProperties) :
    (c.properties url = some p ↔ ∃ row, T5Row c "SELECT lastChecked, fileSize, lastModified, etag FROM properties WHERE url = ?1"
      #[.Text (Rs.bytes url)] row ∧ properties_of row = .ok p) ∧
    (c.download_properties url = some p ↔ ∃ row, T5Row c
      "SELECT lastChecked, fileSize, lastModified, etag FROM downloaded_file_properties WHERE url = ?1"
      #[.Text (Rs.bytes url)] row ∧ properties_of row = .ok p) := by
  constructor
  · unfold DiskChunkCache.properties; rw [t5_optional, t5_query_row]
  · unfold DiskChunkCache.download_properties; rw [t5_optional, t5_query_row]

private theorem t5_cap (n : ℤ) (h : 0 ≤ n) :
    (if (-(2 ^ 63)) ≤ n ∧ n ≤ (2 ^ 63 - 1) then Except.ok n else Except.error ()).toOption.getD ((2 ^ 63 - 1) : ℤ) = min n (2 ^ 63 - 1) := by
  split
  · rename_i h; exact (min_eq_left h.2).symm
  · rename_i h'; rw [min_eq_right (by omega)]; rfl

/-- The row that properties make when they are written. -/
def t5_row (url : String) (p : FileProperties) : Array (ValueRef α) :=
  #[.Text (Rs.bytes url), .Integer p.last_checked, .Integer (min p.size (2 ^ 63 - 1)), .Text (Rs.bytes p.last_modified), .Text (Rs.bytes p.etag)]

/-- Writing the properties of an address, of its pieces or of its whole download, is one statement, which replaces what the base had of this very
address, with these values; it goes well exactly when the base takes it. A size that a signed number of 64 bits cannot hold is written as the
biggest one. -/
theorem t5_set_properties (c : DiskChunkCache α) (url : String) (p : FileProperties) (h : 0 ≤ p.size) :
    (c.set_properties url p = .ok () ↔ T5Takes c "INSERT INTO properties (url, lastChecked, fileSize, lastModified, etag) VALUES (?1, ?2, ?3, ?4, ?5) ON CONFLICT(url) DO UPDATE SET lastChecked = excluded.lastChecked, fileSize = excluded.fileSize, lastModified = excluded.lastModified, etag = excluded.etag" (t5_row url p)) ∧
    (c.set_download_properties url p = .ok () ↔ T5Takes c "INSERT INTO downloaded_file_properties (url, lastChecked, fileSize, lastModified, etag) VALUES (?1, ?2, ?3, ?4, ?5) ON CONFLICT(url) DO UPDATE SET lastChecked = excluded.lastChecked, fileSize = excluded.fileSize, lastModified = excluded.lastModified, etag = excluded.etag" (t5_row url p)) := by
  constructor
  · unfold DiskChunkCache.set_properties
    dsimp only
    rw [t5_cap _ h, t5_then]
    exact and_iff_left rfl
  · unfold DiskChunkCache.set_download_properties
    dsimp only
    rw [t5_cap _ h, t5_then]
    exact and_iff_left rfl

private theorem t5_lossy (s : String) : Rs.fromUtf8Lossy (Rs.bytes s) = s := by
  have h : Rs.utf8 (Rs.bytes s) = s.toByteArray := by
    apply ByteArray.ext
    unfold Rs.utf8 Rs.bytes
    apply Array.toList_inj.mp
    simp [Function.comp_def]
  unfold Rs.fromUtf8Lossy String.fromUTF8?
  rw [h, dite_eq_left s.isValidUTF8]
  rfl

/-- What is written of a file is what is read of it: the row that the properties make reads back as the same properties, for every date and tag and
every size a signed number of 64 bits holds. -/
theorem t5_round_trip (url : String) (p : FileProperties) (h : 0 ≤ p.size) (h' : p.size < 2 ^ 63) :
    properties_of (α := α) ⟨(t5_row url p).extract 1 5⟩ = .ok p := by
  refine (t5_properties_of _ p).2 ⟨p.size, rfl, ?_, ?_, Or.inr ⟨_, rfl, (t5_lossy _).symm⟩, Or.inr ⟨_, rfl, (t5_lossy _).symm⟩⟩
  · change some (ValueRef.Integer (min p.size (2 ^ 63 - 1))) = _
    rw [min_eq_left (by omega)]
  · rw [ite_eq_left (by omega)]

/-- One statement each, on this address only: a file made too old, the time of the last check of a download. -/
theorem t5_small_writes (c : DiskChunkCache α) (url : String) (checked : ℤ) :
    (c.expire url = .ok () ↔ T5Takes c "UPDATE properties SET lastChecked = 0 WHERE url = ?1" #[.Text (Rs.bytes url)]) ∧
    (c.set_download_last_checked url checked = .ok () ↔ T5Takes c
      "UPDATE downloaded_file_properties SET lastChecked = ?1 WHERE url = ?2" #[.Integer checked, .Text (Rs.bytes url)]) := by
  refine ⟨?_, ?_⟩
  · unfold DiskChunkCache.expire
    rw [t5_then]; exact and_iff_left rfl
  · unfold DiskChunkCache.set_download_last_checked
    rw [t5_then]; exact and_iff_left rfl

/-- The record of a download is forgotten for good, exactly when the base takes the removal of this address, the mode that keeps the lock, and the
end of the change with the start of the next. A refusal of the removal ends there. -/
theorem t5_forget_download (c : DiskChunkCache α) (url : String) :
    c.forget_download url = .ok () ↔ T5Takes c "DELETE FROM downloaded_file_properties WHERE url = ?1" #[.Text (Rs.bytes url)] ∧
      T5Takes c "locking_mode" #[] ∧ T5Takes c "COMMIT; BEGIN EXCLUSIVE" #[] := by
  unfold DiskChunkCache.forget_download Connection.pragma_update
  rw [t5_then, bind_assoc, t5_then]
  simp only [t5_batch, except_pure, except_bind_ok]

/-! ## A change made whole -/

/-- A change made whole goes well exactly when the start is taken, the change goes well, and its end is taken; it then gives what the change
gives. When the change fails, the base is asked to undo it, and the failure is the one of the change, or of the undoing. -/
theorem t5_whole {T : Type} [Inhabited T] (c : DiskChunkCache α) (body : Unit → Except SqlError T) :
    (∀ v, c.whole body = .ok v ↔ T5Takes c "SAVEPOINT whole" #[] ∧ body () = .ok v ∧ T5Takes c "RELEASE whole" #[]) ∧
    (∀ e, T5Takes c "SAVEPOINT whole" #[] → body () = .error e → c.whole body =
      (c.conn.execute_batch "ROLLBACK TO whole; RELEASE whole" >>= fun _ => .error e)) := by
  constructor
  · intro v
    unfold DiskChunkCache.whole
    rw [t5_bind]
    cases hb : body () with
    | ok w =>
      simp only [t5_bind, ← t5_batch]
      constructor
      · rintro ⟨_, h1, _, h2, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨_, h1, _, h2, h3⟩
    | error e =>
      simp only [t5_bind]
      constructor
      · rintro ⟨_, h1, _, h2, h3⟩; cases h3
      · rintro ⟨h1, h3, h2⟩; cases h3
  · intro e h hb
    unfold DiskChunkCache.whole
    rw [(t5_batch c _).2 h, except_bind_ok, hb]
    rfl

/-! ## The small decisions -/

/-- The wait before a new try of the lock: 5 ms for the first ten, 10 ms for the next ten, 100 ms after; never shorter for a later try. -/
theorem t5_retry_delay (n m : ℤ) :
    (retry_delay (α := α) n = 5 ↔ n < 10) ∧ (retry_delay (α := α) n = 10 ↔ 10 ≤ n ∧ n < 20) ∧ (retry_delay (α := α) n = 100 ↔ 20 ≤ n) ∧
      (n ≤ m → retry_delay (α := α) n ≤ retry_delay (α := α) m) := by
  unfold retry_delay
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega

/-- The base is busy exactly when SQLite says that another holds its lock; no other failure is tried again. -/
theorem t5_is_busy (e : SqlError) : is_busy (α := α) e = true ↔ ∃ text, e = .SqliteFailure ⟨.DatabaseBusy⟩ text := by
  unfold is_busy
  cases e with
  | SqliteFailure code text =>
    obtain ⟨k⟩ := code
    cases k <;> simp
  | _ => simp

/-- The base and its three companion files are removed, in this order. It goes well exactly when each one is removed or was not there. -/
theorem t5_clear (path : String) :
    clear (α := α) path = .ok () ↔ ∀ s ∈ ["", "-journal", "-wal", "-shm"], Gen.outside.remove_file (α := α) (path ++ s) = .ok () ∨
      ∃ text, Gen.outside.remove_file (α := α) (path ++ s) = .error ⟨.NotFound, text⟩ := by
  unfold clear
  rw [t5_bind]
  have one : ∀ (f : String → PUnit.{1} → Except IoError (ForInStep PUnit.{1})),
      (∃ a, forIn #["", "-journal", "-wal", "-shm"] PUnit.unit f = .ok a ∧ (pure () : Except IoError Unit) = .ok ()) ↔
        forIn ["", "-journal", "-wal", "-shm"] PUnit.unit f = .ok ⟨⟩ := by
    intro f
    constructor
    · rintro ⟨a, h, _⟩; exact (by simpa using h)
    · intro h; exact ⟨⟨⟩, by simpa using h, rfl⟩
  rw [one, t5_loop]
  · refine forall_congr' fun s => imp_congr_right fun _ => ?_
    dsimp only
    cases h : Gen.outside.remove_file (α := α) (path ++ s) with
    | ok u => simp [except_pure]
    | error e =>
      obtain ⟨k, t⟩ := e
      dsimp only
      by_cases hk : k = .NotFound
      · subst hk
        have : IoError.kind (α := α) ⟨.NotFound, t⟩ = .NotFound := rfl
        rw [ite_eq_left this]
        simp [except_pure]
      · have : ¬ IoError.kind (α := α) ⟨k, t⟩ = .NotFound := hk
        rw [ite_eq_right this]
        simp [except_throw, hk]
  · intro s r h
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; done) | exact (Except.ok.inj h).symm


/-! ## The list of the pieces, from the last used to the first -/

/-- The link of a piece, with the ones before and after it, as the base has them. -/
def T5Link (c : DiskChunkCache α) (chunk link : ℤ) (prev next : Option ℤ) : Prop :=
  ∃ row, T5Row c "SELECT id, prev, next FROM linked_chunks WHERE chunk_id = ?1" #[.Integer chunk] row ∧
    row.cells[0]? = some (.Integer link) ∧ T5Num row.cells[1]? prev ∧ T5Num row.cells[2]? next

/-- The two ends of the list, as the base has them. -/
def T5Ends (c : DiskChunkCache α) (head tail : Option ℤ) : Prop :=
  ∃ row, T5Row c "SELECT head, tail FROM linked_chunks_head_tail" #[] row ∧ T5Num row.cells[0]? head ∧ T5Num row.cells[1]? tail

/-- The statements that put a link first. -/
def t5_to_head (link : ℤ) (prev next head tail : Option ℤ) : List (String × Array (ValueRef α)) :=
  (match prev with | some p => [("UPDATE linked_chunks SET next = ?1 WHERE id = ?2", #[t5_value next, .Integer p])] | none => []) ++
  (match next with | some n => [("UPDATE linked_chunks SET prev = ?1 WHERE id = ?2", #[t5_value prev, .Integer n])] | none => []) ++
  [("UPDATE linked_chunks SET prev = NULL, next = ?1 WHERE id = ?2", #[t5_value head, .Integer link])] ++
  (match head with | some h => [("UPDATE linked_chunks SET prev = ?1 WHERE id = ?2", #[.Integer link, .Integer h])] | none => []) ++
  [("UPDATE linked_chunks_head_tail SET head = ?1, tail = ?2",
    #[.Integer link, t5_value ((if tail = some link then prev else tail).or (some link))])]

/-- The statements that put a link last. -/
def t5_to_tail (link : ℤ) (prev next head tail : Option ℤ) : List (String × Array (ValueRef α)) :=
  (match prev with | some p => [("UPDATE linked_chunks SET next = ?1 WHERE id = ?2", #[t5_value next, .Integer p])] | none => []) ++
  (match next with | some n => [("UPDATE linked_chunks SET prev = ?1 WHERE id = ?2", #[t5_value prev, .Integer n])] | none => []) ++
  (match tail with | some t => [("UPDATE linked_chunks SET next = ?1 WHERE id = ?2", #[.Integer link, .Integer t])] | none => []) ++
  [("UPDATE linked_chunks SET prev = ?1, next = NULL WHERE id = ?2", #[t5_value tail, .Integer link])] ++
  [("UPDATE linked_chunks_head_tail SET head = ?1, tail = ?2", #[t5_value (if head = some link then next else head), .Integer link])]

private theorem t5_link_read (row : Row α) (v : ℤ × Option ℤ × Option ℤ) :
    ((row.get_int 0 >>= fun a => row.get_int_opt 1 >>= fun b => row.get_int_opt 2 >>= fun d => pure (a, b, d) : Except SqlError _) = .ok v) ↔
      row.cells[0]? = some (.Integer v.1) ∧ T5Num row.cells[1]? v.2.1 ∧ T5Num row.cells[2]? v.2.2 := by
  obtain ⟨x, y, z⟩ := v
  simp only [t5_bind, t5_int, t5_int_opt, t5_pure, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, b, h2, d, h3, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨x, h1, y, h2, z, h3, rfl, rfl, rfl⟩

private theorem t5_ends_read (row : Row α) (v : Option ℤ × Option ℤ) :
    ((row.get_int_opt 0 >>= fun a => row.get_int_opt 1 >>= fun b => pure (a, b) : Except SqlError _) = .ok v) ↔
      T5Num row.cells[0]? v.1 ∧ T5Num row.cells[1]? v.2 := by
  obtain ⟨x, y⟩ := v
  simp only [t5_bind, t5_int_opt, t5_pure, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, b, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨x, h1, y, h2, rfl, rfl⟩

/-- A piece used becomes the first of the list. It goes well exactly when the base has its link and the two ends, and either it is the first
already, and nothing is written, or the base takes these statements, no other. -/
theorem t5_move_to_head (c : DiskChunkCache α) (chunk : ℤ) :
    c.move_to_head chunk = .ok () ↔ ∃ link prev next head tail, T5Link c chunk link prev next ∧ T5Ends c head tail ∧
      (head = some link ∨ ∀ w ∈ t5_to_head (α := α) link prev next head tail, T5Takes c w.1 w.2) := by
  unfold DiskChunkCache.move_to_head T5Link T5Ends
  rw [t5_bind]
  simp only [t5_query_row, t5_link_read]
  constructor
  · rintro ⟨⟨link, prev, next⟩, ⟨r1, q1, l1⟩, h⟩
    dsimp only at h
    rw [t5_bind] at h
    obtain ⟨⟨head, tail⟩, h2, h⟩ := h
    obtain ⟨r2, q2, l2⟩ := (t5_query_row _ _ _ _ _).1 h2
    refine ⟨link, prev, next, head, tail, ⟨r1, q1, l1⟩, ⟨r2, q2, (t5_ends_read _ _).1 l2⟩, ?_⟩
    dsimp only at h
    by_cases e : head = some link
    · exact Or.inl e
    · right
      rw [ite_eq_right e] at h
      clear h2 l2 q1 q2 l1
      unfold t5_to_head t5_value
      cases prev <;> cases next <;> cases head <;> simp_all [t5_then, except_pure, -bind_pure_comp]
  · rintro ⟨link, prev, next, head, tail, ⟨r1, q1, l1⟩, ⟨r2, q2, l2⟩, h⟩
    refine ⟨(link, prev, next), ⟨r1, q1, l1⟩, ?_⟩
    dsimp only
    rw [t5_bind]
    refine ⟨(head, tail), (t5_query_row _ _ _ _ _).2 ⟨r2, q2, (t5_ends_read _ _).2 l2⟩, ?_⟩
    dsimp only
    by_cases e : head = some link
    · rw [ite_eq_left e]; rfl
    · rw [ite_eq_right e]
      replace h := h.resolve_left e
      clear l2 q1 q2 l1
      unfold t5_to_head t5_value at h
      cases prev <;> cases next <;> cases head <;> simp_all [t5_then, except_pure, -bind_pure_comp]

/-- A piece that is worth nothing any more becomes the last of the list, the first to be used again. It goes well exactly when the base has its link
and the two ends, and either it is the last already, or the base takes these statements, no other. -/
theorem t5_move_to_tail (c : DiskChunkCache α) (chunk : ℤ) :
    c.move_to_tail chunk = .ok () ↔ ∃ link prev next head tail, T5Link c chunk link prev next ∧ T5Ends c head tail ∧
      (tail = some link ∨ ∀ w ∈ t5_to_tail (α := α) link prev next head tail, T5Takes c w.1 w.2) := by
  unfold DiskChunkCache.move_to_tail T5Link T5Ends
  rw [t5_bind]
  simp only [t5_query_row, t5_link_read]
  constructor
  · rintro ⟨⟨link, prev, next⟩, ⟨r1, q1, l1⟩, h⟩
    dsimp only at h
    rw [t5_bind] at h
    obtain ⟨⟨head, tail⟩, h2, h⟩ := h
    obtain ⟨r2, q2, l2⟩ := (t5_query_row _ _ _ _ _).1 h2
    refine ⟨link, prev, next, head, tail, ⟨r1, q1, l1⟩, ⟨r2, q2, (t5_ends_read _ _).1 l2⟩, ?_⟩
    dsimp only at h
    by_cases e : tail = some link
    · exact Or.inl e
    · right
      rw [ite_eq_right e] at h
      clear h2 l2 q1 q2 l1
      unfold t5_to_tail t5_value
      generalize (if head = some link then next else head) = q at h ⊢
      cases q <;> cases prev <;> cases next <;> cases tail <;> simp_all [t5_then, except_pure, -bind_pure_comp]
  · rintro ⟨link, prev, next, head, tail, ⟨r1, q1, l1⟩, ⟨r2, q2, l2⟩, h⟩
    refine ⟨(link, prev, next), ⟨r1, q1, l1⟩, ?_⟩
    dsimp only
    rw [t5_bind]
    refine ⟨(head, tail), (t5_query_row _ _ _ _ _).2 ⟨r2, q2, (t5_ends_read _ _).2 l2⟩, ?_⟩
    dsimp only
    by_cases e : tail = some link
    · rw [ite_eq_left e]; rfl
    · rw [ite_eq_right e]
      replace h := h.resolve_left e
      clear l2 q1 q2 l1
      unfold t5_to_tail t5_value at h
      generalize (if head = some link then next else head) = q at h ⊢
      cases q <;> cases prev <;> cases next <;> cases tail <;> simp_all [t5_then, except_pure, -bind_pure_comp]

/-! ## What these statements make of the list -/

/-- The tables of the links, and of the two ends. -/
structure T5Table where
  prev : ℤ → Option ℤ
  next : ℤ → Option ℤ
  head : Option ℤ
  tail : Option ℤ

def t5_cell (v : Option (ValueRef α)) : Option ℤ := match v with | some (.Integer n) => some n | _ => none

/-- What SQLite makes of the tables with one of the statements on the links. -/
def t5_run (t : T5Table) (w : String × Array (ValueRef α)) : T5Table :=
  let one := t5_cell w.2[0]?
  let id := (t5_cell w.2[1]?).getD 0
  if w.1 = "UPDATE linked_chunks SET next = ?1 WHERE id = ?2" then { t with next := Function.update t.next id one }
  else if w.1 = "UPDATE linked_chunks SET prev = ?1 WHERE id = ?2" then { t with prev := Function.update t.prev id one }
  else if w.1 = "UPDATE linked_chunks SET prev = NULL, next = ?1 WHERE id = ?2" then
    { t with prev := Function.update t.prev id none, next := Function.update t.next id one }
  else if w.1 = "UPDATE linked_chunks SET prev = ?1, next = NULL WHERE id = ?2" then
    { t with prev := Function.update t.prev id one, next := Function.update t.next id none }
  else if w.1 = "UPDATE linked_chunks_head_tail SET head = ?1, tail = ?2" then { t with head := one, tail := t5_cell w.2[1]? }
  else t

/-- A stretch of the list, between what comes before and what comes after. -/
def T5Seg (prev next : ℤ → Option ℤ) : Option ℤ → List ℤ → Option ℤ → Prop
  | _, [], _ => True
  | p, x :: l, n => prev x = p ∧ next x = l.head?.or n ∧ T5Seg prev next (some x) l n

/-- The tables are this list, from its head to its tail, in both directions. -/
def T5Holds (t : T5Table) (l : List ℤ) : Prop := T5Seg t.prev t.next none l none ∧ t.head = l.head? ∧ t.tail = l.getLast?

section segments
variable {pr nx : ℤ → Option ℤ}

private theorem t5_seg_prev (x : ℤ) (v : Option ℤ) : ∀ (l : List ℤ) (p n : Option ℤ), x ∉ l → T5Seg pr nx p l n →
    T5Seg (Function.update pr x v) nx p l n := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons a l ih =>
    intro p n h s
    have ha : a ≠ x := fun e => h (by simp [e])
    exact ⟨by rw [Function.update_of_ne ha]; exact s.1, s.2.1, ih _ _ (fun k => h (by simp [k])) s.2.2⟩

private theorem t5_seg_next (x : ℤ) (v : Option ℤ) : ∀ (l : List ℤ) (p n : Option ℤ), x ∉ l → T5Seg pr nx p l n →
    T5Seg pr (Function.update nx x v) p l n := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons a l ih =>
    intro p n h s
    have ha : a ≠ x := fun e => h (by simp [e])
    exact ⟨s.1, by rw [Function.update_of_ne ha]; exact s.2.1, ih _ _ (fun k => h (by simp [k])) s.2.2⟩

private theorem t5_seg_front (a : ℤ) (l : List ℤ) (p p' n : Option ℤ) (h : a ∉ l) (s : T5Seg pr nx p (a :: l) n) :
    T5Seg (Function.update pr a p') nx p' (a :: l) n :=
  ⟨by simp, s.2.1, t5_seg_prev a p' l _ _ h s.2.2⟩

private theorem t5_seg_back (q : ℤ) (n n' : Option ℤ) : ∀ (l : List ℤ) (p : Option ℤ), q ∉ l → T5Seg pr nx p (l ++ [q]) n →
    T5Seg pr (Function.update nx q n') p (l ++ [q]) n' := by
  intro l
  induction l with
  | nil => intro p _ s; exact ⟨s.1, by simp, trivial⟩
  | cons a l ih =>
    intro p h s
    have ha : a ≠ q := fun e => h (by simp [e])
    refine ⟨s.1, ?_, ih _ (fun k => h (by simp [k])) s.2.2⟩
    rw [Function.update_of_ne ha, s.2.1]
    cases l <;> simp

private theorem t5_seg_append (b : List ℤ) (n : Option ℤ) : ∀ (a : List ℤ) (p : Option ℤ), T5Seg pr nx p (a ++ b) n ↔
    T5Seg pr nx p a (b.head?.or n) ∧ T5Seg pr nx (a.getLast?.or p) b n := by
  intro a
  induction a with
  | nil => intro p; simp [T5Seg]
  | cons x a ih =>
    intro p
    rw [List.cons_append]
    simp only [T5Seg, ih]
    have e1 : (a ++ b).head?.or n = a.head?.or (b.head?.or n) := by cases a <;> simp
    have e2 : a.getLast?.or (some x) = (x :: a).getLast?.or p := by
      rcases List.eq_nil_or_concat a with rfl | ⟨l, q, rfl⟩
      · simp
      · simp [List.getLast?_cons]
    rw [e1, e2]
    tauto
end segments

/-- The statements of a piece just used put it first and leave the others in their order, from the head to the tail and back, for every list
without a link twice: whether the piece was in the list, not first, or is a new one with no neighbour. -/
theorem t5_head_list (t : T5Table) (a b : List ℤ) (x : ℤ) :
    ((a ++ x :: b).Nodup → a ≠ [] → T5Holds t (a ++ x :: b) →
      T5Holds ((t5_to_head (α := α) x (t.prev x) (t.next x) t.head t.tail).foldl t5_run t) (x :: (a ++ b))) ∧
    (x ∉ a → a.Nodup → T5Holds t a → T5Holds ((t5_to_head (α := α) x none none t.head t.tail).foldl t5_run t) (x :: a)) := by
  constructor
  · intro nd na ⟨s, hd, tl⟩
    obtain ⟨h, a', rfl⟩ := List.exists_cons_of_ne_nil na
    obtain ⟨a'', q, e⟩ := List.eq_nil_or_concat (h :: a') |>.resolve_left na
    rw [List.concat_eq_append] at e
    rw [t5_seg_append] at s
    obtain ⟨sa, sx, sn, sb⟩ := s
    have lq : (h :: a').getLast? = some q := by rw [e]; simp
    have nda : (h :: a').Nodup := nd.sublist (List.sublist_append_left _ _)
    have xa : x ∉ h :: a' := fun k => by simp only [List.nodup_append] at nd; exact nd.2.2 x k x (by simp) rfl
    have xb : x ∉ b := by simp only [List.nodup_append, List.nodup_cons] at nd; exact nd.2.1.1
    have ab : ∀ y ∈ h :: a', y ∉ b := fun y k k' => by simp only [List.nodup_append] at nd; exact nd.2.2 y k y (by simp [k']) rfl
    have hx : x ≠ h := fun k => xa (by simp [k])
    have ha : h ∉ a' := by simp only [List.nodup_cons] at nda; exact nda.1
    have qa : q ∈ h :: a' := by rw [e]; simp
    have qa' : q ∉ a'' := by rw [e] at nda; simp only [List.nodup_append] at nda; exact fun k => nda.2.2 q k q (by simp) rfl
    rw [lq] at sx
    simp only [Option.some_or, Option.or_none, List.head?_cons] at sa sx sn hd
    rw [sx, sn, hd]
    rw [e] at sa
    cases b with
    | nil =>
      have tx : t.tail = some x := by rw [tl]; exact List.getLast?_concat ..
      simp only [t5_to_head, t5_value, List.head?_nil, List.nil_append, List.append_nil, List.cons_append, List.foldl_cons, List.foldl_nil, tx]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [t5_run, t5_cell, hx]
      · simp [t5_run, t5_cell, hx]
      · have r := t5_seg_next x (some h) _ _ _ (by rw [← e]; exact xa) (t5_seg_back q _ none a'' none qa' sa)
        have r := t5_seg_prev x none _ _ _ (by rw [← e]; exact xa) r
        rw [← e] at r
        have r := t5_seg_front h a' _ (some x) _ ha r
        simpa [t5_run, t5_cell] using r
      · simp [t5_run, t5_cell]
      · simp [t5_run, t5_cell, List.getLast?_cons, ← lq]
    | cons m b' =>
      have nb : (m :: b').Nodup := by simp only [List.nodup_append, List.nodup_cons] at nd ⊢; exact nd.2.1.2
      have mb : m ∉ b' := (List.nodup_cons.1 nb).1
      have mx : x ≠ m := fun k => xb (by simp [k])
      have ma : m ∉ h :: a' := fun k => ab m k (by simp)
      have hb : h ∉ m :: b' := ab h (by simp)
      have qb : q ∉ m :: b' := ab q qa
      have tm : t.tail = (m :: b').getLast? := by rw [tl]; simp [List.getLast?_append, List.getLast?_cons]
      have tx : t.tail ≠ some x := by
        rw [tm]; intro k; exact xb (List.mem_of_getLast? k)
      simp only [t5_to_head, t5_value, List.head?_cons, List.nil_append, List.append_nil, List.cons_append, List.foldl_cons, List.foldl_nil]
      rw [ite_eq_right tx]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [t5_run, t5_cell, hx]
      · simp [t5_run, t5_cell, hx]
      · rw [show h :: (a' ++ m :: b') = (h :: a') ++ (m :: b') from rfl, t5_seg_append]
        constructor
        · have r := t5_seg_next x (some h) _ _ _ (by rw [← e]; exact xa) (t5_seg_back q _ (some m) a'' none qa' sa)
          have r := t5_seg_prev m (some q) _ _ _ (by rw [← e]; exact ma) r
          have r := t5_seg_prev x none _ _ _ (by rw [← e]; exact xa) r
          rw [← e] at r
          have r := t5_seg_front h a' _ (some x) _ ha r
          simpa [t5_run, t5_cell] using r
        · have r := t5_seg_next x (some h) _ _ _ xb (t5_seg_next q (some m) _ _ _ qb sb)
          have r := t5_seg_front m b' _ (some q) _ mb r
          have r := t5_seg_prev h (some x) _ _ _ hb (t5_seg_prev x none _ _ _ xb r)
          rw [lq]
          simpa [t5_run, t5_cell] using r
      · simp [t5_run, t5_cell]
      · rw [tm]
        simp [t5_run, t5_cell, List.getLast?_append, List.getLast?_cons]
  · intro xa nda ⟨s, hd, tl⟩
    cases a with
    | nil =>
      rw [hd, tl]
      simp [t5_to_head, t5_value, t5_run, t5_cell, T5Holds, T5Seg]
    | cons h a' =>
      have hx : x ≠ h := fun k => xa (by simp [k])
      have tx : t.tail ≠ some x := by rw [tl]; intro k; exact xa (List.mem_of_getLast? k)
      have ha : h ∉ a' := (List.nodup_cons.1 nda).1
      rw [hd]
      simp only [t5_to_head, t5_value, List.head?_cons, List.nil_append, List.append_nil, List.cons_append, List.foldl_cons, List.foldl_nil]
      rw [ite_eq_right tx]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [t5_run, t5_cell, hx]
      · simp [t5_run, t5_cell, hx]
      · have r := t5_seg_prev x none _ _ _ xa (t5_seg_next x (some h) _ _ _ xa s)
        have r := t5_seg_front h a' _ (some x) _ ha r
        simpa [t5_run, t5_cell] using r
      · simp [t5_run, t5_cell]
      · rw [tl]
        simp [t5_run, t5_cell, List.getLast?_cons]

/-- The statements of a piece that is worth nothing any more put it last and leave the others in their order, both ways, wherever it was in a list
without a link twice, but last. -/
theorem t5_tail_list (t : T5Table) (a b : List ℤ) (x : ℤ) (nd : (a ++ x :: b).Nodup) (nb : b ≠ []) (held : T5Holds t (a ++ x :: b)) :
    T5Holds ((t5_to_tail (α := α) x (t.prev x) (t.next x) t.head t.tail).foldl t5_run t) (a ++ b ++ [x]) := by
  obtain ⟨s, hd, tl⟩ := held
  obtain ⟨m, b', rfl⟩ := List.exists_cons_of_ne_nil nb
  obtain ⟨b'', l, e⟩ := List.eq_nil_or_concat (m :: b') |>.resolve_left nb
  rw [List.concat_eq_append] at e
  rw [t5_seg_append] at s
  obtain ⟨sa, sx, sn, sb⟩ := s
  have lb : (m :: b').getLast? = some l := by rw [e]; simp
  have hl : t.tail = some l := by rw [tl, ← lb]; simp [List.getLast?_append, List.getLast?_cons]
  have ndb : (m :: b').Nodup := by simp only [List.nodup_append, List.nodup_cons] at nd ⊢; exact nd.2.1.2
  have xa : x ∉ a := fun k => by simp only [List.nodup_append] at nd; exact nd.2.2 x k x (by simp) rfl
  have xb : x ∉ m :: b' := by simp only [List.nodup_append, List.nodup_cons] at nd ⊢; exact nd.2.1.1
  have ab : ∀ y ∈ a, y ∉ m :: b' := fun y k k' => by simp only [List.nodup_append] at nd; exact nd.2.2 y k y (List.mem_cons_of_mem _ k') rfl
  have lin : l ∈ m :: b' := by rw [e]; simp
  have lb'' : l ∉ b'' := by rw [e] at ndb; simp only [List.nodup_append] at ndb; exact fun k => ndb.2.2 l k l (by simp) rfl
  have la : l ∉ a := fun k => ab l k lin
  have ma : m ∉ a := fun k => ab m k (by simp)
  have mb : m ∉ b' := (List.nodup_cons.1 ndb).1
  have lx : l ≠ x := fun k => xb (k ▸ lin)
  have mx : m ≠ x := fun k => xb (by simp [← k])
  simp only [Option.some_or, Option.or_none, List.head?_cons] at sa sx sn
  rw [sx, sn, hl]
  rcases List.eq_nil_or_concat a with rfl | ⟨a', q, ea⟩
  · have hh : t.head = some x := by rw [hd]; rfl
    simp only [t5_to_tail, t5_value, List.getLast?_nil, List.nil_append, List.append_nil, List.cons_append, List.foldl_cons, List.foldl_nil, hh]
    refine ⟨?_, ?_, ?_⟩
    · rw [show m :: (b' ++ [x]) = (m :: b') ++ [x] from rfl, t5_seg_append]
      constructor
      · have r := t5_seg_front m b' _ none _ mb sb
        rw [e] at r
        have r := t5_seg_back l _ (some x) b'' _ lb'' r
        rw [← e] at r
        have r := t5_seg_prev x (some l) _ _ _ xb (t5_seg_next x none _ _ _ xb r)
        simpa [t5_run, t5_cell] using r
      · rw [lb]
        exact ⟨by simp [t5_run, t5_cell], by simp [t5_run, t5_cell], trivial⟩
    · simp [t5_run, t5_cell]
    · have : ((m :: b') ++ [x]).getLast? = some x := List.getLast?_concat ..
      rw [List.cons_append] at this
      rw [this]
      simp [t5_run, t5_cell]
  · rw [List.concat_eq_append] at ea
    have lq : a.getLast? = some q := by rw [ea]; simp
    have qa : q ∈ a := by rw [ea]; simp
    have qa' : q ∉ a' := by
      have nda : a.Nodup := nd.sublist (List.sublist_append_left _ _)
      rw [ea] at nda; simp only [List.nodup_append] at nda; exact fun k => nda.2.2 q k q (by simp) rfl
    have hh : t.head ≠ some x := by
      rw [hd]; intro k
      cases a with
      | nil => cases qa
      | cons y a => exact xa (by simp at k; simp [k])
    rw [lq]
    simp only [t5_to_tail, t5_value, List.nil_append, List.append_nil, List.cons_append, List.foldl_cons, List.foldl_nil]
    rw [ite_eq_right hh]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.append_assoc, t5_seg_append]
      constructor
      · rw [ea] at sa
        have r := t5_seg_back q _ (some m) a' _ qa' sa
        rw [← ea] at r
        have r := t5_seg_next x none _ _ _ xa (t5_seg_next l (some x) _ _ _ la r)
        have r := t5_seg_prev x (some l) _ _ _ xa (t5_seg_prev m (some q) _ _ _ ma r)
        simpa [t5_run, t5_cell] using r
      · rw [lq, t5_seg_append]
        constructor
        · have r := t5_seg_front m b' _ (some q) _ mb (t5_seg_next q (some m) _ _ _ (ab q qa) sb)
          rw [e] at r
          have r := t5_seg_back l _ (some x) b'' _ lb'' r
          rw [← e] at r
          have r := t5_seg_prev x (some l) _ _ _ xb (t5_seg_next x none _ _ _ xb r)
          simpa [t5_run, t5_cell] using r
        · rw [lb]
          exact ⟨by simp [t5_run, t5_cell], by simp [t5_run, t5_cell], trivial⟩
    · have : (a ++ m :: b' ++ [x]).head? = t.head := by
        rw [hd]; cases a with
        | nil => cases qa
        | cons y a => rfl
      rw [this]
      cases t.head <;> simp [t5_run, t5_cell]
    · rw [List.getLast?_concat]
      simp [t5_run, t5_cell]

end ProjModel.T5Cache
