import ProjProofs.Reals
import ProjModel.Gen.projdb.s02

/-! # `projdb`: the triggers and the ways to open -/

namespace ProjModel.T4Open

open Gen.projdb

variable {α : Type} [Num α]

theorem t4_bind_ok {ε β γ : Type} (x : Except ε β) (k : β → Except ε γ) (r : γ) :
    (x >>= k) = .ok r ↔ ∃ v, x = .ok v ∧ k v = .ok r := by
  cases x with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨v, h, -⟩; cases h
  | ok v => constructor
            · intro h; exact ⟨v, rfl, h⟩
            · rintro ⟨w, h, h2⟩; cases h; exact h2

theorem t4_mapError_ok {ε ε' β : Type} (f : ε → ε') (x : Except ε β) (r : β) : x.mapError f = .ok r ↔ x = .ok r := by
  cases x <;> simp [Except.mapError]

theorem t4_mapError_error {ε ε' β : Type} (f : ε → ε') (x : Except ε β) (r : ε') :
    x.mapError f = .error r ↔ ∃ e, x = .error e ∧ r = f e := by
  cases x <;> simp [Except.mapError, eq_comm]

theorem t4_batch (c : Gen.outside.Connection α) (sql : String) (u : Unit) :
    c.execute_batch sql = .ok u ↔ ∃ rows, c.ask sql #[] = .ok rows := by
  unfold Gen.outside.Connection.execute_batch Gen.outside.Connection.execute
  cases c.ask sql #[] with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨v, h⟩; cases h
  | ok r => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => rfl⟩

/-- The text of the triggers comes from the embedded pages; whatever is wrong with these, the error is `InvalidQuery`. -/
theorem t4_triggers :
    (∀ t, triggers (α := α) = .ok t ↔ ∃ p, Gen.projdb_pages.Pages.parse (α := α) (PROJ_PAGES (α := α)) = some p
      ∧ p.triggers' (α := α) = some t)
    ∧ ∀ e, triggers (α := α) = .error e → e = .InvalidQuery := by
  unfold triggers
  cases Gen.projdb_pages.Pages.parse (α := α) (PROJ_PAGES (α := α)) with
  | none => exact ⟨fun t => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by cases h⟩, fun e h => by cases h; rfl⟩
  | some p =>
    show (∀ t, Rs.okOr (p.triggers' (α := α)) _ = .ok t ↔ _) ∧ ∀ e, Rs.okOr (p.triggers' (α := α)) _ = .error e → _
    cases h : p.triggers' (α := α) with
    | none => exact ⟨fun t => ⟨fun h => (by cases h), fun ⟨_, h1, h2⟩ => by cases h1; rw [h] at h2; cases h2⟩, fun e h => by cases h; rfl⟩
    | some s => exact ⟨fun t => ⟨fun q => by cases q; exact ⟨p, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; rw [h] at h2; cases h2; rfl⟩,
        fun e h => by cases h⟩

theorem t4_pieces (p : Rs.Pattern) (n : Nat) (s : List Char) :
    ((Rs.splitInclusiveGo p n s).map String.toList).flatten = s := by
  induction n generalizing s with
  | zero =>
    unfold Rs.splitInclusiveGo
    cases s <;> simp
  | succ n ih =>
    unfold Rs.splitInclusiveGo
    cases s with
    | nil => simp
    | cons a s =>
      rw [if_neg (by simp)]
      rcases Rs.locate p (a :: s) 0 with _ | ⟨k, m⟩
      · simp
      · simp only [List.map_cons, List.flatten_cons, ih, String.toList_ofList, List.take_append_drop]

theorem t4_dropWs_head (l : List Char) (c : Char) (h : (Rs.dropWs l).head? = some c) : Rs.isWs c = false := by
  unfold Rs.dropWs at h
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.dropWhile_cons] at h
    split_ifs at h with q
    · exact ih h
    · simp only [List.head?_cons, Option.some.injEq] at h
      subst h; simpa using q

/-- The statements are the pieces of the text of the triggers that end in `END;` and a new line, without the white space at
their ends, those that are then empty left out. The pieces put end to end are the whole text: nothing of it is lost. No
statement is empty, and none starts or ends with white space. -/
theorem t4_trigger_statements (l : Array String) :
    trigger_statements (α := α) = .ok l ↔ ∃ t, triggers (α := α) = .ok t
      ∧ l = ((Rs.splitInclusive t (Rs.pStr "END;\n")).map Rs.trim).filter fun s => !s.isEmpty := by
  unfold trigger_statements
  refine (t4_bind_ok _ _ _).trans (exists_congr fun t => and_congr_right fun _ => ?_)
  constructor
  · intro h; cases h; simp
  · rintro rfl
    show Except.ok _ = Except.ok _
    simp

theorem t4_statement_text (t : String) :
    (((Rs.splitInclusive t (Rs.pStr "END;\n")).toList.map String.toList).flatten = t.toList)
    ∧ ∀ l, trigger_statements (α := α) = .ok l → ∀ s ∈ l, s ≠ "" ∧ (∀ c, s.toList.head? = some c → Rs.isWs c = false)
      ∧ ∀ c, s.toList.reverse.head? = some c → Rs.isWs c = false := by
  refine ⟨t4_pieces _ _ _, ?_⟩
  intro l h s hs
  obtain ⟨t, -, rfl⟩ := (t4_trigger_statements l).1 h
  simp only [Array.mem_filter, Array.mem_map] at hs
  obtain ⟨⟨x, -, rfl⟩, ne⟩ := hs
  refine ⟨by rintro e; rw [e] at ne; simp at ne, ?_, ?_⟩
  · intro c hc
    have e : (Rs.trim x).toList = (Rs.dropWs (Rs.dropWs x.toList).reverse).reverse := by
      simp [Rs.trim, Rs.trimEnd, Rs.trimStart]
    rw [e] at hc
    have suf : Rs.dropWs (Rs.dropWs x.toList).reverse <:+ (Rs.dropWs x.toList).reverse := List.dropWhile_suffix _
    have pre := List.reverse_prefix.2 suf
    rw [List.reverse_reverse] at pre
    obtain ⟨z, hz⟩ := pre
    refine t4_dropWs_head x.toList c ?_
    rw [← hz, List.head?_append, hc]; rfl
  · intro c hc
    have e : (Rs.trim x).toList.reverse = Rs.dropWs (Rs.trimStart x).toList.reverse := by
      simp [Rs.trim, Rs.trimEnd]
    rw [e] at hc
    exact t4_dropWs_head _ c hc

/-- A copy keeps the database it is made from, whatever the target, once the target takes the copy, the triggers are read and
SQLite takes them. -/
theorem t4_copy_into (source target r : Gen.outside.Connection α) :
    copy_into source target = .ok r ↔ r = source ∧ (∃ b, target.ask "backup" #[] = .ok b) ∧
      ∃ t rows, triggers (α := α) = .ok t ∧ source.ask t #[] = .ok rows := by
  unfold copy_into Gen.outside.Connection.backup
  refine (t4_bind_ok _ _ _).trans ?_
  constructor
  · rintro ⟨k, h0, h⟩
    obtain ⟨b, hb, hk⟩ := (t4_bind_ok _ _ _).1 h0
    cases hk
    obtain ⟨t, h1, h⟩ := (t4_bind_ok _ _ _).1 h
    obtain ⟨u, h2, h⟩ := (t4_bind_ok _ _ _).1 h
    cases h
    obtain ⟨rows, h2⟩ := (t4_batch source t u).1 h2
    exact ⟨rfl, ⟨b, hb⟩, t, rows, h1, h2⟩
  · rintro ⟨rfl, ⟨b, h0⟩, t, rows, h1, h2⟩
    exact ⟨_, (t4_bind_ok _ _ _).2 ⟨b, h0, rfl⟩, (t4_bind_ok _ _ _).2 ⟨t, h1, (t4_bind_ok _ _ _).2 ⟨(), (t4_batch _ t ()).2 ⟨rows, h2⟩, rfl⟩⟩⟩

theorem t4_with_aux (c r : Gen.outside.Connection α) : with_aux c = .ok r ↔ r = c ∧ attach_aux c = .ok () := by
  unfold with_aux
  refine (t4_bind_ok _ _ _).trans ?_
  constructor
  · rintro ⟨u, h, h2⟩; cases h2; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨(), h, rfl⟩

/-- A writable copy, and the same with its error as a text: the embedded database, once the memory takes the copy, its
triggers are replayed and the auxiliary databases attached; nothing else is ever given. -/
theorem t4_open_memory (r : Gen.outside.Connection α) :
    (open_memory (α := α) = .ok r ↔ r = Gen.outside.embedded (α := α)
      ∧ ((∃ b, (Gen.outside.database (α := α) ":memory:").ask "backup" #[] = .ok b) ∧ ∃ t rows, triggers (α := α) = .ok t
      ∧ (Gen.outside.embedded (α := α)).ask t #[] = .ok rows) ∧ attach_aux (Gen.outside.embedded (α := α)) = .ok ())
    ∧ (open_connection_written (α := α) = .ok r ↔ open_memory (α := α) = .ok r)
    ∧ ∀ e, open_connection_written (α := α) = .error e ↔
      ∃ x, open_memory (α := α) = .error x ∧ e = .Open (Gen.outside.SqlError.to_string (α := α) x) := by
  refine ⟨?_, t4_mapError_ok _ _ _, fun e => t4_mapError_error _ _ _⟩
  have h : open_memory (α := α) = (copy_into (Gen.outside.embedded (α := α)) (Gen.outside.database (α := α) ":memory:")).bind with_aux := rfl
  rw [h]
  refine (t4_bind_ok _ _ _).trans ?_
  constructor
  · rintro ⟨v, h1, h2⟩
    obtain ⟨rfl, h3⟩ := (t4_copy_into _ _ _).1 h1
    obtain ⟨rfl, h4⟩ := (t4_with_aux _ _).1 h2
    exact ⟨rfl, h3, h4⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨_, (t4_copy_into _ _ _).2 ⟨rfl, h1⟩, (t4_with_aux _ _).2 ⟨rfl, h2⟩⟩

/-- Under a VFS by name, the same copy as `open_memory`, if this VFS exists. Every failure has the one message of PROJ. -/
theorem t4_open_embedded_with_vfs (vfs : String) :
    (∀ r, open_embedded_with_vfs (α := α) vfs = .ok r ↔ Gen.outside.has_vfs (α := α) vfs = true ∧ open_memory (α := α) = .ok r)
    ∧ ∀ e, open_embedded_with_vfs (α := α) vfs = .error e → e = .Open "Open of proj.db failed" := by
  constructor
  · intro r
    unfold open_embedded_with_vfs
    refine (t4_mapError_ok _ _ _).trans ?_
    by_cases h : Gen.outside.has_vfs (α := α) vfs = true
    · have o : Gen.outside.Connection.open_with_flags_and_vfs (α := α) ":memory:" (Gen.outside.OpenFlags.default' (α := α)) vfs
          = .ok (Gen.outside.database (α := α) ":memory:") := by
        unfold Gen.outside.Connection.open_with_flags_and_vfs
        rw [if_neg (not_not.2 h)]
        rw [ite_eq_right (by rintro ⟨-, q⟩; exact absurd q (by decide))]
        show Gen.outside.Connection.open_with_flags (α := α) ":memory:" (Gen.outside.OpenFlags.default' (α := α)) = _
        unfold Gen.outside.Connection.open_with_flags
        rw [if_neg (by simp)]; rfl
      rw [o]
      exact ⟨fun q => ⟨h, q⟩, fun q => q.2⟩
    · have o : Gen.outside.Connection.open_with_flags_and_vfs (α := α) ":memory:" (Gen.outside.OpenFlags.default' (α := α)) vfs
          = .error (.Other ("no such vfs: " ++ vfs)) := by
        unfold Gen.outside.Connection.open_with_flags_and_vfs
        rw [if_pos h]; rfl
      rw [o]
      constructor
      · intro q; cases q
      · rintro ⟨q, -⟩; exact absurd q h
  · intro e h
    obtain ⟨_, -, h⟩ := (t4_mapError_error _ _ _).1 h
    exact h

/-- A database file opens read only when it exists, and under a VFS by name when this VFS exists too: the answer is the
database at that path. Under the VFS of the program, the name of the embedded database gives that one. The error always names the path. -/
theorem t4_open_file (path : String) (vfs : Option String) :
    (∀ c, open_file (α := α) path vfs = .ok c ↔ (∀ v, vfs = some v → Gen.outside.has_vfs (α := α) v = true)
      ∧ if vfs = some "proj-rs-exe" ∧ Rs.startsWith path (Rs.pStr "file:proj-rs-embedded?") = true then c = Gen.outside.embedded (α := α)
        else (path = ":memory:" ∨ Gen.outside.is_file (α := α) path = true) ∧ c = Gen.outside.database (α := α) path)
    ∧ ∀ e, open_file (α := α) path vfs = .error e → e = .Open ("Open of " ++ path ++ " failed") := by
  have fl : Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α)) (Gen.outside.OpenFlags.SQLITE_OPEN_FULL_MUTEX (α := α)) = 65537 := by
    show Rs.bitOr 1 65536 = 65537
    decide
  have o : ∀ c, Gen.outside.Connection.open_with_flags (α := α) path 65537 = .ok c ↔
      (path = ":memory:" ∨ Gen.outside.is_file (α := α) path = true) ∧ c = Gen.outside.database (α := α) path := by
    intro c
    unfold Gen.outside.Connection.open_with_flags
    have z : Int.tmod (Int.tdiv 65537 4) 2 = 0 := by decide
    by_cases h : path = ":memory:" ∨ Gen.outside.is_file (α := α) path = true
    · rw [if_neg (by rintro ⟨⟨a, -⟩, b⟩; exact h.elim a b)]
      constructor
      · intro q; cases q; exact ⟨h, rfl⟩
      · rintro ⟨-, rfl⟩; rfl
    · rw [if_pos ⟨⟨fun a => h (.inl a), z⟩, fun b => h (.inr b)⟩]
      constructor
      · intro q; cases q
      · rintro ⟨q, -⟩; exact absurd q h
  constructor
  · intro c
    unfold open_file
    simp only [fl]
    refine (t4_mapError_ok _ _ _).trans ?_
    cases vfs with
    | none =>
      show Gen.outside.Connection.open_with_flags (α := α) path 65537 = .ok c ↔ _
      rw [o]; simp
    | some v =>
      show Gen.outside.Connection.open_with_flags_and_vfs (α := α) path 65537 v = .ok c ↔ _
      unfold Gen.outside.Connection.open_with_flags_and_vfs
      by_cases h : Gen.outside.has_vfs (α := α) v = true
      · rw [if_neg (not_not.2 h)]
        by_cases e : v = "proj-rs-exe" ∧ Rs.startsWith path (Rs.pStr "file:proj-rs-embedded?") = true
        · rw [ite_eq_left e, ite_eq_left (show some v = some "proj-rs-exe" ∧ _ from ⟨congrArg some e.1, e.2⟩)]
          rw [ite_eq_left (show Int.tmod 65537 2 = 1 by decide)]
          constructor
          · intro q; cases q; exact ⟨fun w hw => by cases hw; exact h, rfl⟩
          · rintro ⟨-, rfl⟩; rfl
        · rw [ite_eq_right e, ite_eq_right (show ¬ (some v = some "proj-rs-exe" ∧ _) from fun q => e ⟨Option.some.inj q.1, q.2⟩)]
          show Gen.outside.Connection.open_with_flags (α := α) path 65537 = .ok c ↔ _
          rw [o]; simp [h]
      · rw [if_pos h]
        constructor
        · intro q; cases q
        · rintro ⟨q, -⟩; exact absurd (q v rfl) h
  · intro e h
    obtain ⟨_, -, h⟩ := (t4_mapError_error _ _ _).1 h
    exact h

/-- The whole image, read into the schema asked for of the connection given, or `InvalidQuery` when the embedded pages do not
give an image. -/
theorem t4_deserialize_embedded (connection : Gen.outside.Connection α) (schema : String) :
    (∀ c, deserialize_embedded (α := α) connection schema = .ok c ↔ ∃ p img, Gen.projdb_pages.Pages.parse (α := α) (PROJ_PAGES (α := α)) = some p
      ∧ p.whole (α := α) = some img ∧ c = connection.with_image (α := α) schema img)
    ∧ ∀ e, deserialize_embedded (α := α) connection schema = .error e → e = .InvalidQuery := by
  unfold deserialize_embedded
  cases Gen.projdb_pages.Pages.parse (α := α) (PROJ_PAGES (α := α)) with
  | none => exact ⟨fun t => ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => by cases h⟩, fun e h => by cases h; rfl⟩
  | some p =>
    simp only [Option.bind_some]
    cases h : p.whole (α := α) with
    | none => exact ⟨fun t => ⟨fun h => (by cases h), fun ⟨_, _, h1, h2, _⟩ => by cases h1; rw [h] at h2; cases h2⟩, fun e h => by cases h; rfl⟩
    | some s => exact ⟨fun t => ⟨fun q => by cases q; exact ⟨p, s, rfl, h, rfl⟩,
        fun ⟨_, _, h1, h2, h3⟩ => by cases h1; rw [h] at h2; cases h2; rw [h3]; rfl⟩, fun e h => by cases h⟩

/-- The shared connection of the process is the embedded database once the auxiliary ones are attached; what stops them is
the error, as a text. -/
theorem t4_open_embedded :
    (∀ r, open_embedded (α := α) = .ok r ↔ r = Gen.outside.embedded (α := α) ∧ attach_aux (Gen.outside.embedded (α := α)) = .ok ())
    ∧ ∀ m, open_embedded (α := α) = .error m ↔ ∃ e, attach_aux (Gen.outside.embedded (α := α)) = .error e
      ∧ m = Gen.outside.SqlError.to_string (α := α) e := by
  have h : open_embedded (α := α) = Except.mapError (fun e => Gen.outside.SqlError.to_string (α := α) e)
      (Except.map (fun x => x) (with_aux (Gen.outside.embedded (α := α)))) := rfl
  have i : ∀ x : Except Gen.outside.SqlError (Gen.outside.Connection α), Except.map (fun x => x) x = x := by intro x; cases x <;> rfl
  rw [i] at h
  constructor
  · intro r; rw [h, t4_mapError_ok, t4_with_aux]
  · intro m; rw [h, t4_mapError_error]
    unfold with_aux
    cases attach_aux (Gen.outside.embedded (α := α)) with
    | error e =>
      show (∃ e', (Except.error e : Except Gen.outside.SqlError (Gen.outside.Connection α)) = .error e' ∧ _) ↔ _
      simp only [Except.error.injEq]
    | ok u =>
      constructor <;> rintro ⟨e, h, -⟩ <;> cases h

/-- Where the written functions meet those the model runs: `with_db_written` runs `body` on the shared connection of the
process, and gives the error of that one before `body` is run; without auxiliary databases it is `with_db`. A read only
connection, and the connection of a nested read, are always the embedded database. -/
theorem t4_with_db_written {T : Type} [Inhabited T] (body : Gen.outside.Connection α → Except Gen.outside.SqlError T) :
    (with_db_written body = match open_embedded (α := α) with
      | .ok c => (body c).mapError .Sql
      | .error m => .error (.Open m))
    ∧ (Gen.outside.environment (α := α) "PROJ_AUX_DB" = none → with_db_written body = with_db body)
    ∧ read_only_connection_written (α := α) = .ok (Gen.outside.embedded (α := α))
    ∧ take_spare_written (α := α) = .ok (Gen.outside.embedded (α := α)) := by
  have w : with_db_written body = match open_embedded (α := α) with
      | .ok c => (body c).mapError .Sql
      | .error m => .error (.Open m) := by
    unfold with_db_written
    rw [if_neg (show ¬ HELD (α := α) = true from Bool.false_ne_true)]
    show (match slot (α := α) with | .ok _ => _ | .error _ => _) = _
    rw [show slot (α := α) = open_embedded (α := α) from rfl]
    cases open_embedded (α := α) <;> rfl
  refine ⟨w, ?_, rfl, ?_⟩
  · intro h
    have a : attach_aux (Gen.outside.embedded (α := α)) = .ok () := by
      unfold attach_aux
      rw [show Gen.outside.var (α := α) "PROJ_AUX_DB" = .error () by
        show (match Gen.outside.environment (α := α) "PROJ_AUX_DB" with | some t => Except.ok t | none => Except.error ()) = _
        rw [h]]
      rfl
    rw [w, (t4_open_embedded.1 _).2 ⟨rfl, a⟩]; rfl
  · unfold take_spare_written
    have l : open_lazy_or_copy (α := α) = .ok (Gen.outside.embedded (α := α)) := by
      unfold open_lazy_or_copy; split_ifs <;> rfl
    rw [l]
    split_ifs <;> rfl

end ProjModel.T4Open
