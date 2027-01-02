import Mathlib.Tactic
import ProjModel.Gen.iso19111.factory.s03

/-! # `iso19111::factory::DatabaseContext`: which database a context opens, holds, reads and writes -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ProjModel.T7Database

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem t7d_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {r : γ} : (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => (by cases h; exact h')⟩

private theorem t7d_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} : Except.mapError f x = .ok v ↔ x = .ok v := by
  cases x with
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | ok a => exact ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩

private theorem t7d_batch (conn : Gen.outside.Connection α) (sql : String) (u : Unit) : conn.execute_batch sql = .ok u ↔ ∃ rows, conn.ask sql #[] = .ok rows := by
  unfold Gen.outside.Connection.execute_batch Gen.outside.Connection.execute
  cases conn.ask sql #[] with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  | ok a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩

private theorem t7d_sequence {ε β γ : Type} (f : β → Except ε γ) (a : Array β) (out : Array γ) :
    Rs.sequence (a.map f) = .ok out ↔ List.Forall₂ (fun x y => f x = .ok y) a.toList out.toList := by
  unfold Rs.sequence
  rw [← Array.foldl_toList, Array.toList_map]
  have err : ∀ (l : List (Except ε γ)) (e : ε), l.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) (.error e : Except ε (Array γ)) = .error e := by
    intro l
    induction l with
    | nil => intro e; rfl
    | cons x l ih => intro e; exact ih e
  have : ∀ (l : List β) (acc : Array γ), (l.map f).foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) (.ok acc : Except ε (Array γ)) = .ok out ↔
      ∃ t, out.toList = acc.toList ++ t ∧ List.Forall₂ (fun x y => f x = .ok y) l t := by
    intro l
    induction l with
    | nil =>
      intro acc
      constructor
      · intro h; cases h; exact ⟨[], by simp, .nil⟩
      · rintro ⟨t, h, h'⟩; cases h'; exact congrArg _ (Array.ext' (by simpa using h.symm))
    | cons x l ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons]
      cases h : f x with
      | error e =>
        refine ⟨fun c => ?_, fun ⟨t, _, c⟩ => ?_⟩
        · change List.foldl _ (Except.error e) _ = _ at c
          rw [err] at c
          cases c
        · cases c with
          | cons c _ => rw [h] at c; cases c
      | ok y =>
        refine (ih (acc.push y)).trans ⟨fun ⟨t, h1, h2⟩ => ⟨y :: t, by simpa using h1, .cons h h2⟩, fun ⟨t, h1, h2⟩ => ?_⟩
        cases h2 with
        | cons c h2 =>
          rw [h] at c
          cases c
          exact ⟨_, by simpa using h1, h2⟩
  exact (this a.toList #[]).trans ⟨fun ⟨t, h1, h2⟩ => by simpa [h1] using h2, fun h => ⟨out.toList, by simp, h⟩⟩

private theorem t7d_query_map {T : Type} [Inhabited T] (conn : Gen.outside.Connection α) (sql : String) (read : Gen.outside.Row α → Except Gen.outside.SqlError T)
    (out : Array (Except Gen.outside.SqlError T)) :
    Gen.outside.Statement.query_map ({ base := conn, sql := sql } : Gen.outside.Statement α) #[] read = .ok out ↔ ∃ rows, conn.ask sql #[] = .ok rows ∧ out = rows.map read := by
  unfold Gen.outside.Statement.query_map
  dsimp only
  rw [t7d_bind]
  exact exists_congr fun rows => and_congr_right fun _ => ⟨fun h => by cases h; rfl, fun h => by rw [h]; rfl⟩

/-- A loop that writes nothing down goes to its end exactly when no round fails. -/
private theorem t7d_each {ε β : Type} (a : List β) (f : β → Unit → Except ε (ForInStep Unit)) (P : β → Prop)
    (h : ∀ x t, f x () = .ok t ↔ t = .yield () ∧ P x) (r : Unit) : forIn a () f = .ok r ↔ ∀ x ∈ a, P x := by
  induction a with
  | nil => exact ⟨fun _ => by simp, fun _ => rfl⟩
  | cons x l ih =>
    rw [List.forIn_cons, t7d_bind, List.forall_mem_cons]
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨rfl, hx⟩ := (h x t).1 h1
      exact ⟨hx, ih.1 h2⟩
    · rintro ⟨hx, hl⟩
      exact ⟨_, (h x _).2 ⟨rfl, hx⟩, ih.2 hl⟩

/-- A database is opened at a path exactly when the path is a file, or is the memory, and its layout is the one expected; the context then owns that connection alone. A path that is no file
is an error with its name. -/
theorem t7_open (path : String) :
    (∀ db : DatabaseContext α, DatabaseContext.open' path = .ok db ↔ (path = ":memory:" ∨ Gen.outside.is_file (α := α) path = true) ∧
        (∃ layout, check_main_layout (Gen.outside.database (α := α) path) "" path = .ok layout) ∧ db = .from_connection (Gen.outside.database path) .Direct) ∧
      (path ≠ ":memory:" → Gen.outside.is_file (α := α) path = false →
        DatabaseContext.open' (α := α) path = .error (.Sql ("Open of " ++ path ++ " failed: unable to open database file"))) := by
  have flags : Int.tmod (Int.tdiv (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α)) (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α))) 4) 2 = 0 :=
    show Int.tmod (Int.tdiv (Rs.bitOr 1 32768) 4) 2 = 0 by decide
  by_cases h : path = ":memory:" ∨ Gen.outside.is_file (α := α) path = true
  · have o : Gen.outside.Connection.open_with_flags (α := α) path (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α)) (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α))) =
        .ok (Gen.outside.database path) := by
      unfold Gen.outside.Connection.open_with_flags
      rw [if_neg (by tauto)]
      rfl
    refine ⟨fun db => ?_, fun h1 h2 => ?_⟩
    · unfold DatabaseContext.open'
      dsimp only
      rw [o]
      show (check_main_layout _ _ _ >>= _) = _ ↔ _
      rw [t7d_bind]
      exact ⟨fun ⟨l, h1, h2⟩ => ⟨h, ⟨l, h1⟩, by cases h2; rfl⟩, fun ⟨_, ⟨l, h1⟩, h2⟩ => ⟨l, h1, by rw [h2]; rfl⟩⟩
    · rw [h2] at h; simp [h1] at h
  · have o : Gen.outside.Connection.open_with_flags (α := α) path (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α)) (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α))) =
        .error (.Other "unable to open database file") := by
      unfold Gen.outside.Connection.open_with_flags
      rw [if_pos (by tauto)]
      rfl
    have e : DatabaseContext.open' (α := α) path = .error (.Sql ("Open of " ++ path ++ " failed: unable to open database file")) := by
      unfold DatabaseContext.open'
      dsimp only
      rw [o]
      show Except.error (FactoryError.Sql ("Open of " ++ path ++ " failed: " ++ "unable to open database file")) = _
      simp only [String.append_assoc]
      rfl
    exact ⟨fun db => ⟨fun k => (by rw [e] at k; cases k), fun k => absurd k.1 h⟩, fun _ _ => e⟩

/-- The connection a context with auxiliary databases starts from, and the name of its main database for the messages. -/
def t7Main (path : Option String) (conn : Gen.outside.Connection α) (label : String) : Prop :=
  match path with
  | some file => conn = Gen.outside.database ":memory:" ∧ attach conn "db_0" file = .ok () ∧ label = file
  | none => (∃ rows, (Gen.outside.database (α := α) ":memory:").ask "ATTACH DATABASE ':memory:' AS db_0" #[] = .ok rows) ∧
      Gen.projdb.deserialize_embedded (α := α) (Gen.outside.database ":memory:") "db_0" = .ok conn ∧ label = "proj.db"

/-- Without an auxiliary database, a context is the one of its path, or the one of the program. With some, it is made exactly when: the main database is attached as db_0, from its file or
from the program, and has the layout expected; every auxiliary one is attached after it, in order, as db_1, db_2 and so on, and agrees with the layout of the main one; and the views over
the main one and all of them are made. The context then owns that connection and reads through these views. -/
theorem t7_create_with_auxiliary (path : Option String) (auxiliary : Array String) (db : DatabaseContext α) :
    (auxiliary = #[] → DatabaseContext.create_with_auxiliary (α := α) path auxiliary = match path with
      | some file => DatabaseContext.open' file
      | none => DatabaseContext.create) ∧
    (auxiliary ≠ #[] → (DatabaseContext.create_with_auxiliary path auxiliary = .ok db ↔ ∃ (conn : Gen.outside.Connection α) (label : String) (main : Layout),
      t7Main path conn label ∧ check_main_layout conn "db_0." label = .ok main ∧
      (∀ (k : ℕ) (h : k < auxiliary.size), attach conn ("db_" ++ toString ((k : ℤ) + 1)) auxiliary[k] = .ok () ∧
        check_auxiliary_layout conn ("db_" ++ toString ((k : ℤ) + 1)) auxiliary[k] label main = .ok ()) ∧
      create_temp_views conn ((auxiliary.size : ℤ) + 1) = .ok () ∧ db = .from_connection conn .Auxiliary)) := by
  constructor
  · rintro rfl
    unfold DatabaseContext.create_with_auxiliary
    cases path <;> simp
  · intro ne
    have o : Gen.outside.Connection.open_with_flags (α := α) ":memory:" (Rs.bitOr (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_WRITE (α := α)) (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α)))
        (Gen.outside.OpenFlags.SQLITE_OPEN_URI (α := α))) = .ok (Gen.outside.database ":memory:") := by
      unfold Gen.outside.Connection.open_with_flags
      rw [if_neg (by simp)]
      rfl
    unfold DatabaseContext.create_with_auxiliary
    rw [if_neg (by simpa using ne)]
    dsimp only
    rw [o]
    have round (conn : Gen.outside.Connection α) (label : String) (main : Layout) (u : Unit) :
        (forIn (m := Except FactoryError) (auxiliary.mapIdx fun k x => ((k : ℤ), x)) () fun x _ => do
          attach conn ("db_" ++ toString (x.1 + 1)) x.2
          check_auxiliary_layout conn ("db_" ++ toString (x.1 + 1)) x.2 label main
          pure (ForInStep.yield ())) = .ok u ↔ ∀ (k : ℕ) (h : k < auxiliary.size), attach conn ("db_" ++ toString ((k : ℤ) + 1)) auxiliary[k] = .ok () ∧
            check_auxiliary_layout conn ("db_" ++ toString ((k : ℤ) + 1)) auxiliary[k] label main = .ok () := by
      rw [← Array.forIn_toList, t7d_each _ _ (fun x => attach conn ("db_" ++ toString (x.1 + 1)) x.2 = .ok () ∧ check_auxiliary_layout conn ("db_" ++ toString (x.1 + 1)) x.2 label main = .ok ())]
      · constructor
        · intro h k hk
          exact h ((k : ℤ), auxiliary[k]) (Array.mem_toList_iff.2 (Array.mem_mapIdx.2 ⟨k, hk, rfl⟩))
        · intro h x hx
          obtain ⟨k, hk, rfl⟩ := Array.mem_mapIdx.1 (Array.mem_toList_iff.1 hx)
          exact h k hk
      · intro x t
        rw [t7d_bind]
        constructor
        · rintro ⟨⟨⟩, h1, h0⟩
          obtain ⟨⟨⟩, h2, h3⟩ := t7d_bind.1 h0
          cases h3
          exact ⟨rfl, h1, h2⟩
        · rintro ⟨rfl, h1, h2⟩
          exact ⟨(), h1, t7d_bind.2 ⟨(), h2, rfl⟩⟩
    have rest (conn : Gen.outside.Connection α) (label : String) : (check_main_layout conn "db_0." label >>= fun main =>
        (forIn (m := Except FactoryError) (auxiliary.mapIdx fun k x => ((k : ℤ), x)) () fun x _ => do
          attach conn ("db_" ++ toString (x.1 + 1)) x.2
          check_auxiliary_layout conn ("db_" ++ toString (x.1 + 1)) x.2 label main
          pure (ForInStep.yield ())) >>= fun _ => create_temp_views conn (Int.ofNat auxiliary.size + 1) >>= fun _ => pure (DatabaseContext.from_connection conn .Auxiliary)) = .ok db ↔
        ∃ main, check_main_layout conn "db_0." label = .ok main ∧
          (∀ (k : ℕ) (h : k < auxiliary.size), attach conn ("db_" ++ toString ((k : ℤ) + 1)) auxiliary[k] = .ok () ∧
            check_auxiliary_layout conn ("db_" ++ toString ((k : ℤ) + 1)) auxiliary[k] label main = .ok ()) ∧
          create_temp_views conn ((auxiliary.size : ℤ) + 1) = .ok () ∧ db = .from_connection conn .Auxiliary := by
      rw [t7d_bind]
      refine exists_congr fun main => and_congr_right fun _ => ?_
      rw [t7d_bind]
      constructor
      · rintro ⟨u, h1, h0⟩
        obtain ⟨⟨⟩, h2, h3⟩ := t7d_bind.1 h0
        cases h3
        exact ⟨(round ..).1 h1, h2, rfl⟩
      · rintro ⟨h1, h2, rfl⟩
        exact ⟨(), (round ..).2 h1, t7d_bind.2 ⟨(), h2, rfl⟩⟩
    cases path with
    | some file =>
      show (attach (Gen.outside.database ":memory:") "db_0" file >>= fun _ => _) = _ ↔ _
      rw [t7d_bind]
      constructor
      · rintro ⟨⟨⟩, h1, h2⟩
        obtain ⟨main, h2⟩ := (rest _ _).1 h2
        exact ⟨_, _, main, ⟨rfl, h1, rfl⟩, h2⟩
      · rintro ⟨_, _, main, ⟨rfl, h1, rfl⟩, h2⟩
        exact ⟨(), h1, (rest _ _).2 ⟨main, h2⟩⟩
    | none =>
      show (Except.mapError _ ((Gen.outside.database ":memory:").execute_batch "ATTACH DATABASE ':memory:' AS db_0") >>= fun _ => _) = _ ↔ _
      rw [t7d_bind]
      constructor
      · rintro ⟨⟨⟩, h1, h2⟩
        obtain ⟨conn, h2, h3⟩ := t7d_bind.1 h2
        obtain ⟨main, h3⟩ := (rest _ _).1 h3
        exact ⟨conn, _, main, ⟨(t7d_batch ..).1 (t7d_mapError.1 h1), t7d_mapError.1 h2, rfl⟩, h3⟩
      · rintro ⟨conn, _, main, ⟨h1, h2, rfl⟩, h3⟩
        exact ⟨(), t7d_mapError.2 ((t7d_batch ..).2 h1), t7d_bind.2 ⟨conn, t7d_mapError.2 h2, (rest _ _).2 ⟨main, h3⟩⟩⟩

/-- The connection of the lock that the program takes: the one shared by the whole program exactly when the context has it and owns none, otherwise its own. A context whose connections are
the one of the program reads the connection that the rest of the model reads. -/
theorem t7_lock_written (db : DatabaseContext α) :
    (∀ c, db.lock_written = .Shared c ↔ db.conn.shared = some c ∧ db.conn.own = none) ∧
      (∀ own, db.lock_written = .Own own ↔ db.conn.own = own ∧ (db.conn.shared = none ∨ own ≠ none)) ∧
      ((db.conn.own = none → db.conn.shared = some Gen.outside.embedded) → (∀ c, db.conn.own = some c → c = Gen.outside.embedded) → db.lock_written.deref = db.lock) := by
  obtain ⟨⟨own, shared, search⟩, attachment, session⟩ := db
  have e : DatabaseContext.lock_written ⟨⟨own, shared, search⟩, attachment, session⟩ = match shared, own with
    | some s, none => .Shared s
    | _, own => .Own own := by
    cases shared <;> cases own <;> rfl
  rw [e]
  refine ⟨fun c => ?_, fun o => ?_, fun h1 h2 => ?_⟩
  · cases shared <;> cases own <;> simp
  · cases shared <;> cases own <;> simp <;> (rintro rfl; simp)
  · cases own with
    | none => cases (h1 rfl : shared = some _); rfl
    | some c => cases h2 c rfl; cases shared <;> rfl

/-- While a search runs, rows kept for the same text and the same parameters are the answer, and the database is not asked. Otherwise the answer is the one the rest of the model takes:
the rows of the database, or its error. -/
theorem t7_query_written (db : DatabaseContext α) (sql : String) (params : Array String) :
    (∀ rows, db.conn.search.rows sql params = some rows → db.query_written sql params = .ok rows) ∧
      (db.conn.search.rows sql params = none → db.query_written sql params = db.query sql params) := by
  constructor
  · intro rows h
    unfold DatabaseContext.query_written
    rw [h]
    rfl
  · intro h
    unfold DatabaseContext.query_written
    rw [h]
    rfl

/-- A batch is run on the connection that the context owns, or, when it owns none, on another one of the same database, never on the shared one; the answer of the database is given as it
is, and the batch is never refused before it is run. -/
theorem t7_write_batch (db : DatabaseContext α) (sql : String) :
    db.write_batch sql = .ok ((db.conn.own.getD Gen.outside.embedded).execute_batch sql) := by
  unfold DatabaseContext.write_batch DatabaseContext.lock_for_write
  obtain ⟨⟨own, shared, search⟩, attachment, session⟩ := db
  cases own <;> rfl

/-- The text of a context for a programmer says whether it has auxiliary databases, and nothing of its content. -/
theorem t7_context_debug (db : DatabaseContext α) (before : String) :
    db.fmt before = .ok (before ++ match db.attachment with
      | .Direct => "DatabaseContext { proj.db }"
      | .Auxiliary => "DatabaseContext { proj.db with auxiliary databases }") := by
  unfold DatabaseContext.fmt
  cases db.attachment <;> rfl

/-- The end of a search ends it in the cache of its context, which is emptied exactly when it was the last one, and changes nothing else of the context. -/
theorem t7_search_scope (s : SearchScope α) :
    s.drop = { s with db := { s.db with conn := { s.db.conn with search := s.db.conn.search.end' } } } ∧ s.drop.db.conn.own = s.db.conn.own ∧
      s.drop.db.conn.shared = s.db.conn.shared ∧ (s.db.conn.search.searching = 1 → ∀ sql params, s.drop.db.conn.search.rows sql params = none) := by
  refine ⟨rfl, rfl, rfl, fun h sql params => ?_⟩
  have e : s.drop.db.conn.search = { s.db.conn.search with searching := 0, generation := (s.db.conn.search.generation + 1) % 2 ^ 64, state := default } := by
    show (if s.db.conn.search.searching = 1 then ({ s.db.conn.search with searching := Rs.wrapU 64 (s.db.conn.search.searching - 1) } : search_cache.SearchCache α).clear else _) = _
    rw [if_pos h, h]
    rfl
  rw [e]
  rfl

private theorem t7d_pair (row : Gen.outside.Row α) (p : String × String) : (do
    let a ← row.get_text 0
    let b ← row.get_text 1
    return (a, b) : Except Gen.outside.SqlError (String × String)) = .ok p ↔ row.get_text 0 = .ok p.1 ∧ row.get_text 1 = .ok p.2 := by
  obtain ⟨a, b⟩ := p
  cases row.get_text 0 <;> cases row.get_text 1 <;> simp [bind, Except.bind, pure, Except.pure]

private theorem t7d_run (conn : Gen.outside.Connection α) (f : Gen.outside.SqlError → FactoryError) (sql : String) (t : ForInStep Unit) :
    (do Except.mapError f (conn.execute_batch sql); pure (ForInStep.yield ())) = .ok t ↔ t = .yield () ∧ ∃ r, conn.ask sql #[] = .ok r := by
  rw [t7d_bind]
  constructor
  · rintro ⟨u, h1, h2⟩; cases h2; exact ⟨rfl, (t7d_batch ..).1 (t7d_mapError.1 h1)⟩
  · rintro ⟨rfl, h⟩; exact ⟨(), t7d_mapError.2 ((t7d_batch ..).2 h), rfl⟩

private theorem t7d_insert (conn : Gen.outside.Connection α) (f : Gen.outside.SqlError → FactoryError) (x : String × String) (t : ForInStep Unit) :
    (do
      let _ ← Except.mapError f (conn.execute "INSERT INTO metadata (key, value) VALUES (?1, ?2)" #[.Text (Rs.bytes x.1), .Text (Rs.bytes x.2)])
      pure (ForInStep.yield ())) = .ok t ↔
      t = .yield () ∧ ∃ r, conn.ask "INSERT INTO metadata (key, value) VALUES (?1, ?2)" #[.Text (Rs.bytes x.1), .Text (Rs.bytes x.2)] = .ok r := by
  unfold Gen.outside.Connection.execute
  cases conn.ask "INSERT INTO metadata (key, value) VALUES (?1, ?2)" #[.Text (Rs.bytes x.1), .Text (Rs.bytes x.2)] with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, _, h⟩ => (nomatch h)⟩
  | ok r => exact ⟨fun h => ⟨(by cases h; rfl), r, rfl⟩, fun h => (by rw [h.1]; rfl)⟩

/-- The empty database is made exactly when: the structure of the database of the program is read, each statement a text; its two lines of layout version are read, each a key and a value;
every statement of the structure is run in a new database in memory; the lines are written there; and the layout read back is the one expected. The context then owns that database alone. -/
theorem t7_with_empty_structure (db : DatabaseContext α) :
    DatabaseContext.with_empty_structure = .ok db ↔ ∃ (rows lines : Array (Gen.outside.Row α)) (schema : Array String) (layout : Array (String × String)),
      Gen.outside.embedded.ask "SELECT sql FROM sqlite_master WHERE sql IS NOT NULL AND name NOT LIKE 'sqlite_%' ORDER BY rowid" #[] = .ok rows ∧
      List.Forall₂ (fun (row : Gen.outside.Row α) sql => row.get_text 0 = .ok sql) rows.toList schema.toList ∧
      Gen.outside.embedded.ask "SELECT key, value FROM metadata WHERE key IN ('DATABASE.LAYOUT.VERSION.MAJOR', 'DATABASE.LAYOUT.VERSION.MINOR')" #[] = .ok lines ∧
      List.Forall₂ (fun (row : Gen.outside.Row α) (p : String × String) => row.get_text 0 = .ok p.1 ∧ row.get_text 1 = .ok p.2) lines.toList layout.toList ∧
      (∀ sql ∈ schema.toList, ∃ r, (Gen.outside.database (α := α) ":memory:").ask sql #[] = .ok r) ∧
      (∀ p ∈ layout.toList, ∃ r, (Gen.outside.database (α := α) ":memory:").ask "INSERT INTO metadata (key, value) VALUES (?1, ?2)" #[.Text (Rs.bytes p.1), .Text (Rs.bytes p.2)] = .ok r) ∧
      (∃ version, check_main_layout (Gen.outside.database (α := α) ":memory:") "" "proj.db" = .ok version) ∧
      db = .from_connection (Gen.outside.database ":memory:") .Direct := by
  unfold DatabaseContext.with_empty_structure
  dsimp only
  rw [t7d_bind]
  constructor
  · rintro ⟨_, ⟨⟩, h⟩
    rw [if_pos trivial] at h
    obtain ⟨_, ⟨⟩, h⟩ := t7d_bind.1 h
    obtain ⟨read, h0, h⟩ := t7d_bind.1 h
    obtain ⟨rows, h1, rfl⟩ := (t7d_query_map ..).1 (t7d_mapError.1 h0)
    obtain ⟨schema, h2, h⟩ := t7d_bind.1 h
    rw [if_pos trivial] at h
    obtain ⟨_, ⟨⟩, h⟩ := t7d_bind.1 h
    obtain ⟨read2, h3, h⟩ := t7d_bind.1 h
    obtain ⟨lines, h4, rfl⟩ := (t7d_query_map ..).1 (t7d_mapError.1 h3)
    obtain ⟨layout, h5, h⟩ := t7d_bind.1 h
    obtain ⟨_, ⟨⟩, h⟩ := t7d_bind.1 h
    obtain ⟨u, h6, h⟩ := t7d_bind.1 h
    obtain ⟨w, h7, h⟩ := t7d_bind.1 h
    obtain ⟨version, h8, h⟩ := t7d_bind.1 h
    cases h
    rw [← Array.forIn_toList] at h6 h7
    exact ⟨rows, lines, schema, layout, h1, (t7d_sequence ..).1 (t7d_mapError.1 h2), h4, ((t7d_sequence ..).1 (t7d_mapError.1 h5)).imp fun row p => (t7d_pair row p).1,
      (t7d_each schema.toList _ _ (t7d_run _ _) u).1 h6, (t7d_each layout.toList _ _ (t7d_insert _ _) w).1 h7, ⟨version, h8⟩, rfl⟩
  · rintro ⟨rows, lines, schema, layout, h1, h2, h4, h5, h6, h7, ⟨version, h8⟩, rfl⟩
    refine Exists.intro _ (And.intro rfl ?_)
    rw [if_pos trivial]
    have q := (t7d_query_map (Gen.outside.embedded (α := α)) _ (fun row => row.get_text 0) _).2 ⟨rows, h1, rfl⟩
    have q2 := (t7d_query_map (Gen.outside.embedded (α := α)) _ (fun row => do
      let a ← row.get_text 0
      let b ← row.get_text 1
      return (a, b)) _).2 ⟨lines, h4, rfl⟩
    refine t7d_bind.2 ⟨_, rfl, ?_⟩
    refine t7d_bind.2 ⟨_, t7d_mapError.2 q, ?_⟩
    refine t7d_bind.2 ⟨schema, t7d_mapError.2 ((t7d_sequence _ _ _).2 h2), ?_⟩
    rw [if_pos trivial]
    refine t7d_bind.2 ⟨_, rfl, ?_⟩
    refine t7d_bind.2 ⟨_, t7d_mapError.2 q2, ?_⟩
    refine t7d_bind.2 ⟨layout, t7d_mapError.2 ((t7d_sequence _ _ _).2 (h5.imp fun row p => (t7d_pair row p).2)), ?_⟩
    refine t7d_bind.2 ⟨_, rfl, ?_⟩
    refine t7d_bind.2 ⟨(), ?_, ?_⟩
    · rw [← Array.forIn_toList]
      exact (t7d_each schema.toList _ _ (t7d_run _ _) ()).2 h6
    refine t7d_bind.2 ⟨(), ?_, ?_⟩
    · rw [← Array.forIn_toList]
      exact (t7d_each layout.toList _ _ (t7d_insert _ _) ()).2 h7
    exact t7d_bind.2 ⟨version, h8, rfl⟩

end ProjModel.T7Database
