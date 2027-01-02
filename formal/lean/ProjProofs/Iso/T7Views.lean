import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s01

/-! # `iso19111::factory`: auxiliary databases, attached and joined to the main one by views -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ProjModel.T7Views

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem t7_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {r : γ} : (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => (by cases h; exact h')⟩

private theorem t7_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} : Except.mapError f x = .ok v ↔ x = .ok v := by
  cases x with
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | ok a => exact ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩

private theorem t7_batch (conn : Gen.outside.Connection α) (sql : String) (u : Unit) : conn.execute_batch sql = .ok u ↔ ∃ rows, conn.ask sql #[] = .ok rows := by
  unfold Gen.outside.Connection.execute_batch Gen.outside.Connection.execute
  cases conn.ask sql #[] with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  | ok a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩

private theorem t7_sequence {ε β γ : Type} (f : β → Except ε γ) (a : Array β) (out : Array γ) :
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

private theorem t7_query_map {T : Type} [Inhabited T] (conn : Gen.outside.Connection α) (sql : String) (read : Gen.outside.Row α → Except Gen.outside.SqlError T)
    (out : Array (Except Gen.outside.SqlError T)) :
    Gen.outside.Statement.query_map ({ base := conn, sql := sql } : Gen.outside.Statement α) #[] read = .ok out ↔ ∃ rows, conn.ask sql #[] = .ok rows ∧ out = rows.map read := by
  unfold Gen.outside.Statement.query_map
  dsimp only
  rw [t7_bind]
  exact exists_congr fun rows => and_congr_right fun _ => ⟨fun h => by cases h; rfl, fun h => by rw [h]; rfl⟩

/-- A loop that writes nothing down goes to its end exactly when no round fails. -/
private theorem t7_each {ε β : Type} (a : List β) (f : β → Unit → Except ε (ForInStep Unit)) (P : β → Prop)
    (h : ∀ x t, f x () = .ok t ↔ t = .yield () ∧ P x) (r : Unit) : forIn a () f = .ok r ↔ ∀ x ∈ a, P x := by
  induction a with
  | nil => exact ⟨fun _ => by simp, fun _ => rfl⟩
  | cons x l ih =>
    rw [List.forIn_cons, t7_bind, List.forall_mem_cons]
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨rfl, hx⟩ := (h x t).1 h1
      exact ⟨hx, ih.1 h2⟩
    · rintro ⟨hx, hl⟩
      exact ⟨_, (h x _).2 ⟨rfl, hx⟩, ih.2 hl⟩

/-- Attaching a file is one statement, with the path as its parameter: it succeeds exactly when the connection takes that statement, and its error names the file and the reason. -/
theorem t7_attach (conn : Gen.outside.Connection α) (schema path : String) :
    (attach conn schema path = .ok () ↔ ∃ rows, conn.ask ("ATTACH DATABASE ? AS " ++ schema) #[.Text (Rs.bytes path)] = .ok rows) ∧
      ∀ error, conn.ask ("ATTACH DATABASE ? AS " ++ schema) #[.Text (Rs.bytes path)] = .error error →
        attach conn schema path = .error (.Sql ("Open of " ++ path ++ " failed: " ++ error.to_string (α := α))) := by
  have key : attach conn schema path = ((conn.ask ("ATTACH DATABASE ? AS " ++ schema) #[.Text (Rs.bytes path)]).map fun _ => ()).mapError fun error =>
      .Sql ("Open of " ++ path ++ " failed: " ++ error.to_string (α := α)) := by
    unfold attach Gen.outside.Connection.execute
    dsimp only
    cases conn.ask ("ATTACH DATABASE ? AS " ++ schema) #[.Text (Rs.bytes path)] <;> rfl
  rw [key]
  constructor
  · cases conn.ask ("ATTACH DATABASE ? AS " ++ schema) #[.Text (Rs.bytes path)] <;> simp [Except.map, Except.mapError]
  · intro error h; rw [h]; rfl

/-- An auxiliary database is taken exactly when it has no table of metadata, or one without a version, or one whose version is the one of the main database, major and minor. -/
theorem t7_check_auxiliary_layout (conn : Gen.outside.Connection α) (schema path main_path : String) (main : Layout) :
    check_auxiliary_layout conn schema path main_path main = .ok () ↔
      ∃ tables : ℤ, conn.query_row ("SELECT COUNT(*) FROM " ++ schema ++ ".sqlite_master WHERE name = 'metadata'") #[] (fun row => row.get_int 0) = .ok tables ∧
        (tables = 0 ∨ ∃ rows, layout_rows conn (schema ++ ".") = .ok rows ∧ (rows = #[] ∨ layout_from_rows (α := α) rows path = .ok main)) := by
  unfold check_auxiliary_layout
  rw [t7_bind]
  refine exists_congr fun tables => and_congr t7_mapError ?_
  dsimp only
  by_cases h : tables = 0
  · rw [if_pos h]; exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · rw [if_neg h, or_iff_right h]
    show (layout_rows conn (schema ++ ".") >>= _) = _ ↔ _
    rw [t7_bind]
    refine exists_congr fun rows => and_congr_right fun _ => ?_
    by_cases e : rows = #[]
    · rw [if_pos (by simp [e])]; exact ⟨fun _ => .inl e, fun _ => rfl⟩
    · rw [if_neg (by simpa using e), or_iff_right e]
      show (layout_from_rows (α := α) rows path >>= _) = _ ↔ _
      rw [t7_bind]
      constructor
      · rintro ⟨layout, h1, h2⟩
        by_cases c : layout = main
        · rw [h1, c]
        · rw [if_pos c] at h2; cases h2
      · intro h1
        exact ⟨main, h1, by rw [if_neg (by simp)]; rfl⟩

/-- The view that stands for the table `name` with the columns `names` in `databases` databases. -/
def t7View (α : Type) [Num α] (name : String) (names : Array String) (databases : ℤ) : String :=
  let columns := Rs.join (names.map (quote_identifier (α := α))) ", "
  "CREATE TEMP VIEW " ++ quote_identifier (α := α) name ++ " AS " ++ (if name = "conversion_method" then " UNION " else " UNION ALL ").intercalate
    ((List.range databases.toNat).map fun k : ℕ => "SELECT " ++ columns ++ " FROM db_" ++ toString (k : ℤ) ++ "." ++ quote_identifier (α := α) name)

private theorem t7_selects (conn : Gen.outside.Connection α) (databases : ℤ) (hd : 0 ≤ databases) (base sep : String) (part : ℤ → String) :
    forIn (m := Except FactoryError) (Rs.rangeI 0 databases) (base, true) (fun index (s : String × Bool) =>
      if (conn.prepare (part index ++ " LIMIT 0")).toOption.isNone = true then pure (ForInStep.yield (s.1, s.2))
      else if ¬ s.2 = true then pure (ForInStep.yield (s.1 ++ sep ++ part index, false))
      else pure (ForInStep.yield (s.1 ++ part index, false))) =
      .ok (base ++ sep.intercalate ((List.range databases.toNat).map fun k : ℕ => part (k : ℤ)), decide (databases = 0)) := by
  obtain ⟨r, h1, h2⟩ := LotC.range_ok (ε := FactoryError) 0 databases hd (base, true) (fun index (s : String × Bool) =>
      if (conn.prepare (part index ++ " LIMIT 0")).toOption.isNone = true then pure (ForInStep.yield (s.1, s.2))
      else if ¬ s.2 = true then pure (ForInStep.yield (s.1 ++ sep ++ part index, false))
      else pure (ForInStep.yield (s.1 ++ part index, false)))
    (fun i s => s = (base ++ sep.intercalate ((List.range i.toNat).map fun k : ℕ => part (k : ℤ)), decide (i = 0))) (by simp) (by
      rintro i s h0 hi rfl
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      rw [if_neg (by simp [Gen.outside.Connection.prepare, Except.toOption])]
      have e : ((n : ℤ) + 1).toNat = n + 1 := by omega
      have ne : decide ((n : ℤ) + 1 = 0) = false := by simp; omega
      rcases Nat.eq_zero_or_pos n with rfl | pos
      · rw [if_neg (by simp)]
        exact ⟨_, rfl, by simp⟩
      · rw [if_pos (by simp; omega)]
        refine ⟨_, rfl, ?_⟩
        rw [e, ne, List.range_succ, List.map_append, List.map_singleton, String.intercalate_append_of_ne_nil (by simp; omega) (by simp), String.intercalate_singleton]
        simp [String.append_assoc])
  rw [h1, h2]

private theorem t7_object (conn : Gen.outside.Connection α) (databases : ℤ) (hd : 0 ≤ databases) (x : String × String × String) (t : ForInStep Unit) :
    (if x.2.1 ≠ "table" then do
        Except.mapError (db_error (α := α)) (conn.execute_batch (Rs.replace x.2.2 (Rs.pStr "CREATE VIEW") "CREATE TEMP VIEW"))
        pure (ForInStep.yield ())
      else
        if True then do
          let t13 ← Except.mapError (db_error (α := α)) (conn.prepare ("PRAGMA db_0.table_info(" ++ quote_identifier (α := α) x.1 ++ ")"))
          let t14 ← Except.mapError (db_error (α := α)) (t13.query_map #[] fun row => row.get_text 1)
          let t15 ← Except.mapError (db_error (α := α)) (Rs.sequence t14)
          let __s ← forIn (Rs.rangeI 0 databases) ("CREATE TEMP VIEW " ++ quote_identifier (α := α) x.1 ++ " AS ", true) fun index (__s : String × Bool) =>
              if (conn.prepare (("SELECT " ++ Rs.join (Array.map (fun column => quote_identifier (α := α) column) t15) ", " ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1) ++ " LIMIT 0")).toOption.isNone = true then pure (ForInStep.yield (__s.1, __s.2))
              else if ¬ __s.2 = true then pure (ForInStep.yield ((__s.1 ++ if x.1 = "conversion_method" then " UNION " else " UNION ALL ") ++ ("SELECT " ++ Rs.join (Array.map (fun column => quote_identifier (α := α) column) t15) ", " ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1), false))
              else pure (ForInStep.yield (__s.1 ++ ("SELECT " ++ Rs.join (Array.map (fun column => quote_identifier (α := α) column) t15) ", " ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1), false))
          Except.mapError (db_error (α := α)) (conn.execute_batch __s.1)
          pure (ForInStep.yield ())
        else do
          let __s ← forIn (Rs.rangeI 0 databases) ("CREATE TEMP VIEW " ++ quote_identifier (α := α) x.1 ++ " AS ", true) fun index (__s : String × Bool) =>
              if (conn.prepare (("SELECT " ++ default ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1) ++ " LIMIT 0")).toOption.isNone = true then pure (ForInStep.yield (__s.1, __s.2))
              else if ¬ __s.2 = true then pure (ForInStep.yield ((__s.1 ++ if x.1 = "conversion_method" then " UNION " else " UNION ALL ") ++ ("SELECT " ++ default ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1), false))
              else pure (ForInStep.yield (__s.1 ++ ("SELECT " ++ default ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1), false))
          Except.mapError (db_error (α := α)) (conn.execute_batch __s.1)
          pure (ForInStep.yield ()) : Except FactoryError (ForInStep Unit)) = .ok t ↔ t = .yield () ∧
      (x.2.1 ≠ "table" → ∃ r, conn.ask (Rs.replace x.2.2 (Rs.pStr "CREATE VIEW") "CREATE TEMP VIEW") #[] = .ok r) ∧
      (x.2.1 = "table" → ∃ (columns : Array (Gen.outside.Row α)) (names : Array String),
        conn.ask ("PRAGMA db_0.table_info(" ++ quote_identifier (α := α) x.1 ++ ")") #[] = .ok columns ∧
        List.Forall₂ (fun (row : Gen.outside.Row α) name => row.get_text 1 = .ok name) columns.toList names.toList ∧
        ∃ r, conn.ask (t7View α x.1 names databases) #[] = .ok r) := by
  by_cases k : x.2.1 = "table"
  · rw [if_neg (by simpa using k), if_pos trivial]
    simp only [k, ne_eq, not_true_eq_false, false_implies, true_and, true_implies]
    constructor
    · intro h
      obtain ⟨_, ⟨⟩, h⟩ := t7_bind.1 h
      obtain ⟨read, h0, h⟩ := t7_bind.1 h
      obtain ⟨rows, h1, rfl⟩ := (t7_query_map ..).1 (t7_mapError.1 h0)
      obtain ⟨names, h2, h⟩ := t7_bind.1 h
      have h2 := (t7_sequence ..).1 (t7_mapError.1 h2)
      obtain ⟨s, h3, h⟩ := t7_bind.1 h
      have h3 := h3.symm.trans (t7_selects conn databases hd _ _ fun index => "SELECT " ++ Rs.join (names.map (quote_identifier (α := α))) ", " ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1)
      cases h3
      obtain ⟨_, h4, h⟩ := t7_bind.1 h
      cases h
      exact ⟨rfl, rows, names, h1, h2, (t7_batch ..).1 (t7_mapError.1 h4)⟩
    · rintro ⟨rfl, rows, names, h1, h2, h3⟩
      refine t7_bind.2 ⟨_, rfl, t7_bind.2 ⟨_, t7_mapError.2 ((t7_query_map ..).2 ⟨rows, h1, rfl⟩), t7_bind.2 ⟨names, t7_mapError.2 ((t7_sequence ..).2 h2), t7_bind.2 ⟨_,
        t7_selects conn databases hd _ _ fun index => "SELECT " ++ Rs.join (names.map (quote_identifier (α := α))) ", " ++ " FROM db_" ++ toString index ++ "." ++ quote_identifier (α := α) x.1,
        t7_bind.2 ⟨(), t7_mapError.2 ((t7_batch ..).2 h3), rfl⟩⟩⟩⟩⟩
  · rw [if_pos k]
    simp only [k, ne_eq, not_false_eq_true, true_implies, false_implies, and_true]
    rw [t7_bind]
    constructor
    · rintro ⟨u, h1, h2⟩
      cases h2
      exact ⟨rfl, (t7_batch ..).1 (t7_mapError.1 h1)⟩
    · rintro ⟨rfl, h⟩
      exact ⟨(), t7_mapError.2 ((t7_batch ..).2 h), rfl⟩

/-- The views are made exactly when: the tables and the views of the main database can be read, each with its name, its kind and its text; for each object that is not a table, its text is
run as the one of a temporary view; and for each table, its columns are read and the view is made that takes these columns, quoted, from the table of this name in every database, the main
one first. The parts are joined by UNION ALL, but by UNION for the table of the conversion methods. -/
theorem t7_create_temp_views (conn : Gen.outside.Connection α) (databases : ℤ) (hd : 0 ≤ databases) :
    create_temp_views conn databases = .ok () ↔
      ∃ (rows : Array (Gen.outside.Row α)) (objects : Array (String × String × String)),
        conn.ask "SELECT name, type, sql FROM db_0.sqlite_master WHERE type IN ('table', 'view') AND name NOT LIKE 'sqlite_stat%' ORDER BY rowid" #[] = .ok rows ∧
        List.Forall₂ (fun row (o : String × String × String) => row.get_text 0 = .ok o.1 ∧ row.get_text 1 = .ok o.2.1 ∧ row.get_text 2 = .ok o.2.2) rows.toList objects.toList ∧
        ∀ o ∈ objects.toList,
          (o.2.1 ≠ "table" → ∃ r, conn.ask (Rs.replace o.2.2 (Rs.pStr "CREATE VIEW") "CREATE TEMP VIEW") #[] = .ok r) ∧
          (o.2.1 = "table" → ∃ (columns : Array (Gen.outside.Row α)) (names : Array String),
            conn.ask ("PRAGMA db_0.table_info(" ++ quote_identifier (α := α) o.1 ++ ")") #[] = .ok columns ∧
            List.Forall₂ (fun (row : Gen.outside.Row α) name => row.get_text 1 = .ok name) columns.toList names.toList ∧
            ∃ r, conn.ask (t7View α o.1 names databases) #[] = .ok r) := by
  have read3 (row : Gen.outside.Row α) (o : String × String × String) : (do
      let a ← row.get_text 0
      let b ← row.get_text 1
      let c ← row.get_text 2
      return (a, b, c) : Except Gen.outside.SqlError (String × String × String)) = .ok o ↔ row.get_text 0 = .ok o.1 ∧ row.get_text 1 = .ok o.2.1 ∧ row.get_text 2 = .ok o.2.2 := by
    obtain ⟨a, b, c⟩ := o
    cases row.get_text 0 <;> cases row.get_text 1 <;> cases row.get_text 2 <;> simp [bind, Except.bind, pure, Except.pure]
  unfold create_temp_views
  dsimp only
  rw [if_pos trivial]
  rw [t7_bind]
  constructor
  · rintro ⟨_, ⟨⟩, h⟩
    obtain ⟨read, h0, h⟩ := t7_bind.1 h
    obtain ⟨rows, h1, rfl⟩ := (t7_query_map ..).1 (t7_mapError.1 h0)
    obtain ⟨objects, h2, h⟩ := t7_bind.1 h
    have h2 := (t7_sequence ..).1 (t7_mapError.1 h2)
    obtain ⟨u, h3, _⟩ := t7_bind.1 h
    rw [← Array.forIn_toList] at h3
    exact ⟨rows, objects, h1, h2.imp fun row o => (read3 row o).1, (t7_each objects.toList _ _ (t7_object conn databases hd) u).1 h3⟩
  · rintro ⟨rows, objects, h1, h2, h3⟩
    refine Exists.intro _ (And.intro rfl ?_)
    have q := (t7_query_map conn _ (fun row => do
      let a ← row.get_text 0
      let b ← row.get_text 1
      let c ← row.get_text 2
      return (a, b, c)) _).2 ⟨rows, h1, rfl⟩
    refine t7_bind.2 ⟨_, t7_mapError.2 q, ?_⟩
    refine t7_bind.2 ⟨objects, t7_mapError.2 ((t7_sequence _ _ _).2 (h2.imp fun row o => (read3 row o).2)), ?_⟩
    refine t7_bind.2 ⟨(), ?_, rfl⟩
    rw [← Array.forIn_toList]
    exact (t7_each objects.toList _ _ (t7_object conn databases hd) ()).2 h3

end ProjModel.T7Views
