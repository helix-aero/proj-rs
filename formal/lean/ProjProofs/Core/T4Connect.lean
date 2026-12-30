import ProjProofs.Reals
import ProjModel.Gen.projdb.s02

/-! # `projdb`: the ways to a connection, the auxiliary databases and the triggers -/

namespace ProjModel.T4Connect

open Gen.projdb

variable {α : Type} [Num α]

/-- A loop whose body only runs `g` before it goes on: it ends when every `g` answers. -/
theorem t4_each {β σ ε γ : Type} (a : Array β) (g : β → Except ε γ) (h : σ → β → σ) (s r : σ) :
    (forIn a s fun x s => g x >>= fun _ => pure (ForInStep.yield (h s x))) = (.ok r : Except ε σ)
      ↔ (∀ x ∈ a, ∃ v, g x = .ok v) ∧ r = a.foldl h s := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  have : (∀ x ∈ a, ∃ v, g x = .ok v) ↔ ∀ x ∈ a.toList, ∃ v, g x = .ok v := by simp
  rw [this]
  generalize a.toList = l
  induction l generalizing s with
  | nil => constructor
           · intro h; cases h; simp
           · rintro ⟨-, rfl⟩; rfl
  | cons b l ih =>
    rw [List.forIn_cons]
    cases e : g b with
    | error x =>
      constructor
      · intro h; cases h
      · rintro ⟨h, -⟩; obtain ⟨v, q⟩ := h b (by simp); rw [e] at q; cases q
    | ok v =>
      show (forIn l (h s b) (fun x s => g x >>= fun _ => pure (ForInStep.yield (h s x))) : Except ε σ) = _ ↔ _
      refine (ih _).trans ?_
      rw [List.foldl_cons]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨v, e⟩
        · exact h1 x hx
      · rintro ⟨h1, h2⟩
        exact ⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), h2⟩

theorem t4_bind_ok {ε β γ : Type} (x : Except ε β) (k : β → Except ε γ) (r : γ) :
    (x >>= k) = .ok r ↔ ∃ v, x = .ok v ∧ k v = .ok r := by
  cases x with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨v, h, -⟩; cases h
  | ok v => constructor
            · intro h; exact ⟨v, rfl, h⟩
            · rintro ⟨w, h, h2⟩; cases h; exact h2

/-- A statement, or a batch, that SQLite takes. -/
def t4_accepts (c : Gen.outside.Connection α) (sql : String) : Prop := ∃ rows, c.ask sql #[] = .ok rows

/-- Column `i` of the answer to a query, as texts; the first error if there is one. -/
def t4_column (c : Gen.outside.Connection α) (sql : String) (i : Int) : Except Gen.outside.SqlError (Array String) :=
  c.ask sql #[] >>= fun rows => Rs.sequence (rows.map fun r => Gen.outside.Row.get_text (α := α) r i)

/-- The database attached as `alias` has a table of this name. -/
def t4_has (c : Gen.outside.Connection α) (alias' table : String) : Prop :=
  ∃ rows row name, c.ask ("SELECT name FROM " ++ alias' ++ ".sqlite_master WHERE type = 'table' AND name = ?1")
    #[.Text (Rs.bytes table)] = .ok rows ∧ rows[0]? = some row ∧ Gen.outside.Row.get_text (α := α) row 0 = .ok name

/-- The paths of `PROJ_AUX_DB`: the parts between the `:` that are not empty. -/
def t4_paths (paths : String) : Array String := (Rs.split paths (Rs.pChar ':')).filter fun p => !p.isEmpty

/-- The columns of a table, each in quotes, with a comma between two. -/
def t4_list (columns : Array String) : String := Rs.join (columns.map fun c => "\"" ++ c ++ "\"") ", "

theorem t4_batch (c : Gen.outside.Connection α) (sql : String) :
    (∃ v, c.execute_batch sql = .ok v) ↔ t4_accepts c sql := by
  unfold Gen.outside.Connection.execute_batch Gen.outside.Connection.execute t4_accepts
  cases c.ask sql #[] with
  | error e => constructor <;> rintro ⟨v, h⟩ <;> cases h
  | ok r => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => ⟨(), rfl⟩⟩

theorem t4_present (c : Gen.outside.Connection α) (alias' table : String) :
    (c.query_row ("SELECT name FROM " ++ alias' ++ ".sqlite_master WHERE type = 'table' AND name = ?1")
      #[.Text (Rs.bytes table)] fun row => Gen.outside.Row.get_text (α := α) row 0).toOption.isSome = true ↔ t4_has c alias' table := by
  unfold Gen.outside.Connection.query_row t4_has
  cases c.ask ("SELECT name FROM " ++ alias' ++ ".sqlite_master WHERE type = 'table' AND name = ?1") #[.Text (Rs.bytes table)] with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨_, _, _, h, -⟩; cases h
  | ok rows =>
    show (match Rs.getO rows 0 with | some row => _ | none => _ : Except Gen.outside.SqlError String).toOption.isSome = true ↔ _
    unfold Rs.getO
    simp only [Int.toNat_zero]
    cases e : rows[0]? with
    | none => constructor
              · intro h; cases h
              · rintro ⟨_, _, _, h, h2, -⟩; cases h; rw [e] at h2; cases h2
    | some row =>
      dsimp only
      cases q : Gen.outside.Row.get_text (α := α) row 0 with
      | error x => constructor
                   · intro h; cases h
                   · rintro ⟨_, _, _, h, h2, h3⟩; cases h; rw [e] at h2; cases h2; rw [q] at h3; cases h3
      | ok name => exact ⟨fun _ => ⟨rows, row, name, rfl, e, q⟩, fun _ => rfl⟩

theorem t4_names (ps : Array String) (s : Array String) (n : Nat) :
    (ps.toList.mapIdx fun k x => (((k + n : Nat) : Int), x)).foldl (fun s x => s.push ("aux" ++ toString x.1)) s
      = s ++ (Array.range' n ps.size).map fun k : Nat => "aux" ++ toString (k : Int) := by
  rw [← Array.length_toList]
  generalize ps.toList = l
  induction l generalizing s n with
  | nil => simp
  | cons a l ih =>
    have e : (List.mapIdx (fun k x => (((k + n : Nat) : Int), x)) (a :: l))
        = (((n : Nat) : Int), a) :: List.mapIdx (fun k x => (((k + (n + 1) : Nat) : Int), x)) l := by
      rw [List.mapIdx_cons]
      simp only [Nat.zero_add]
      congr 2
      funext k x
      rw [show k + 1 + n = k + (n + 1) by omega]
    rw [e, List.foldl_cons, ih, List.length_cons]
    apply Array.toList_inj.1
    simp [List.range'_succ]

theorem t4_attached (c : Gen.outside.Connection α) (ps r : Array String) :
    (forIn (ps.mapIdx fun k x => ((k : Int), x)) #[] fun x s =>
        c.execute_batch ("ATTACH DATABASE '" ++ Rs.replace x.2 (Rs.pChar '\'') "''" ++ "' AS " ++ ("aux" ++ toString x.1)) >>= fun _ =>
          pure (ForInStep.yield (s.push ("aux" ++ toString x.1)))) = (.ok r : Except Gen.outside.SqlError (Array String))
      ↔ (∀ (k : Nat) (h : k < ps.size), t4_accepts c
            ("ATTACH DATABASE '" ++ Rs.replace ps[k] (Rs.pChar '\'') "''" ++ "' AS " ++ ("aux" ++ toString (k : Int))))
        ∧ r = (Array.range ps.size).map fun k : Nat => "aux" ++ toString (k : Int) := by
  have e := t4_each (ps.mapIdx fun k x => ((k : Int), x)) (fun x => c.execute_batch ("ATTACH DATABASE '" ++ Rs.replace x.2 (Rs.pChar '\'') "''" ++ "' AS " ++ ("aux" ++ toString x.1)))
    (fun s x => s.push ("aux" ++ toString x.1)) #[] r
  beta_reduce at e
  refine e.trans ?_
  have n := t4_names ps #[] 0
  simp only [Nat.add_zero] at n
  rw [← Array.foldl_toList, Array.toList_mapIdx, n]
  simp only [t4_batch]
  rw [show Array.range' 0 ps.size = Array.range ps.size from Array.range_eq_range'.symm]
  refine and_congr ?_ (by simp)
  constructor
  · intro h k hk
    exact h ((k : Int), ps[k]) (Array.mem_iff_getElem.2 ⟨k, by simpa using hk, by simp⟩)
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
    have hk' : k < ps.size := by simpa using hk
    simpa using h k hk'

theorem t4_copied (c : Gen.outside.Connection α) (names : Array String) (table list : String) (u : PUnit) :
    (forIn names PUnit.unit fun a _ => if (c.query_row ("SELECT name FROM " ++ a ++ ".sqlite_master WHERE type = 'table' AND name = ?1")
            #[.Text (Rs.bytes table)] fun row => Gen.outside.Row.get_text (α := α) row 0).toOption.isSome = true then
          c.execute_batch ("INSERT OR REPLACE INTO main.\"" ++ table ++ "\" (" ++ list ++ ") SELECT " ++ list
              ++ " FROM " ++ a ++ ".\"" ++ table ++ "\"") >>= fun _ => pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)) = (.ok u : Except Gen.outside.SqlError PUnit)
      ↔ ∀ a ∈ names, t4_has c a table → t4_accepts c ("INSERT OR REPLACE INTO main.\"" ++ table ++ "\" (" ++ list ++ ") SELECT "
              ++ list ++ " FROM " ++ a ++ ".\"" ++ table ++ "\"") := by
  have e := t4_each names (fun a => if (c.query_row ("SELECT name FROM " ++ a ++ ".sqlite_master WHERE type = 'table' AND name = ?1")
            #[.Text (Rs.bytes table)] fun row => Gen.outside.Row.get_text (α := α) row 0).toOption.isSome = true then
          c.execute_batch ("INSERT OR REPLACE INTO main.\"" ++ table ++ "\" (" ++ list ++ ") SELECT " ++ list
              ++ " FROM " ++ a ++ ".\"" ++ table ++ "\"") else .ok ()) (fun _ _ => PUnit.unit) PUnit.unit u
  beta_reduce at e
  refine Iff.trans (Eq.to_iff (congrArg (· = _) (congrArg (forIn names PUnit.unit) ?_))) (e.trans ?_)
  · funext a s
    split_ifs <;> rfl
  · refine (and_iff_left rfl).trans (forall₂_congr fun a _ => ?_)
    have q := t4_present c a table
    by_cases h : t4_has c a table
    · rw [if_pos (q.2 h), t4_batch]
      exact ⟨fun x _ => x, fun x => x h⟩
    · rw [if_neg (fun x => h (q.1 x))]
      exact ⟨fun _ x => absurd x h, fun _ => ⟨(), rfl⟩⟩

/-- When `attach_aux` answers: either `PROJ_AUX_DB` is not set, or every path of it is attached, as `aux0`, `aux1` and so on
with its quotes doubled, and then every table of the main database but `metadata` receives, from each attached database that
has a table of that name, the statement that replaces its rows, with the columns of the main table. One refusal and there is
no answer. -/
theorem t4_attach_aux (c : Gen.outside.Connection α) :
    attach_aux c = .ok () ↔ Gen.outside.environment (α := α) "PROJ_AUX_DB" = none ∨
      ∃ paths tables, Gen.outside.environment (α := α) "PROJ_AUX_DB" = some paths
        ∧ (∀ (k : Nat) (h : k < (t4_paths paths).size), t4_accepts c
            ("ATTACH DATABASE '" ++ Rs.replace (t4_paths paths)[k] (Rs.pChar '\'') "''" ++ "' AS " ++ ("aux" ++ toString (k : Int))))
        ∧ t4_column c "SELECT name FROM main.sqlite_master WHERE type = 'table' AND name NOT LIKE 'sqlite_%'" 0 = .ok tables
        ∧ ∀ table ∈ tables, table ≠ "metadata" → ∃ columns,
          t4_column c ("PRAGMA main.table_info(\"" ++ table ++ "\")") 1 = .ok columns
          ∧ ∀ k : Nat, k < (t4_paths paths).size → t4_has c ("aux" ++ toString (k : Int)) table → t4_accepts c
            ("INSERT OR REPLACE INTO main.\"" ++ table ++ "\" (" ++ t4_list columns ++ ") SELECT " ++ t4_list columns
              ++ " FROM " ++ ("aux" ++ toString (k : Int)) ++ ".\"" ++ table ++ "\"") := by
  unfold attach_aux
  dsimp only
  have va : Gen.outside.var (α := α) "PROJ_AUX_DB" = match Gen.outside.environment (α := α) "PROJ_AUX_DB" with
      | some t => .ok t
      | none => .error () := rfl
  have sep : (if false = true then ';' else ':') = ':' := rfl
  rw [va, sep]
  cases Gen.outside.environment (α := α) "PROJ_AUX_DB" with
  | none => exact iff_of_true rfl (.inl rfl)
  | some paths =>
  have col : ∀ sql i (k : Array String → Except Gen.outside.SqlError PUnit),
      (c.prepare sql >>= fun s => s.query_map #[] (fun row => Gen.outside.Row.get_text (α := α) row i) >>= fun r =>
        Rs.sequence r >>= k) = (t4_column c sql i >>= k) := by
    intro sql i k
    unfold t4_column Gen.outside.Connection.prepare Gen.outside.Statement.query_map
    show ((c.ask sql #[] >>= fun rows => pure (rows.map fun r => Gen.outside.Row.get_text (α := α) r i)) >>= _) = _
    cases c.ask sql #[] <;> rfl
  have order : ∀ tables : Array String, ∀ t, t ∈ (tables.filter (fun t => decide (t ≠ "metadata") && decide (t ≠ "usage"))
      ++ tables.filter fun t => decide (t = "usage")) ↔ t ∈ tables ∧ t ≠ "metadata" := by
    intro tables t
    simp only [Array.mem_append, Array.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h, h1, -⟩ | ⟨h, rfl⟩)
      · exact ⟨h, h1⟩
      · exact ⟨h, by decide⟩
    · rintro ⟨h, h1⟩
      by_cases u : t = "usage"
      · exact .inr ⟨h, u⟩
      · exact .inl ⟨h, h1, u⟩
  have outer : ∀ (names : Array String) (tables : Array String), (forIn (tables.filter (fun t => decide (t ≠ "metadata") && decide (t ≠ "usage"))
      ++ tables.filter fun t => decide (t = "usage")) PUnit.unit fun table _ =>
        c.prepare ("PRAGMA main.table_info(\"" ++ table ++ "\")") >>= fun s =>
          s.query_map #[] (fun row => Gen.outside.Row.get_text (α := α) row 1) >>= fun r => Rs.sequence r >>= fun columns =>
            (forIn names PUnit.unit fun a _ => if (c.query_row ("SELECT name FROM " ++ a ++ ".sqlite_master WHERE type = 'table' AND name = ?1")
                #[.Text (Rs.bytes table)] fun row => Gen.outside.Row.get_text (α := α) row 0).toOption.isSome = true then
              c.execute_batch ("INSERT OR REPLACE INTO main.\"" ++ table ++ "\" (" ++ t4_list columns ++ ") SELECT " ++ t4_list columns
                  ++ " FROM " ++ a ++ ".\"" ++ table ++ "\"") >>= fun _ => pure (ForInStep.yield PUnit.unit)
              else pure (ForInStep.yield PUnit.unit)) >>= fun _ => pure (ForInStep.yield PUnit.unit))
        = (.ok PUnit.unit : Except Gen.outside.SqlError PUnit)
      ↔ ∀ t ∈ tables, t ≠ "metadata" → ∃ columns, t4_column c ("PRAGMA main.table_info(\"" ++ t ++ "\")") 1 = .ok columns
        ∧ ∀ a ∈ names, t4_has c a t → t4_accepts c ("INSERT OR REPLACE INTO main.\"" ++ t ++ "\" (" ++ t4_list columns ++ ") SELECT "
              ++ t4_list columns ++ " FROM " ++ a ++ ".\"" ++ t ++ "\"") := by
    intro names tables
    have e := t4_each (ε := Gen.outside.SqlError) (tables.filter (fun t => decide (t ≠ "metadata") && decide (t ≠ "usage"))
      ++ tables.filter fun t => decide (t = "usage")) (fun table => t4_column c ("PRAGMA main.table_info(\"" ++ table ++ "\")") 1 >>= fun columns =>
            (forIn names PUnit.unit fun a _ => if (c.query_row ("SELECT name FROM " ++ a ++ ".sqlite_master WHERE type = 'table' AND name = ?1")
                #[.Text (Rs.bytes table)] fun row => Gen.outside.Row.get_text (α := α) row 0).toOption.isSome = true then
              c.execute_batch ("INSERT OR REPLACE INTO main.\"" ++ table ++ "\" (" ++ t4_list columns ++ ") SELECT " ++ t4_list columns
                  ++ " FROM " ++ a ++ ".\"" ++ table ++ "\"") >>= fun _ => pure (ForInStep.yield PUnit.unit)
              else pure (ForInStep.yield PUnit.unit) : Except Gen.outside.SqlError PUnit)) (fun _ _ => PUnit.unit) PUnit.unit PUnit.unit
    beta_reduce at e
    refine Iff.trans (Eq.to_iff (congrArg (· = _) (congrArg (forIn _ PUnit.unit) ?_))) (e.trans ?_)
    · funext table s
      unfold t4_column Gen.outside.Connection.prepare Gen.outside.Statement.query_map
      show ((c.ask _ #[] >>= fun rows => pure (rows.map fun r => Gen.outside.Row.get_text (α := α) r 1)) >>= _) = _
      cases c.ask ("PRAGMA main.table_info(\"" ++ table ++ "\")") #[] with
      | error e => rfl
      | ok rows =>
        show (Rs.sequence (rows.map fun r => Gen.outside.Row.get_text (α := α) r 1) >>= _) = ((Rs.sequence (rows.map fun r => Gen.outside.Row.get_text (α := α) r 1) >>= _) >>= _)
        cases Rs.sequence (rows.map fun r => Gen.outside.Row.get_text (α := α) r 1) <;> rfl
    · refine (and_iff_left rfl).trans ?_
      constructor
      · intro h t ht hm
        obtain ⟨v, h⟩ := h t ((order tables t).2 ⟨ht, hm⟩)
        obtain ⟨columns, h1, h⟩ := (t4_bind_ok _ _ _).1 h
        exact ⟨columns, h1, (t4_copied c names t (t4_list columns) v).1 h⟩
      · intro h t ht
        obtain ⟨columns, h1, h⟩ := h t ((order tables t).1 ht).1 ((order tables t).1 ht).2
        exact ⟨PUnit.unit, (t4_bind_ok _ _ _).2 ⟨columns, h1, (t4_copied c names t (t4_list columns) PUnit.unit).2 h⟩⟩
  have names : ∀ (n : Nat) (P : String → Prop), (∀ a ∈ (Array.range n).map (fun k : Nat => "aux" ++ toString (k : Int)), P a)
      ↔ ∀ k : Nat, k < n → P ("aux" ++ toString (k : Int)) := by
    intro n P; simp
  refine (t4_bind_ok _ _ _).trans ?_
  constructor
  · rintro ⟨ns, h1, h⟩
    obtain ⟨h6, rfl⟩ := (t4_attached c (t4_paths paths) ns).1 h1
    rw [col] at h
    obtain ⟨tables, h2, h⟩ := (t4_bind_ok _ _ _).1 h
    obtain ⟨u, h3, -⟩ := (t4_bind_ok _ _ _).1 h
    refine .inr ⟨paths, tables, rfl, h6, h2, fun t ht hm => ?_⟩
    obtain ⟨columns, h4, h5⟩ := (outer _ tables).1 h3 t ht hm
    exact ⟨columns, h4, (names _ _).1 h5⟩
  · rintro (h | ⟨paths', tables, h, h1, h2, h3⟩)
    · cases h
    cases h
    refine ⟨_, (t4_attached c (t4_paths paths) _).2 ⟨h1, rfl⟩, ?_⟩
    rw [col]
    refine (t4_bind_ok _ _ _).2 ⟨tables, h2, (t4_bind_ok _ _ _).2 ⟨PUnit.unit, (outer _ tables).2 fun t ht hm => ?_, rfl⟩⟩
    obtain ⟨columns, h4, h5⟩ := h3 t ht hm
    exact ⟨columns, h4, (names _ _).2 h5⟩

end ProjModel.T4Connect
