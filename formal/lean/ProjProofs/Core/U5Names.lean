import ProjProofs.LemmasC
import ProjModel.Gen.network.s02

/-! # `network`: the names of a grid that `proj.db` gives -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Names

open LotC Gen.network

variable {α : Type} [Num α]

/-- The first row `proj.db` gives to `sql` for this name; the rows come from the outside. -/
def u5_row (sql name : String) : Option (Gen.outside.Row α) :=
  match (Gen.outside.embedded (α := α)).ask sql #[.Text (Rs.bytes name)] with
  | .ok rows => rows[0]?
  | .error _ => none

private theorem u5_query {T : Type} [Inhabited T] (sql name : String) (read : Gen.outside.Row α → Except Gen.outside.SqlError T) (v : T) :
    (Gen.outside.Statement.query_row (α := α) ⟨Gen.outside.embedded (α := α), sql⟩ #[.Text (Rs.bytes name)] read).toOption = some v ↔
      ∃ row, u5_row (α := α) sql name = some row ∧ read row = .ok v := by
  unfold Gen.outside.Statement.query_row Gen.outside.Connection.query_row u5_row
  dsimp only
  cases (Gen.outside.embedded (α := α)).ask sql #[.Text (Rs.bytes name)] with
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | ok rows =>
    show ((match rows[0]? with | some row => read row | none => throw _ : Except Gen.outside.SqlError T)).toOption = some v ↔ _
    dsimp only
    cases rows[0]? with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h, _⟩; cases h
    | some row =>
      constructor
      · intro h
        refine ⟨row, rfl, ?_⟩
        dsimp only at h
        cases e : read row with
        | ok w => rw [e] at h; cases h; rfl
        | error w => rw [e] at h; cases h
      · rintro ⟨_, h, k⟩; cases h; dsimp only; rw [k]; rfl

private theorem u5_db {T : Type} [Inhabited T] (body : Gen.outside.Connection α → Except Gen.outside.SqlError T) :
    (Gen.projdb.with_db (α := α) body).toOption = (body (Gen.outside.embedded (α := α))).toOption := by
  unfold Gen.projdb.with_db
  cases body (Gen.outside.embedded (α := α)) <;> rfl

private theorem u5_eq {β : Type} {a b : Option β} (h : ∀ v, a = some v ↔ b = some v) : a = b := Option.ext h

/-- The address of a grid that can be had alone: exactly the text of the first row `proj.db` has for this name, new or old, when the row says that it
is a direct download and the text is not empty. The function as written and the one the model runs give the same. -/
theorem u5_direct_url (name url : String) :
    (direct_url_written (α := α) name = some url ↔
      ∃ row, u5_row (α := α) "SELECT url, direct_download FROM grid_alternatives WHERE proj_grid_name = ?1 OR old_proj_grid_name = ?1 LIMIT 1" name = some row ∧
        row.get_text_opt (α := α) 0 = .ok (some url) ∧ row.get_int_opt (α := α) 1 = .ok (some 1) ∧ url ≠ "") ∧
    direct_url_written (α := α) name = direct_url (α := α) name := by
  have key : ∀ url, direct_url_written (α := α) name = some url ↔
      ∃ row, u5_row (α := α) "SELECT url, direct_download FROM grid_alternatives WHERE proj_grid_name = ?1 OR old_proj_grid_name = ?1 LIMIT 1" name = some row ∧
        row.get_text_opt (α := α) 0 = .ok (some url) ∧ row.get_int_opt (α := α) 1 = .ok (some 1) ∧ url ≠ "" := by
    intro url
    unfold direct_url_written
    rw [u5_db]
    refine Option.bind_eq_some_iff.trans ?_
    constructor
    · rintro ⟨⟨u, d⟩, h1, h2⟩
      obtain ⟨row, r1, r2⟩ := (u5_query _ _ _ _).1 h1
      obtain ⟨u', r3, r2⟩ := bind_eq_ok r2
      obtain ⟨d', r4, r2⟩ := bind_eq_ok r2
      cases r2
      dsimp only at h2
      split at h2
      · next hd =>
        rw [Option.filter_eq_some_iff] at h2
        exact ⟨row, r1, by rw [r3, h2.1], by rw [r4, hd], by simpa using h2.2⟩
      · cases h2
    · rintro ⟨row, r1, r3, r4, r5⟩
      refine ⟨(some url, some 1), (u5_query _ _ _ _).2 ⟨row, r1, ?_⟩, ?_⟩
      · rw [r3, r4]; rfl
      · dsimp only
        rw [ite_eq_left rfl, Option.filter_eq_some_iff]
        exact ⟨rfl, by simpa using r5⟩
  refine ⟨key url, u5_eq fun u => (key u).trans ?_⟩
  unfold direct_url
  dsimp only
  constructor
  · rintro ⟨row, r1, r3, r4, r5⟩
    refine Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨some u, (u5_query _ _ _ _).2 ⟨row, r1, r3⟩,
      Option.bind_eq_some_iff.2 ⟨some 1, (u5_query _ _ _ _).2 ⟨row, r1, r4⟩, ?_⟩⟩⟩
    rw [ite_eq_left rfl, Option.filter_eq_some_iff]
    exact ⟨rfl, by simpa using r5⟩
  · intro h
    obtain ⟨st, h0, h⟩ := Option.bind_eq_some_iff.1 h
    cases h0
    obtain ⟨u', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d', h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨row, r1, r3⟩ := (u5_query _ _ _ _).1 h1
    obtain ⟨row', r1', r4⟩ := (u5_query _ _ _ _).1 h2
    rw [r1] at r1'; cases r1'
    split at h
    · next hd =>
      rw [Option.filter_eq_some_iff] at h
      exact ⟨row, r1, by rw [r3, h.1], by rw [r4, hd], by simpa using h.2⟩
    · cases h

/-- The old name of a grid is looked up for a plain name with `.tif` only, and is the one of the first row for this name, when it has one that is not
empty. The function as written and the one the model runs give the same. -/
theorem u5_old_grid_filename (name old : String) :
    (old_grid_filename_written (α := α) name = some old ↔ plain_name (α := α) name = true ∧ Rs.contains name (Rs.pStr ".tif") = true ∧
      ∃ row, u5_row (α := α) "SELECT old_proj_grid_name FROM grid_alternatives WHERE proj_grid_name = ?1" name = some row ∧
        row.get_text_opt (α := α) 0 = .ok (some old) ∧ old ≠ "") ∧
    old_grid_filename_written (α := α) name = old_grid_filename (α := α) name := by
  have key : ∀ old, old_grid_filename_written (α := α) name = some old ↔ plain_name (α := α) name = true ∧ Rs.contains name (Rs.pStr ".tif") = true ∧
      ∃ row, u5_row (α := α) "SELECT old_proj_grid_name FROM grid_alternatives WHERE proj_grid_name = ?1" name = some row ∧
        row.get_text_opt (α := α) 0 = .ok (some old) ∧ old ≠ "" := by
    intro old
    unfold old_grid_filename_written
    simp only [id_run, id_pure]
    by_cases h : (¬ plain_name (α := α) name = true) ∨ ¬ Rs.contains name (Rs.pStr ".tif") = true
    · rw [ite_eq_left h]
      constructor
      · intro k; cases k
      · rintro ⟨a, b, _⟩; exact absurd h (by tauto)
    · rw [ite_eq_right h, u5_db, Option.filter_eq_some_iff]
      rw [not_or, not_not, not_not] at h
      constructor
      · rintro ⟨h1, h2⟩
        rw [Option.join_eq_some_iff] at h1
        obtain ⟨row, r1, r2⟩ := (u5_query _ _ _ _).1 h1
        exact ⟨h.1, h.2, row, r1, r2, by simpa using h2⟩
      · rintro ⟨_, _, row, r1, r2, r3⟩
        exact ⟨Option.join_eq_some_iff.2 ((u5_query _ _ _ _).2 ⟨row, r1, r2⟩), by simpa using r3⟩
  refine ⟨key old, u5_eq fun u => (key u).trans ?_⟩
  unfold old_grid_filename
  by_cases h : (¬ plain_name (α := α) name = true) ∨ ¬ Rs.contains name (Rs.pStr ".tif") = true
  · rw [ite_eq_left h]
    constructor
    · rintro ⟨a, b, _⟩; exact absurd h (by tauto)
    · intro k; cases k
  · rw [ite_eq_right h]
    rw [not_or, not_not, not_not] at h
    constructor
    · rintro ⟨_, _, row, r1, r2, r3⟩
      refine Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨some u, (u5_query _ _ _ _).2 ⟨row, r1, r2⟩, ?_⟩⟩
      rw [Option.filter_eq_some_iff]; exact ⟨rfl, by simpa using r3⟩
    · intro k
      obtain ⟨st, h0, k⟩ := Option.bind_eq_some_iff.1 k
      cases h0
      obtain ⟨u', h1, k⟩ := Option.bind_eq_some_iff.1 k
      obtain ⟨row, r1, r2⟩ := (u5_query _ _ _ _).1 h1
      rw [Option.filter_eq_some_iff] at k
      exact ⟨h.1, h.2, row, r1, by rw [r2, k.1], by simpa using k.2⟩

/-- The new name of a grid is looked up for a short name without `.tif` only, and is the one of the first row for this old name. The function as written
and the one the model runs give the same. -/
theorem u5_proj_grid_filename (name new : String) :
    (proj_grid_filename_written (α := α) name = some new ↔ bare_short_name (α := α) name = true ∧
      ∃ row, u5_row (α := α) "SELECT proj_grid_name FROM grid_alternatives WHERE old_proj_grid_name = ?1 AND proj_grid_name <> ''" name = some row ∧
        row.get_text (α := α) 0 = .ok new) ∧
    proj_grid_filename_written (α := α) name = proj_grid_filename (α := α) name := by
  have key : ∀ new, proj_grid_filename_written (α := α) name = some new ↔ bare_short_name (α := α) name = true ∧
      ∃ row, u5_row (α := α) "SELECT proj_grid_name FROM grid_alternatives WHERE old_proj_grid_name = ?1 AND proj_grid_name <> ''" name = some row ∧
        row.get_text (α := α) 0 = .ok new := by
    intro new
    unfold proj_grid_filename_written
    simp only [id_run, id_pure]
    by_cases h : bare_short_name (α := α) name = true
    · rw [ite_eq_right (not_not.2 h), u5_db]
      exact (u5_query _ _ _ _).trans ⟨fun k => ⟨h, k⟩, fun k => k.2⟩
    · rw [ite_eq_left h]
      constructor
      · intro k; cases k
      · rintro ⟨a, _⟩; exact absurd a h
  refine ⟨key new, u5_eq fun u => (key u).trans ?_⟩
  unfold proj_grid_filename
  by_cases h : bare_short_name (α := α) name = true
  · rw [ite_eq_right (not_not.2 h)]
    refine ⟨fun k => ?_, fun k => ⟨h, ?_⟩⟩
    · exact Option.bind_eq_some_iff.2 ⟨_, rfl, (u5_query _ _ _ _).2 k.2⟩
    · obtain ⟨st, h0, k⟩ := Option.bind_eq_some_iff.1 k
      cases h0
      exact (u5_query _ _ _ _).1 k
  · rw [ite_eq_left h]
    constructor
    · rintro ⟨a, _⟩; exact absurd a h
    · intro k; cases k

end ProjModel.U5Names
