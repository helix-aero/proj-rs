import ProjProofs.LemmasC
import ProjProofs.Core.N5Info
import ProjModel.Gen.projinfo
import ProjModel.Gen.proj.s07
import ProjModel.Gen.proj.s08
import ProjModel.Gen.proj.s13

/-! # Where an answer is looked for: files, grids, texts of `projinfo`, axes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.R5Search

open LotC

variable {α : Type} [Num α]

/-- The file found for a name is the one of this very name, whenever there is one; otherwise it is the one of the other name the registry has for the grid, and this is tried only
for a plain name: a path, an address and `proj.db` are never replaced by something else. -/
theorem r5_find_local_file (b : Gen.proj.ProjBuilder α) (name path : String) :
    b.find_local_file (α := α) name = some path ↔ Gen.gridpath.locate (α := α) name = some path ∨
      (Gen.gridpath.locate (α := α) name = none ∧ Gen.datadir.is_tilde_slash (α := α) name = false ∧ Gen.datadir.is_rel_or_absolute_filename (α := α) name = false ∧
        Gen.network.is_http (α := α) name = false ∧ name ≠ "proj.db" ∧
        ∃ other, (if Rs.contains name (Rs.pStr ".tif") = true then Gen.network.old_grid_filename (α := α) name else Gen.network.proj_grid_filename (α := α) name) = some other ∧
          other ≠ name ∧ Gen.gridpath.locate (α := α) other = some path) := by
  change Gen.gridpath.resolve (α := α) name = some path ↔ _
  unfold Gen.gridpath.resolve
  cases h : Gen.gridpath.locate (α := α) name with
  | some p => simp
  | none =>
    simp only [Option.none_or, reduceCtorEq, false_or, true_and]
    cases h1 : Gen.datadir.is_tilde_slash (α := α) name <;> cases h2 : Gen.datadir.is_rel_or_absolute_filename (α := α) name <;>
      cases h3 : Gen.network.is_http (α := α) name <;> by_cases h4 : name = "proj.db" <;>
      simp only [Bool.false_eq_true, or_self, or_true, true_or, or_false, false_or, ite_true, ite_false, h4, false_and, and_false, iff_false, not_true_eq_false, reduceCtorEq, ne_eq,
        not_false_eq_true, true_and]
    by_cases t : Rs.contains name (Rs.pStr ".tif") = true
    · simp only [t, ite_true]
      cases Gen.network.old_grid_filename (α := α) name with
      | none => simp
      | some other =>
        by_cases e : other = name
        · simp [e]
        · simp [e]
    · simp only [t, ite_false, Bool.false_eq_true]
      cases Gen.network.proj_grid_filename (α := α) name with
      | none => simp
      | some other =>
        by_cases e : other = name
        · simp [e]
        · simp [e]

/-- What a builder tells of a grid file bears the name asked for. What it tells of a grid of the registry is what the database of the program answers for this name; the null
grid is always there, free and at hand, as soon as this database opens. -/
theorem r5_builder_grids (b : Gen.proj.ProjBuilder α) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) :
    (∀ i, b.grid_info (α := α) name = some i → i.gridname = name) ∧
      (∀ g, b.look_for_grid_info (α := α) name known = .ok g ↔
        ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧ db.grid_lookup (α := α) name known = .ok g) ∧
      (∀ db, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db →
        ∃ g, b.look_for_grid_info (α := α) "null" known = .ok g ∧ g.in_database = true ∧ g.info.available = true ∧ g.info.open_license = true) := by
  have look : ∀ name g, b.look_for_grid_info (α := α) name known = .ok g ↔
        ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧ db.grid_lookup (α := α) name known = .ok g := by
    intro name g
    change (Gen.iso19111.factory.DatabaseContext.create (α := α)).bind _ = _ ↔ _
    cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
    | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
    | ok db => exact ⟨fun h => ⟨db, rfl, h⟩, fun ⟨_, h, k⟩ => (by cases h; exact k)⟩
  exact ⟨fun i h => N5Info.n5_grid_info name i h, look name, fun db h => ⟨_, (look _ _).2 ⟨db, h, rfl⟩, rfl, rfl, rfl⟩⟩

/-- Every answer of `projinfo` to a text without a kind: the operation the text writes; else, for JSON, WKT and an address `urn:`, the object read from it; else the CRS
it names; and only when it names none and looks like a name, what the search by name gives. -/
theorem r5_create_default (db : Gen.iso19111.factory.DatabaseContext α) (text : String) (o : Gen.iso19111.factory.AuthorityObject α)
    (h : Gen.projinfo.create_default (α := α) db text = .ok o) :
    let structured := (Gen.projinfo.looks_like_json (α := α) text = true ∨ Gen.iso19111.json.opens_as_wkt (α := α) text = true) ∨ Rs.startsWith text (Rs.pStr "urn:ogc:def:") = true
    (∃ op, Gen.iso19111.json.proj_based_operation_of_text (α := α) text = some (.ok op) ∧ o = .Operation op) ∨
      (Gen.iso19111.json.proj_based_operation_of_text (α := α) text = none ∧
        ((structured ∧ ∃ x, Gen.iso19111.json.create_object_from_user_input (α := α) text db = .ok x ∧ Gen.projinfo.described (α := α) x = .ok o) ∨
          (¬ structured ∧ ((∃ crs, Gen.iso19111.json.create_from_user_input (α := α) text db = .ok crs ∧ o = .Crs crs) ∨
            ((∃ e, Gen.iso19111.json.create_from_user_input (α := α) text db = .error e) ∧ Gen.projinfo.name_like (α := α) text = true ∧
              Gen.projinfo.search_default (α := α) db text = .ok (some o)))))) := by
  intro structured
  have back : ∀ {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {b : β}, Except.mapError f x = .ok b → x = .ok b := by
    intro ε ε' β f x b h
    cases x with
    | error _ => cases h
    | ok _ => cases h; rfl
  unfold Gen.projinfo.create_default at h
  cases hp : Gen.iso19111.json.proj_based_operation_of_text (α := α) text with
  | some operation =>
    left
    rw [hp] at h
    dsimp only at h
    have ha := back h
    cases operation with
    | error e => cases ha
    | ok op => exact ⟨op, rfl, (Except.ok.inj ha).symm⟩
  | none =>
    right
    refine ⟨rfl, ?_⟩
    rw [hp] at h
    dsimp only at h
    by_cases s : structured
    · left
      refine ⟨s, ?_⟩
      rw [ite_eq_left s] at h
      have ha := back h
      clear h
      cases hc : Gen.iso19111.json.create_object_from_user_input (α := α) text db with
      | error e => rw [hc] at ha; cases ha
      | ok x => rw [hc] at ha; exact ⟨x, rfl, ha⟩
    · right
      refine ⟨s, ?_⟩
      rw [ite_eq_right s] at h
      cases hc : Gen.iso19111.json.create_from_user_input (α := α) text db with
      | ok crs => rw [hc] at h; exact .inl ⟨crs, rfl, (Except.ok.inj h).symm⟩
      | error e =>
        right
        rw [hc] at h
        dsimp only at h
        cases hn : Gen.projinfo.name_like (α := α) text with
        | false => rw [hn] at h; cases h
        | true =>
          rw [hn] at h
          simp only [ite_true] at h
          obtain ⟨a, ha, h⟩ := bind_eq_ok h
          have ha := back ha
          cases a with
          | none => cases h
          | some v => cases h; exact ⟨⟨e, rfl⟩, rfl, ha⟩

end ProjModel.R5Search
