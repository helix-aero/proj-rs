import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: what is made of the rows a query answers

The query itself is a black box here: each theorem starts from the rows it answered. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

section any
variable {α : Type} [Num α]

/-- A metadata key gives the first row, or nothing: no row is not an error. -/
theorem metadata_spec (db : DatabaseContext α) (key : String) (rows : Array (Array (Cell α)))
    (h : db.query "SELECT value FROM metadata WHERE key = ?" #[key] = .ok rows) :
    db.metadata key = .ok ((Rs.getO rows 0).map fun row => (Rs.idx row 0).text) := by
  unfold DatabaseContext.metadata; rw [h]; rfl

/-- A version that is missing is read as zero, never as an error. -/
theorem layout_version_missing (db : DatabaseContext α) (key : String) (h : db.metadata key = .ok none) :
    db.layout_version key = .ok 0 := by
  unfold DatabaseContext.layout_version; rw [h]; rfl

/-- The aliases are asked for in the real table, and one text comes out of each row, in order. -/
theorem aliases_spec (db : DatabaseContext α) (authority code table source : String) (r : Array String)
    (h : db.aliases authority code table source = .ok r) : ∃ rows,
      db.query "SELECT alt_name FROM alias_name WHERE table_name = ? AND auth_name = ? AND code = ? AND source = ?"
        #[genuine_table (α := α) table, authority, code, source] = .ok rows
      ∧ r = rows.map fun row => (Rs.idx row 0).text := by
  unfold DatabaseContext.aliases at h
  obtain ⟨rows, hr, h⟩ := LotC.bind_eq_ok h
  cases h
  exact ⟨rows, hr, rfl⟩

/-- The replacements of a deprecated object: those that PROJ gives when there are some, otherwise all of them. -/
theorem non_deprecated_codes_spec (db : DatabaseContext α) (table authority code : String) (rows : Array (Array (Cell α)))
    (h : db.query "SELECT replacement_auth_name, replacement_code, source FROM deprecation WHERE table_name = ? AND deprecated_auth_name = ? AND deprecated_code = ?"
      #[table, authority, code] = .ok rows) :
    db.non_deprecated_codes table authority code
      = .ok ((if (rows.filter fun row => decide ((Rs.idx row 2).text = "PROJ")).isEmpty = true then rows
          else rows.filter fun row => decide ((Rs.idx row 2).text = "PROJ")).map
            fun row => ((Rs.idx row 0).text, (Rs.idx row 1).text)) := by
  unfold DatabaseContext.non_deprecated_codes
  rw [h]
  have m : ∀ (a : Array (Array (Cell α))) (g : Array (Cell α) → String × String), (a.map g).isEmpty = a.isEmpty := by
    intro a g; simp [Array.isEmpty]
  simp only [LotC.except_bind_ok, m]
  by_cases e : (rows.filter fun row => decide ((Rs.idx row 2).text = "PROJ")).isEmpty = true
  · simp only [e, not_true_eq_false, ite_false, ite_true]; rfl
  · simp only [e, not_false_eq_true, ite_true]; rfl

/-- The factory of another authority looks in the same database; an empty authority, or the same one, changes nothing. -/
theorem child_spec (f : AuthorityFactory α) (a : String) :
    (f.child a).db = f.db ∧ (f.child a).authority = (if a = "" then f.authority else a)
      ∧ (a = "" ∨ a = f.authority → f.child a = f) := by
  unfold AuthorityFactory.child
  by_cases h : a = ""
  · simp [h]
  · by_cases k : a = f.authority
    · simp [h, k]
    · simp [h, k]

/-- An object read from the database carries the authority and the code asked for when neither is empty, its name and its
remarks; it is deprecated when the cell is `1`. -/
theorem properties_spec (f : AuthorityFactory α) (code name remarks table : String) (deprecated : Cell α)
    (r : model.Identified α) (h : f.properties code name deprecated remarks table = .ok r) :
    r.name = name ∧ r.deprecated = deprecated.flag ∧ r.remarks = remarks ∧ f.usages table code = .ok r.domains
      ∧ (f.authority ≠ "" → code ≠ "" → r.identifiers = #[model.Identifier.new (α := α) f.authority code]) := by
  have wid : ((model.Identified.named (α := α) name).with_id f.authority code).name = name
      ∧ (f.authority ≠ "" → code ≠ "" → ((model.Identified.named (α := α) name).with_id f.authority code).identifiers
          = #[model.Identifier.new (α := α) f.authority code]) := by
    unfold model.Identified.with_id
    dsimp only
    split
    · exact ⟨rfl, fun _ _ => rfl⟩
    · rename_i k
      refine ⟨rfl, fun a b => absurd ⟨?_, ?_⟩ k⟩ <;> simpa [String.isEmpty_iff]
  unfold AuthorityFactory.properties at h
  obtain ⟨u, hu, h⟩ := LotC.bind_eq_ok h
  cases h
  exact ⟨wid.1, rfl, rfl, hu, wid.2⟩

/-- A unit read from the database carries the code asked for, and a code that has no row is an error that names it. -/
theorem unit_of_measure_spec (f : AuthorityFactory α) (code : String) (rows : Array (Array (Cell α)))
    (h : f.db.query "SELECT name, conv_factor, type FROM unit_of_measure WHERE auth_name = ? AND code = ?"
      #[f.authority, code] = .ok rows) :
    (rows = #[] → f.create_unit_of_measure code
        = .error (model.FactoryError.missing (α := α) "unit of measure" f.authority code))
      ∧ ∀ u, f.create_unit_of_measure code = .ok u → u.code_space = f.authority ∧ u.code = code := by
  constructor
  · rintro rfl
    unfold AuthorityFactory.create_unit_of_measure
    rw [h]; rfl
  · intro u hu
    unfold AuthorityFactory.create_unit_of_measure at hu
    rw [h] at hu
    simp only [LotC.except_bind_ok] at hu
    cases hr : Rs.getO rows 0 with
    | none => rw [hr] at hu; cases hu
    | some row =>
      rw [hr] at hu
      dsimp only at hu
      split_ifs at hu <;> first
        | (cases hu; exact ⟨rfl, rfl⟩)
        | (obtain ⟨v, _, hu⟩ := LotC.bind_eq_ok hu
           split_ifs at hu <;> (cases hu; exact ⟨rfl, rfl⟩))

/-- An ensemble is asked for in one of two tables; any other is refused without a query. -/
theorem datum_ensemble_other_table (f : AuthorityFactory α) (code table : String) (h1 : table ≠ "geodetic_datum")
    (h2 : table ≠ "vertical_datum") : f.create_datum_ensemble_in code table
      = .error (model.FactoryError.missing (α := α) "datum ensemble" f.authority code) := by
  unfold AuthorityFactory.create_datum_ensemble_in
  split <;> first | contradiction | rfl

/-- The definition as a text exists for three tables; any other answers nothing, without a query. An empty definition is no
definition. -/
theorem text_definition_spec (db : DatabaseContext α) (table authority code : String) :
    (table ≠ "projected_crs" → table ≠ "geodetic_crs" → table ≠ "conversion" → db.text_definition table authority code = none)
      ∧ db.text_definition table authority code ≠ some "" := by
  unfold DatabaseContext.text_definition
  constructor
  · intro a b c
    split <;> first | contradiction | rfl
  · intro h
    split at h
    all_goals first
      | (cases h; done)
      | (dsimp only at h
         split at h
         · obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
           obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
           split at h
           · cases h
           · rename_i e
             injection h with h
             exact e (by rw [h]; rfl)
         · cases h)

/-- A grid is given its PROJ name only when it is asked for; otherwise the name of the row is kept, without a query. -/
theorem grid_parameter_original (f : AuthorityFactory α) (auth code name grid : String) (g : AlternativeGridNames)
    (h : g ≠ .Proj) : f.grid_parameter auth code name grid g
      = .ok { name := name, code_space := auth, code := code, value := .Filename grid } := by
  unfold AuthorityFactory.grid_parameter
  simp only [h, ite_false]
  rfl

/-- When it is asked for and no row has a PROJ name, the original name is kept too: no parameter has an empty file name for
want of a row. -/
theorem grid_parameter_proj (f : AuthorityFactory α) (auth code name grid : String)
    (h : f.db.query "SELECT proj_grid_name FROM grid_alternatives WHERE original_grid_name = ?" #[grid] = .ok #[]) :
    f.grid_parameter auth code name grid .Proj
      = .ok { name := name, code_space := auth, code := code, value := .Filename grid } := by
  unfold AuthorityFactory.grid_parameter
  simp only [ite_true]
  rw [h]
  rfl

/-- The PROJ name of a grid alone is the name found with its direction. -/
theorem proj_grid_name_spec (db : DatabaseContext α) (o : String) (r : Option (String × Bool))
    (h : db.proj_grid_alternative o = .ok r) : db.proj_grid_name o = .ok (r.map Prod.fst) := by
  unfold DatabaseContext.proj_grid_name; rw [h]; rfl

/-- The description of a code that no object has is an error that names it. -/
theorem description_text_missing (f : AuthorityFactory α) (code : String)
    (h : f.db.query "SELECT name, table_name FROM object_view WHERE auth_name = ? AND code = ? ORDER BY table_name"
      #[f.authority, code] = .ok #[]) :
    f.get_description_text code = .error (model.FactoryError.missing (α := α) "object" f.authority code) := by
  unfold AuthorityFactory.get_description_text; rw [h]; rfl

/-- Among the tables, only nine can be asked whether ESRI has one name; any other answers no. -/
theorem has_single_esri_name_other (db : DatabaseContext α) (table name : String)
    (h : table ∉ ["geographic_2D_crs", "geographic_3D_crs", "geodetic_crs", "geodetic_datum", "ellipsoid", "prime_meridian",
      "projected_crs", "vertical_datum", "vertical_crs"]) : db.has_single_esri_name table name = false := by
  unfold DatabaseContext.has_single_esri_name
  split <;> first | rfl | (exfalso; apply h; simp; done)

/-- Without a row, no body of the sky has this axis: an error, never a default body. -/
theorem identify_body_none (f : AuthorityFactory α) (a t : α)
    (h : f.db.query "SELECT DISTINCT name, (ABS(semi_major_axis - ?) / semi_major_axis) AS rel_error FROM celestial_body WHERE rel_error <= ? ORDER BY rel_error, name"
      #[Num.disp a, Num.disp t] = .ok #[]) :
    f.identify_body_from_semi_major_axis a t = .error (.Invalid "no celestial body matches") := by
  unfold AuthorityFactory.identify_body_from_semi_major_axis; rw [h]; rfl

/-- A code that is not in the table of extents is an error that names it. -/
theorem create_extent_missing (f : AuthorityFactory α) (code : String) (e : model.FactoryError)
    (h : f.one "SELECT description, south_lat, north_lat, west_lon, east_lon FROM extent WHERE auth_name = ? AND code = ?" code
      = .error e) : f.create_extent code = .error (model.FactoryError.missing (α := α) "extent" f.authority code) := by
  unfold AuthorityFactory.create_extent; rw [h]; rfl

end any

/-- Seven parameters without a rotation are left as they are: the sign of a rotation is only mended when there is one. -/
theorem towgs84_no_rotation (db : DatabaseContext ℝ) (p : Array ℝ) (h : ∀ x ∈ Rs.slice p 3 6, x = 0) :
    db.to_wgs84_autocorrect_wrong_values p = .ok (false, p) := by
  unfold DatabaseContext.to_wgs84_autocorrect_wrong_values
  have : ((Rs.slice p 3 6).all fun rotation => decide (Num.eq rotation (0.0 : ℝ))) = true := by
    rw [Array.all_eq_true']
    intro x hx
    simp only [num_eq, decide_eq_true_eq]
    rw [h x hx]; norm_num
  dsimp only
  rw [ite_eq_left this]
  rfl

end ProjModel.Gen.iso19111.factory.M2
