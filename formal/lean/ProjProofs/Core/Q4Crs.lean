import ProjProofs.LemmasC
import ProjProofs.Core.TxCreate
import ProjModel.Gen.crs.s17
import ProjModel.Gen.crs.s06
import ProjModel.Gen.crs.s02
import ProjModel.Gen.crs.s08

/-! # `crs`: what is read of the database and of the init files

Over any `Num`. The rows of the database are not in the model: a statement here holds for every row. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Crs

open Gen.crs LotC

variable {α : Type} [Num α]

theorem q4_of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

theorem q4_of_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some _ => cases h; rfl

/-! ## Rows -/

/-- The eighteen numbers of a Helmert transformation are each read in their own column, and a null one is 0. -/
theorem q4_read_helmert_raw (row : Gen.outside.Row α) (r : HelmertRaw α) (h : read_helmert_raw row = .ok r) :
    ∀ c ∈ [((3 : Int), r.tx), (4, r.ty), (5, r.tz), (8, r.rx), (9, r.ry), (10, r.rz), (13, r.scale), (16, r.dx), (17, r.dy), (18, r.dz),
      (21, r.drx), (22, r.dry), (23, r.drz), (26, r.ds), (29, r.epoch), (32, r.px), (33, r.py), (34, r.pz)],
      ∃ v, column_f64_opt row c.1 = .ok v ∧ c.2 = v.getD 0.0 := by
  unfold read_helmert_raw at h
  iterate 30 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨_, by assumption, rfl⟩

/-- The seven units of a Helmert transformation are each read under their own code of EPSG; without one of the factors there are none. -/
theorem q4_unit_factors (c : Gen.outside.Connection α) (u : UnitFactors α) (h : unit_factors c = .ok u) :
    ∀ k ∈ [("9001", u.metre), ("9104", u.arcsec), ("9202", u.ppm), ("1042", u.metre_per_year), ("1043", u.arcsec_per_year), ("1041", u.ppm_per_year), ("1029", u.year)],
      ∃ n t, unit_of c "EPSG" k.1 = .ok (n, some k.2, t) := by
  have f : ∀ code v, factor_of c code = .ok v → ∃ n t, unit_of c "EPSG" code = .ok (n, some v, t) := by
    intro code v h
    unfold factor_of at h
    obtain ⟨⟨n, conv, t⟩, h1, h⟩ := bind_eq_ok h
    exact ⟨n, t, by rw [h1, q4_of_okOr h]⟩
  unfold unit_factors at h
  iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact f _ _ (by assumption)

/-! ## Init files -/

/-- A section of an init file that is not on the disk is refused, but for `nad27:3901`, written here. What is read of a file is words with one blank
between them, without a `<`. -/
theorem q4_init_file_section (file sec : String) :
    (Gen.gridpath.resolve (α := α) file = none → init_file_section (α := α) file sec = if file = "nad27" ∧ sec = "3901" then
      .ok "proj=lcc datum=NAD27 lon_0=-81 lat_1=34d58 lat_2=33d46 lat_0=33 x_0=609601.2192024384 y_0=0" else .error (.Unsupported "init file")) ∧
    (∀ path t, Gen.gridpath.resolve (α := α) file = some path → init_file_section (α := α) file sec = .ok t →
      ∃ bytes, Gen.network.read_file (α := α) path = .ok bytes ∧ init_section_from_text (α := α) (Rs.fromUtf8Lossy bytes) sec = .ok t) := by
  constructor
  · intro h
    unfold init_file_section
    rw [h]
    dsimp only
    split <;> rfl
  · intro path t hp h
    unfold init_file_section at h
    rw [hp] at h
    obtain ⟨b, h1, h⟩ := bind_eq_ok h
    exact ⟨b, q4_of_mapError h1, h⟩

/-- `+init=FILE:SECTION` reads the file FILE, for a FILE that is neither `IGNF` nor `epsg` in any case. A text with neither a `:` nor the
prefix `epsg:` is refused. -/
theorem q4_init_definition (spec file sec : String) (hs : Rs.trim spec = spec) :
    (Rs.splitOnce spec (Rs.pChar ':') = some (file, sec) → file ≠ "IGNF" → Rs.eqIgnoreCase file "epsg" = false →
      init_definition (α := α) spec = init_file_section (α := α) file sec) ∧
    (Rs.splitOnce spec (Rs.pChar ':') = none → Rs.stripPrefix spec (Rs.pStr "epsg:") = none → Rs.stripPrefix spec (Rs.pStr "EPSG:") = none →
      init_definition (α := α) spec = .error (.IllegalValue "init")) := by
  constructor
  · intro h h1 h2
    unfold init_definition init_definition.once
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = rec'
    simp only [hs, h, h1, h2, ite_false, Bool.false_eq_true, not_false_eq_true, ite_true]
  · intro h h1 h2
    unfold init_definition init_definition.once
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = rec'
    simp only [hs, h, h1, h2]
    rfl

/-! ## Checks -/

/-- A CRS text is readable exactly when a CRS is read in it. -/
theorem q4_check_readable (t : String) : check_readable (α := α) t = .ok () ↔ ∃ crs, user_crs (α := α) t = .ok crs := by
  unfold check_readable
  cases user_crs (α := α) t with
  | error _ => constructor <;> intro h
               · cases h
               · obtain ⟨_, h⟩ := h; cases h
  | ok c => exact ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩

/-- A CRS text that is accepted is a derived projected CRS whose pipeline is built, or has a PROJ string that is one of a CRS; this string is never a pipeline. -/
theorem q4_check_well_known (t : String) (h : check_well_known (α := α) t = .ok ()) :
    (Gen.crs_text.is_derived_projected (α := α) t = true ∧ check_derived_projected (α := α) t = .ok ()) ∨
      ∃ d, Gen.crs_text.to_proj (α := α) t = .ok d ∧ check_proj (α := α) d = .ok () ∧ Rs.contains d (Rs.pStr "proj=pipeline") = false := by
  unfold check_well_known at h
  split at h
  · next q => exact .inl ⟨q, h⟩
  · obtain ⟨d, h1, h⟩ := bind_eq_ok h
    refine .inr ⟨d, q4_of_mapError h1, h, ?_⟩
    by_contra hc
    rw [Bool.not_eq_false] at hc
    unfold check_proj at h
    rw [ite_eq_left hc] at h; cases h

/-- A definition is a topocentric CRS when two of its words, without their `+` signs, are `proj=topocentric` and `type=crs`. -/
theorem q4_is_topocentric (d : String) : is_topocentric_crs (α := α) d = true ↔
    (∃ w ∈ Rs.words d, Rs.trimStartMatches w (Rs.pChar '+') = "proj=topocentric") ∧ ∃ w ∈ Rs.words d, Rs.trimStartMatches w (Rs.pChar '+') = "type=crs" := by
  unfold is_topocentric_crs
  simp only [Bool.and_eq_true, Array.contains_iff_mem, Array.mem_map]

/-- An EPSG code has a horizontal part here when it is a compound CRS whose first part is projected or geographic; the answer is no for any other CRS, a
projected one included, and for a code that is not read. -/
theorem q4_has_horizontal_component (code : Int) : has_horizontal_component (α := α) code = true ↔
    ∃ db c, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧
      Gen.iso19111.json.create_from_user_input ("EPSG:" ++ toString code) db = .ok (.Compound c) ∧
      ((∃ p, Rs.getO c.components' 0 = some (.Projected p)) ∨ ∃ g, Rs.getO c.components' 0 = some (.Geographic g)) := by
  unfold has_horizontal_component
  cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error _ => simp
  | ok db =>
    simp only [id_run, id_pure, Except.ok.injEq, exists_and_left, exists_eq_left']
    cases Gen.iso19111.json.create_from_user_input ("EPSG:" ++ toString code) db with
    | error _ => simp
    | ok crs =>
      cases crs with
      | Compound c =>
        cases hc : Rs.getO c.components' 0 with
        | none => simp [hc]
        | some f => cases f <;> simp [hc]
      | _ => simp

/-- The angles of a CRS are in grads only when the first row the base answers for its code has a unit whose name speaks of grads or is `gon`, or whose
factor is 1/200 of half a turn, to 1e-12; a CRS without a row is in degrees. -/
theorem q4_angular_unit (c : Gen.outside.Connection α) (code : Int) (h : angular_unit c code = .ok .Grad) :
    ∃ sql rows row name conv, c.ask sql #[.Integer code] = .ok rows ∧ Rs.getO rows 0 = some row ∧ column_text row 0 = .ok name ∧
      column_f64_opt row 1 = .ok conv ∧ (Rs.contains (Rs.lower name) (Rs.pStr "grad") = true ∨ Rs.lower name = "gon" ∨
        ∃ f, conv = some f ∧ Num.abs (f - Num.pi / 200.0) < 1.0e-12) := by
  unfold angular_unit at h
  obtain ⟨found, h1, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · next name conv =>
    have row : ∃ sql rows row, c.ask sql #[.Integer code] = .ok rows ∧ Rs.getO rows 0 = some row ∧ column_text row 0 = .ok name ∧
        column_f64_opt row 1 = .ok conv := by
      unfold Gen.outside.optional at h1
      split at h1
      · next v hv =>
        cases h1
        unfold Gen.outside.Connection.query_row at hv
        obtain ⟨rows, k1, hv⟩ := bind_eq_ok hv
        dsimp only at hv
        split at hv
        · next row hr =>
          obtain ⟨n, k2, hv⟩ := bind_eq_ok hv
          obtain ⟨f, k3, hv⟩ := bind_eq_ok hv
          cases hv
          exact ⟨_, rows, row, k1, hr, k2, k3⟩
        · cases hv
      · cases h1
      · cases h1
    obtain ⟨sql, rows, row, k1, k2, k3, k4⟩ := row
    refine ⟨sql, rows, row, name, conv, k1, k2, k3, k4, ?_⟩
    split_ifs at h with q1 q2
    · rcases q1 with k | k
      · exact .inl k
      · exact .inr (.inl k)
    · refine .inr (.inr ?_)
      cases conv with
      | none => simp at q2
      | some f => exact ⟨f, rfl, by simpa using q2⟩
    · cases h
  · cases h

end ProjModel.Q4Crs
