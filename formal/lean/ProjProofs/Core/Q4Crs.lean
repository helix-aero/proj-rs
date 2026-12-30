import ProjProofs.LemmasC
import ProjProofs.Core.TxCreate
import ProjModel.Gen.crs.s17
import ProjModel.Gen.crs.s06
import ProjModel.Gen.crs.s02
import ProjModel.Gen.crs.s18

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

end ProjModel.Q4Crs
