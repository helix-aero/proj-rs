import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s01

/-! # `iso19111::factory`: the cells of a row of `proj.db`, what is read from them and what is refused -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

section any
variable {α : Type} [Num α]

/-- A cell is empty when it is `NULL` or the empty text, and only then: a number is never empty, not even zero. -/
theorem empty_iff (cell : Cell α) : cell.empty = true ↔ cell = .Empty ∨ cell = .Text "" := by
  cases cell with
  | Empty => simp [Cell.empty]
  | Text v => simp [Cell.empty, String.isEmpty_iff]
  | Real v => simp [Cell.empty]

/-- An empty cell reads as the empty text and as the flag `false`. -/
theorem empty_reads (cell : Cell α) (h : cell.empty = true) : cell.text = "" ∧ cell.flag = false := by
  rcases (empty_iff cell).mp h with rfl | rfl <;> simp [Cell.text, Cell.flag]

/-- An empty cell is refused as a number; a number is given back as it is; a text gives the number it spells, or an error
that quotes the text. -/
theorem f64_spec (cell : Cell α) :
    match cell with
    | .Empty => cell.f64 = .error (.Invalid "expected a number")
    | .Real v => cell.f64 = .ok v
    | .Text t => (∀ v, (Rs.parseF t : Except Unit α) = .ok v → cell.f64 = .ok v)
        ∧ ((Rs.parseF t : Except Unit α) = .error () → cell.f64 = .error (.Invalid ("expected a number, got " ++ t))) := by
  cases cell with
  | Empty => rfl
  | Real v => rfl
  | Text t =>
    constructor
    · intro v h; simp [Cell.f64, h, Except.mapError]
    · intro h; simp [Cell.f64, h, Except.mapError]

theorem parseF_empty : (Rs.parseF "" : Except Unit α) = .error () := by
  have h1 : (Rs.lower (String.ofList []) == "inf") = false := by decide
  have h2 : (Rs.lower (String.ofList []) == "infinity") = false := by decide
  have h3 : (Rs.lower (String.ofList []) == "nan") = false := by decide
  have e : "".toList = [] := rfl
  simp [Rs.parseF, h1, h2, h3]

/-- An empty cell is never a number: no error is turned into zero. -/
theorem f64_empty (cell : Cell α) (h : cell.empty = true) : ∃ e, cell.f64 = .error e := by
  rcases (empty_iff cell).mp h with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, ((f64_spec (Cell.Text "" : Cell α)).2 parseF_empty)⟩

theorem optional_text_spec (text : String) :
    (optional_text (α := α) text = none ↔ text = "") ∧ (text ≠ "" → optional_text (α := α) text = some text) := by
  unfold optional_text
  by_cases h : text = "" <;> simp [h, String.isEmpty_iff]

/-- The accuracy of a cell is unknown when the cell is empty, is not a number, or is 999, the mark of the EPSG tables;
otherwise it is the number of the cell. -/
theorem accuracy_of_spec (cell : Cell α) (v : α) :
    accuracy_of cell = some v ↔ cell.f64 = .ok v ∧ ¬ Num.eq v (999.0 : α) := by
  unfold accuracy_of
  by_cases h : cell.empty = true
  · obtain ⟨e, he⟩ := f64_empty cell h
    simp [h, he]
  · cases hf : cell.f64 with
    | error e => simp [h, Except.toOption]
    | ok w =>
      simp only [h, Except.toOption]
      simp
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨rfl, a⟩
      · rintro ⟨rfl, a⟩; exact ⟨a, rfl⟩

/-- The name of a table without the two that are views of `geodetic_crs`: the answer is a real table and stays put. -/
theorem genuine_table_spec (table : String) :
    genuine_table (α := α) table ≠ "geographic_2D_crs" ∧ genuine_table (α := α) table ≠ "geographic_3D_crs"
      ∧ genuine_table (α := α) (genuine_table (α := α) table) = genuine_table (α := α) table := by
  unfold genuine_table
  by_cases h : table = "geographic_2D_crs" ∨ table = "geographic_3D_crs"
  · simp [h]
  · have := not_or.mp h
    simp [this.1, this.2]

/-- Every authority restricts the search, except the empty name and `any`. -/
theorem authority_restricts_iff (name : String) :
    authority_restricts (α := α) name = true ↔ name ≠ "" ∧ name ≠ "any" := by
  simp [authority_restricts, String.isEmpty_iff]

/-- `differing` answers when both epochs are known and differ, and gives them in order. -/
theorem differing_iff (e : Epochs α) (s t : α) :
    e.differing = some (s, t) ↔ e.source = some s ∧ e.target = some t ∧ ¬ Num.eq s t := by
  obtain ⟨a, b⟩ := e
  unfold Epochs.differing
  cases a <;> cases b <;> simp
  rename_i a b
  by_cases h : Num.eq a b
  · simp only [h]; simp; rintro rfl rfl; exact h
  · simp only [h]; simp; rintro rfl rfl; exact h

/-- Swapping the epochs twice gives them back. -/
theorem swapped_swapped (e : Epochs α) : e.swapped.swapped = e := rfl

/-- The three natures of a geodetic CRS have three different names in the database. -/
theorem sql_type_injective (a b : GeodeticNature) (h : a.sql_type (α := α) = b.sql_type (α := α)) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by simp [GeodeticNature.sql_type]))

/-- What the name of a CRS type in the database becomes, for the three natures. -/
theorem object_type_of_nature (info : CrsInfo α) (n : GeodeticNature) (h : info.type_name = n.sql_type (α := α)) :
    info.object_type = match n with
      | .Geographic2D => .Geographic2dCrs
      | .Geographic3D => .Geographic3dCrs
      | .Geocentric => .GeocentricCrs := by
  cases n <;> simp [CrsInfo.object_type, h, GeodeticNature.sql_type]

/-- A known authority is written in its own case, any other name is kept; doing it again changes nothing. -/
theorem canonical_authority_spec (name : String) :
    canonical_authority (α := α) name
      = if Rs.eqIgnoreCase name "EPSG" = true then "EPSG" else if Rs.eqIgnoreCase name "ESRI" = true then "ESRI"
        else if Rs.eqIgnoreCase name "PROJ" = true then "PROJ" else name := by
  unfold canonical_authority
  by_cases h1 : Rs.eqIgnoreCase name "EPSG" = true
  · simp [h1]; rfl
  by_cases h2 : Rs.eqIgnoreCase name "ESRI" = true
  · simp [h1, h2]; rfl
  by_cases h3 : Rs.eqIgnoreCase name "PROJ" = true
  · simp [h1, h2, h3]; rfl
  · simp [h1, h2, h3]; rfl

theorem canonical_authority_idem (name : String) :
    canonical_authority (α := α) (canonical_authority (α := α) name) = canonical_authority (α := α) name := by
  have a : canonical_authority (α := α) "EPSG" = "EPSG" := by rw [canonical_authority_spec]; decide
  have b : canonical_authority (α := α) "ESRI" = "ESRI" := by rw [canonical_authority_spec]; decide
  have c : canonical_authority (α := α) "PROJ" = "PROJ" := by rw [canonical_authority_spec]; decide
  rw [canonical_authority_spec (α := α) name]
  split_ifs with h1 h2 h3
  · exact a
  · exact b
  · exact c
  · rw [canonical_authority_spec]; simp [h1, h2, h3]

/-- An extent read from a row: with a south bound that is not empty the four bounds are read, and one that is not a number
is an error; without it the domain has no box at all, never a part of one. -/
theorem domain_from_extent_box (description : String) (south north west east : Cell α) (scope : Option String)
    (d : model.ObjectDomain α) (h : domain_from_extent description south north west east scope = .ok d) :
    (south.empty = true ∧ d.bounding_box = none)
      ∨ (∃ s n w e, south.f64 = .ok s ∧ north.f64 = .ok n ∧ west.f64 = .ok w ∧ east.f64 = .ok e
          ∧ d.bounding_box = some { west := w, south := s, east := e, north := n }) := by
  unfold domain_from_extent at h
  by_cases hs : south.empty = true
  · left
    simp only [hs, ite_true] at h
    injection h with h; subst h
    exact ⟨hs, rfl⟩
  · right
    simp only [hs, ite_false] at h
    cases h1 : south.f64 with
    | error e => rw [h1] at h; cases h
    | ok s =>
    cases h2 : west.f64 with
    | error e => rw [h1, h2] at h; cases h
    | ok w =>
    cases h3 : north.f64 with
    | error e => rw [h1, h2, h3] at h; cases h
    | ok n =>
    cases h4 : east.f64 with
    | error e => rw [h1, h2, h3, h4] at h; cases h
    | ok e =>
      rw [h1, h2, h3, h4] at h
      injection h with h; subst h
      exact ⟨s, n, w, e, rfl, rfl, rfl, rfl, rfl⟩

/-- The box of a row exists when the four cells are numbers, and has them as its sides. -/
theorem row_box_iff (south west north east : Cell α) (b : model.BoundingBox α) :
    row_box south west north east = some b
      ↔ west.f64 = .ok b.west ∧ south.f64 = .ok b.south ∧ east.f64 = .ok b.east ∧ north.f64 = .ok b.north := by
  obtain ⟨w, s, e, n⟩ := b
  unfold row_box
  cases west.f64 <;> cases south.f64 <;> cases east.f64 <;> cases north.f64 <;>
    simp [Except.toOption, model.BoundingBox.new]

/-- `extent_of` forgets the scope and nothing else: the box and the name of the area stay. -/
theorem extent_of_spec (d : model.ObjectDomain α) :
    (extent_of d).scope = none ∧ (extent_of d).area = d.area ∧ (extent_of d).bounding_box = d.bounding_box
      ∧ extent_of (extent_of d) = extent_of d := ⟨rfl, rfl, rfl, rfl⟩

/-- A missing unit or parameter name: a Helmert parameter whose cell is empty is zero, one that is a number is that number,
in the unit given; anything else is refused. -/
theorem helmert_parameter_spec (name code : String) (value : Cell α) (unit : model.UnitOfMeasure α) :
    helmert_parameter name code value unit
      = (if value.empty = true then .ok (0.0 : α) else value.f64).map fun v =>
          { name := name, code_space := "EPSG", code := code, value := .Measure { value := v, unit := unit } } := by
  unfold helmert_parameter
  by_cases h : value.empty = true
  · simp [h, Except.map]; rfl
  · cases hf : value.f64 <;> simp [h, Except.map]

/-- The layout of a database is accepted only as version 1.7 or a later 1.x. -/
theorem layout_from_rows_ok (rows : Array (String × String)) (path : String) (l : Layout)
    (h : layout_from_rows (α := α) rows path = .ok l) : rows.size = 2 ∧ l.major = 1 ∧ 7 ≤ l.minor := by
  unfold layout_from_rows at h
  by_cases h2 : (Int.ofNat rows.size) ≠ 2
  · rw [ite_eq_left h2] at h; cases h
  · simp only [h2, ite_false] at h
    have h2' : rows.size = 2 := by have := not_not.mp h2; simp at this; omega
    obtain ⟨r, _, h⟩ := LotC.bind_eq_ok h
    simp only [LAYOUT_MAJOR, LAYOUT_MINOR] at h
    by_cases a : r.fst ≠ 1
    · simp only [a, ne_eq, not_false_eq_true, ite_true] at h; cases h
    by_cases b : r.snd < 7
    · simp only [a, b, ite_true, ite_false] at h; cases h
    simp only [a, b, ite_false] at h
    cases h
    exact ⟨h2', by simpa using a, by simpa using b⟩

end any

/-- Over the reals: 999 in a cell means that the accuracy is unknown, any other number is the accuracy. -/
theorem accuracy_of_real (v : ℝ) : accuracy_of (.Real v) = if v = 999 then none else some v := by
  have e : ∀ w : ℝ, Num.eq w (999.0 : ℝ) ↔ w = 999 := by intro w; simp; norm_num
  by_cases h : v = 999
  · rw [ite_eq_left h]
    cases ha : accuracy_of (Cell.Real v) with
    | none => rfl
    | some w =>
      obtain ⟨h1, h2⟩ := (accuracy_of_spec _ _).mp ha
      injection h1 with h1
      exact absurd ((e w).mpr (h1 ▸ h)) h2
  · rw [ite_eq_right h]
    exact (accuracy_of_spec _ _).mpr ⟨rfl, fun a => h ((e v).mp a)⟩

/-- Two known epochs that differ still differ, the other way round, once swapped. -/
theorem differing_swapped (e : Epochs ℝ) : e.swapped.differing = e.differing.map Prod.swap := by
  obtain ⟨a, b⟩ := e
  cases a <;> cases b <;> simp [Epochs.differing, Epochs.swapped]
  rename_i a b
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- Over the reals the equality of two pairs of epochs is the equality itself. -/
theorem epochs_beq_iff (a b : Epochs ℝ) : Epochs.beq a b = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [Epochs.beq]

theorem unit_info_beq_iff (a b : UnitInfo ℝ) : UnitInfo.beq a b = true ↔ a = b := by
  cases a; cases b
  simp [UnitInfo.beq, and_assoc]

end ProjModel.Gen.iso19111.factory.M2
