import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s03

/-! # `iso19111::projstring`: the tokens of a PROJ string, which are read, kept and written -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- Two keys name the same parameter when they are the same word, or are both a spelling of the scale factor. -/
theorem m5_same_param_iff (a b : String) :
    same_param (α := α) a b = true ↔ a = b ∨ ((a = "k" ∨ a = "k_0") ∧ (b = "k" ∨ b = "k_0")) := by
  simp [same_param, is_scale_key]

/-- `same_param` is an equivalence of keys. -/
theorem m5_same_param_equivalence : Equivalence fun a b => same_param (α := α) a b = true := by
  constructor
  · intro a; rw [m5_same_param_iff]; exact .inl rfl
  · intro a b h
    rw [m5_same_param_iff] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h.symm
    · exact .inr ⟨h2, h1⟩
  · intro a b c h h'
    rw [m5_same_param_iff] at h h' ⊢
    rcases h with rfl | ⟨h1, h2⟩
    · exact h'
    · rcases h' with rfl | ⟨h3, h4⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inr ⟨h1, h4⟩

/-- `+k` and `+k_0` are the same request: whichever is asked for, the first of the two in the string answers, and so does the
number read from it. -/
theorem m5_scale_spellings (tokens : Array (String × String)) :
    param_token (α := α) tokens "k" = param_token (α := α) tokens "k_0" ∧
    number_token (α := α) tokens "k" = number_token (α := α) tokens "k_0" := by
  have h : param_token (α := α) tokens "k" = param_token (α := α) tokens "k_0" := by
    unfold param_token
    congr 2
    funext ⟨a, b⟩
    simp [same_param, is_scale_key]
    exact Or.inr
  exact ⟨h, by unfold number_token; rw [h]⟩

/-- For a key that is not a scale factor, `param_token` and `token` read the same value; `token` answers the empty string
where the key is absent. -/
theorem m5_param_token (tokens : Array (String × String)) (key : String) (h : key ≠ "k") (h' : key ≠ "k_0") :
    token (α := α) tokens key = (param_token (α := α) tokens key).getD "" := by
  unfold token param_token
  congr 3
  funext ⟨a, b⟩
  simp [same_param, is_scale_key, h, h']

/-- A value `param_token` gives is written in the string under that key or its other spelling. -/
theorem m5_param_token_mem (tokens : Array (String × String)) (key v : String)
    (h : param_token (α := α) tokens key = some v) : ∃ k, (k, v) ∈ tokens ∧ same_param (α := α) k key = true := by
  unfold param_token at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, w⟩, h1, h2⟩ := h
  dsimp only at h2
  subst h2
  exact ⟨k, Array.mem_of_find?_eq_some h1, by simpa using Array.find?_some h1⟩

/-- `+geoid_crs` is a key the reader looks at exactly when the string has `+geoidgrids`. -/
theorem m5_geoid_crs_read (tokens : Array (String × String)) :
    "geoid_crs" ∈ common_keys (α := α) tokens ↔ (param_token (α := α) tokens "geoidgrids").isSome = true := by
  unfold common_keys
  cases h : (param_token (α := α) tokens "geoidgrids").isSome <;> simp [h, Id.run]

/-- A string with `+geoc` has no height: neither `+vunits` nor `+vto_meter` is read, and both are read without it. -/
theorem m5_height_keys (tokens : Array (String × String)) (key : String) :
    key ∈ height_keys (α := α) tokens ↔
      (param_token (α := α) tokens "geoc").isSome = false ∧ (key = "vunits" ∨ key = "vto_meter") := by
  unfold height_keys
  cases h : (param_token (α := α) tokens "geoc").isSome <;> simp [h]

/-- What a geographic CRS reads: the common keys, the axes, `+geoc`, `+lon_0` and the units of height. -/
theorem m5_geographic_keys (tokens : Array (String × String)) (key : String) :
    key ∈ geographic_keys (α := α) tokens ↔ key ∈ common_keys (α := α) tokens ∨ key = "axis" ∨ key = "geoc" ∨ key = "lon_0" ∨
      key ∈ height_keys (α := α) tokens := by
  unfold geographic_keys
  simp only [Id.run, pure, bind, Array.mem_append]
  simp [or_assoc]

/-- Every CRS made of a PROJ string reads the common keys (ellipsoid, datum, meridian, shifts, units), whatever its kind. -/
theorem m5_read_keys_common (kind : ProjKind) (proj : String) (tokens : Array (String × String)) (key : String)
    (h : key ∈ common_keys (α := α) tokens) : key ∈ ProjKind.read_keys (α := α) kind proj tokens := by
  cases kind with
  | Geographic => exact (m5_geographic_keys tokens key).mpr (.inl h)
  | Geocentric => exact h
  | Projected b =>
    show key ∈ projected_keys (α := α) proj tokens
    unfold projected_keys
    simp only [Id.run, pure, bind]
    split <;> simp [h]

/-- `proj_first` puts one `+proj` in front and loses no token: the result is a permutation of the tokens. -/
theorem m5_proj_first (tokens : Array (String × String)) :
    (proj_first (α := α) tokens).toList.Perm tokens.toList ∧
    ((∃ t ∈ tokens, t.1 = "proj") → ∃ v, (proj_first (α := α) tokens)[0]? = some ("proj", v)) := by
  unfold proj_first
  simp only [Id.run, pure, bind]
  cases h : tokens.findIdx? (fun ((key, _) : (String × String)) => decide (key = "proj")) with
  | none =>
    refine ⟨.refl _, ?_⟩
    rintro ⟨t, h1, h2⟩
    rw [Array.findIdx?_eq_none_iff] at h
    simpa [h2] using h t h1
  | some i =>
    rw [Array.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨lt, h1, _⟩ := h
    simp only [Option.map_some, Rs.idx, Int.toNat_natCast, Int.ofNat_eq_natCast, Rs.slice, Int.toNat_zero]
    have g : tokens.getD i default = tokens[i] := by simp [Array.getD, lt]
    have e : tokens.eraseIdxIfInBounds i = tokens.eraseIdx i := by simp [Array.eraseIdxIfInBounds, lt]
    rw [g, e]
    constructor
    · simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, Array.toList_eraseIdx]
      simp
      have p := List.getElem_cons_eraseIdx_perm (l := tokens.toList) (n := i) (by simpa using lt)
      refine List.Perm.trans ?_ p
      have len : (tokens.toList.eraseIdx i).length = tokens.size - 1 := by
        rw [List.length_eraseIdx, Array.length_toList, ite_eq_left lt]
      rw [List.take_of_length_le (le_of_eq len), Array.getElem_toList]
    · intro _
      refine ⟨tokens[i].2, ?_⟩
      simp only [decide_eq_true_eq] at h1
      simp [← h1]

/-- Only four names of `+proj` are a geographic CRS. -/
theorem m5_is_geographic_name (name : String) :
    is_geographic_name (α := α) name = true ↔ name = "longlat" ∨ name = "lonlat" ∨ name = "latlong" ∨ name = "latlon" := by
  unfold is_geographic_name
  split <;> simp_all

/-- An EPSG identifier is written for a code other than 0, and nothing at all for 0. -/
theorem m5_epsg_identifier (code : ℤ) :
    (epsg_identifier (α := α) code).1 = (if code = 0 then "" else "EPSG") ∧
    (epsg_identifier (α := α) code = ("", "") ↔ code = 0) := by
  unfold epsg_identifier
  by_cases h : code = 0 <;> simp [h]

/-- The three datums with a `+datum` name in PROJ, and no other code. -/
theorem m5_proj_datum_name (code name : String) : proj_datum_name (α := α) code = some name ↔
    (code = "6326" ∧ name = "WGS84") ∨ (code = "6267" ∧ name = "NAD27") ∨ (code = "6269" ∧ name = "NAD83") := by
  unfold proj_datum_name
  split <;> simp_all [eq_comm]

/-- The name of the datum is kept, but for NAD83 in the legacy form. -/
theorem m5_datum_token_of (e : ProjExtras α) (token : Option String) (t : String) :
    e.datum_token_of token = some t ↔ token = some t ∧ ¬ (e.legacy_crs_to_crs = true ∧ t = "NAD83") := by
  unfold ProjExtras.datum_token_of
  rw [Option.filter_eq_some_iff]
  cases e.legacy_crs_to_crs <;> simp

/-- There is a shift when the string has `+towgs84` or `+nadgrids`. -/
theorem m5_has_shift (e : ProjExtras α) : e.has_shift = false ↔ e.towgs84 = none ∧ e.nadgrids = none := by
  unfold ProjExtras.has_shift
  cases e.towgs84 <;> cases e.nadgrids <;> simp

/-- The source swap is written without `+inv` only for the two orders that are their own inverse. -/
theorem m5_source_axis_swap (order : String) :
    source_axis_swap (α := α) order = (if order = "2,1" ∨ order = "1,-2" then "" else "+inv ") ++ "+proj=axisswap +order=" ++
      order := by
  unfold source_axis_swap
  split
  · simp
  · simp
  · rename_i h1 h2
    have : ¬ (order = "2,1" ∨ order = "1,-2") := by
      rintro (e | e)
      · exact h1 e
      · exact h2 e
    rw [ite_eq_right this, ite_eq_right (by simp)]
    simp [String.ext_iff]

/-- One step is written alone; several, or none, make a pipeline. -/
theorem m5_pipeline (steps : Array String) :
    pipeline (α := α) steps = if h : steps.size = 1 then steps[0] else
      "+proj=pipeline " ++ Rs.join (steps.map ("+step " ++ ·)) " " := by
  unfold pipeline
  by_cases h : steps.size = 1
  · simp [h, Id.run, Rs.idx, Array.getD, pure]
  · simp [h, Id.run, pure, bind]

/-- The step of a pair that the reader picks: the first one unless it stands before the projection. -/
theorem m5_projected_index (i j : Option ℤ) (anchor k : ℤ) :
    projected_index (α := α) (some k) j anchor = (if k < anchor then j else some k) ∧
    projected_index (α := α) none j anchor = none := by
  unfold projected_index
  by_cases h : k < anchor <;> simp [h]

/-- An axis is made for the letters n, s, e and w, in the direction of the letter, and for no other. -/
theorem m5_geographic_axis (c : Char) (u : UnitOfMeasure α) :
    (∃ a, geographic_axis c u = .ok a) ↔ c = 'n' ∨ c = 's' ∨ c = 'e' ∨ c = 'w' := by
  unfold geographic_axis
  split <;> simp_all

/-- An axis has a place in `+order` when it points east, west, north or south; two axes with the same place point the same
way. -/
theorem m5_axis_slot (d d' : String) :
    ((axis_slot (α := α) d).isSome = true ↔ d = "east" ∨ d = "west" ∨ d = "north" ∨ d = "south") ∧
    (axis_slot (α := α) d = axis_slot (α := α) d' → (axis_slot (α := α) d).isSome = true → d = d') := by
  unfold axis_slot
  constructor
  · split <;> simp_all
  · split <;> split <;> simp_all

/-- What is taken back from `bound` is never a bound CRS unless one was bound to another. -/
theorem m5_base_of (b : BoundCRS α) (c : Crs α) (h : ∀ x, c ≠ .Bound x) :
    base_of (.Bound b) = b.source ∧ base_of c = c := by
  refine ⟨rfl, ?_⟩
  cases c <;> first | rfl | exact (h _ rfl).elim

/-- The tokens of a pipeline step start with its `+proj`, and the value of `proj` is the name of the step. -/
theorem m5_step_tokens (step : PipeStep) :
    (step_tokens (α := α) step).toList = ("proj", step.name) :: step.params.toList ∧
    token (α := α) (step_tokens (α := α) step) "proj" = step.name := by
  have h : (step_tokens (α := α) step).toList = ("proj", step.name) :: step.params.toList := by
    unfold step_tokens
    simp [Id.run, pure, bind]
  refine ⟨h, ?_⟩
  unfold token
  rw [← Array.find?_toList, h]
  simp

end ProjModel.Gen.iso19111.projstring
