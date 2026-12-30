import ProjProofs.Iso.SameIdentify
import ProjProofs.Iso.Introsort
import ProjModel.Gen.iso19111.metadata.s01
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.proj_grid_substitution.s01
import ProjModel.Gen.iso19111.factory.s19

/-! # `iso19111`: the search of a CRS by its base, the place an element is put at in a sort, and the small readers -/

namespace ProjModel.S3Iso

open Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-! ## Finding a CRS -/

/-- The axes of a geodetic CRS are those of its coordinate system, whatever its kind. -/
theorem s3_axis_list (g : GeographicCRS α) (c : GeocentricCRS α) (s : SphericalGeodeticCRS α) :
    identify.axis_list (.Geographic g) = g.coordinate_system.axes ∧ identify.axis_list (.Geocentric c) = c.coordinate_system.axes ∧
      identify.axis_list (.Spherical s) = s.coordinate_system.axes := ⟨rfl, rfl, rfl⟩

/-- A geographic CRS is searched as the geodetic CRS it is. Without a registry the answer is empty or one CRS alone, EPSG 4326, 4267 or 4269, with
100, 90, 70 or 25; 100 and 25 say that the name is the very same. -/
theorem s3_geographic_identify (crs : GeographicCRS ℝ) (factory : Option (AuthorityFactory ℝ)) :
    crs.identify_with factory = GeodeticCRS.identify_with (.Geographic crs) factory ∧
      ∀ c k, (c, k) ∈ crs.identify_with none → crs.identify_with none = #[(c, k)] ∧ (k = 100 ∨ k = 90 ∨ k = 70 ∨ k = 25) ∧
        ∃ known ∈ [GeographicCRS.epsg_4326 (α := ℝ), GeographicCRS.epsg_4267, GeographicCRS.epsg_4269],
          c = equiv.candidate_as_crs (.Geographic known) ∧ (k = 100 ∨ k = 25 → crs.name = known.name) := by
  refine ⟨rfl, fun c k h => ?_⟩
  have e : crs.identify_with none = (GeodeticCRS.Geographic crs).identify := rfl
  rw [e] at h ⊢
  obtain ⟨h1, cand, hc, h2, h3, h4, -⟩ := equiv.Same.identify_confidence _ c k h
  refine ⟨h1, h3, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨_, by simp, h2, h4⟩
  · exact ⟨_, by simp, h2, h4⟩
  · exact ⟨_, by simp, h2, h4⟩

theorem s3_deep_crs (n : ℕ) (crs : Crs α) (factory : Option (AuthorityFactory α)) :
    (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) (n + 1) ()).iso19111_model_Crs_identify_with crs factory =
      Crs.identify_with.once (α := α) (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) crs factory := by
  rw [AuthorityFactory.create_compound_crs_from_existing.deep]

/-- The base of a CRS is searched as it is, except a geographic one with longitude then latitude: it is the same one with latitude then
longitude that is searched. For any registry, and none. -/
theorem s3_identify_base (base : GeodeticCRS α) (factory : Option (AuthorityFactory α)) :
    identify.identify_base base factory = match base with
      | .Geographic crs => match identify.latitude_longitude_base crs with
        | some turned => GeodeticCRS.identify_with (.Geographic turned) factory
        | none => base.identify_with factory
      | _ => base.identify_with factory := by
  unfold identify.identify_base identify.identify_base.once
  have e := fun c => s3_deep_crs 999999 (α := α) c factory
  change ∀ c, (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel ()).iso19111_model_Crs_identify_with c factory = _ at e
  simp only [e]
  cases base with
  | Geographic crs => cases identify.latitude_longitude_base crs <;> rfl
  | Geocentric crs => rfl
  | Spherical crs => rfl

/-! ## The sort -/

/-- `lt` compares the elements at two places, with the comparison given. -/
theorem s3_lt (order : Array ℤ) (less : ℤ → ℤ → Bool) (i j : ℕ) (hi : i < order.size) (hj : j < order.size) :
    introsort.Sorter.lt (α := α) ⟨order, less⟩ i j = less order[i] order[j] := by
  simp [introsort.Sorter.lt, Rs.idx, hi, hj]

/-- An element goes down past every element it is less than, and stops after the first one it is not less than: the others keep their order,
nothing after it moves, and the comparison may be any one. An element before it that stops it is needed: without one Rust panics. -/
theorem s3_unguarded_linear_insert (s : introsort.Sorter) (i g : ℕ) (gi : g < i) (i1 : i < s.order.size) (hs : s.order.size < 1000000)
    (stop : s.less (Rs.idx s.order i) (Rs.idx s.order g) = false) :
    ∃ before past after : List ℤ, ∃ last x : ℤ,
      s.order.toList = before ++ last :: (past ++ x :: after) ∧ before.length + 1 + past.length = i ∧ g ≤ before.length ∧
      (s.unguarded_linear_insert (α := ℝ) i).order.toList = before ++ last :: x :: (past ++ after) ∧
      (s.unguarded_linear_insert (α := ℝ) i).less = s.less ∧ s.less x last = false ∧ ∀ y ∈ past, s.less x y = true := by
  obtain ⟨h1, -, h3, k, k1, k2, k3, k4, k5⟩ := introsort.linear_insert_spec s i g (by omega) (by omega) (by omega) hs stop
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨(k - 1).toNat, by omega⟩
  have at' : ∀ (a : Array ℤ) (j : ℕ), Rs.idx a (j : ℤ) = a.toList.getD j default := by
    intro a j; simp [Rs.idx, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  generalize s.unguarded_linear_insert (α := ℝ) i = t at *
  obtain ⟨o, less⟩ := s
  obtain ⟨p, less'⟩ := t
  obtain ⟨o⟩ := o
  obtain ⟨p⟩ := p
  dsimp only at *
  subst h1
  simp only [List.size_toArray] at *
  have mi : m + 1 ≤ i := by omega
  refine ⟨o.take m, (o.drop (m + 1)).take (i - (m + 1)), o.drop (i + 1), o.getD m default, o.getD i default, ?_, ?_, ?_, ?_, trivial, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega : m < o.length), List.getD_eq_getElem _ _ (by omega : i < o.length)]
    conv_lhs => rw [← List.take_append_drop m o, List.drop_eq_getElem_cons (by omega : m < o.length),
      ← List.take_append_drop (i - (m + 1)) (o.drop (m + 1)), List.drop_drop, show m + 1 + (i - (m + 1)) = i by omega,
      List.drop_eq_getElem_cons (by omega : i < o.length)]
  · simp; omega
  · simp; omega
  · have size : p.length = o.length := h3
    rw [List.getD_eq_getElem _ _ (by omega : m < o.length), List.getD_eq_getElem _ _ (by omega : i < o.length)]
    apply List.ext_getElem
    · simp; omega
    · intro j j1 j2
      have h := k5 (j : ℤ) (by omega)
      rw [at', at', at' _ i, List.getD_eq_getElem _ _ j1, List.getD_eq_getElem _ _ (by omega : j < o.length),
        List.getD_eq_getElem _ _ (by omega : i < o.length)] at h
      rw [h]
      have e1 : min m o.length = m := by omega
      have e2 : min (i - (m + 1)) (o.length - (m + 1)) = i - (m + 1) := by omega
      simp only [List.getElem_append, List.getElem_cons, List.length_take, List.length_drop, List.getElem_take, List.getElem_drop, e1, e2]
      by_cases c1 : j < m
      · rw [ite_eq_left (by omega), dite_eq_left c1]
      · rw [dite_eq_right c1]
        by_cases c2 : j = m
        · subst c2; simp
        · by_cases c3 : j = m + 1
          · subst c3; simp
          · have c4 : j - m ≠ 0 := by omega
            have c5 : j - m - 1 ≠ 0 := by omega
            rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right c4, dite_eq_right c5]
            by_cases c6 : j ≤ i
            · rw [ite_eq_left (by omega), dite_eq_left (by omega), show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, at',
                List.getD_eq_getElem _ _ (by omega : j - 1 < o.length)]
              congr 1; omega
            · rw [ite_eq_right (by omega), dite_eq_right (by omega)]
              congr 1; omega
  · have := k3; rw [at' _ i, show ((m : ℤ) + 1 - 1) = (m : ℕ) by omega, at'] at this; exact this
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    simp only [List.length_take, List.length_drop] at hj
    have := k4 ((m + 1 + j : ℕ) : ℤ) (by omega) (by omega)
    rw [at' _ i, at'] at this
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by omega : m + 1 + j < o.length)] at this
    exact this

/-! ## The state of a set of candidates -/

/-- A set of candidates answers the policy it was made with, and no failure before the first point; a failure noted is the one read and the one
saved, and a copy of the set keeps it. -/
theorem s3_alternatives (items : Array (alternatives.Item α)) (grids : Option (Gen.network.GridContext α)) (p : alternatives.BestPolicy)
    (s t : alternatives.SourceAxes α) (first : alternatives.FirstAxis) (f : Option String) :
    let made := alternatives.Alternatives.new items grids p s t first
    let noted := { made with last_failure := f }
    made.policy' = p ∧ made.last_failure_value = none ∧ noted.policy' = p ∧ noted.lock_last_failure = f ∧ noted.last_failure_value = f ∧
      noted.save_state.last_failure = f ∧ noted.clone.last_failure_value = f ∧ noted.clone.policy' = p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The metadata -/

/-- What is put in a title, an epoch or an extent is what is read from it, and an extent holds the four parts it is given. -/
theorem s3_metadata (title : String) (epoch : Measure α) (d : Option String) (g : Array (BoundingBox α)) (v : Array (VerticalExtent α))
    (t : Array TemporalExtent) :
    (metadata.Citation.new (α := α) title).title' (α := α) = some title ∧ (metadata.DataEpoch.new epoch).coordinate_epoch' = epoch ∧
      (metadata.Extent.create d g v t).description' = d ∧ (metadata.Extent.create d g v t).geographic_elements = g ∧
      (metadata.Extent.create d g v t).vertical = v ∧ (metadata.Extent.create d g v t).temporal = t := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The grids of the registry -/

/-- The parameter of a grid: the name, the code of EPSG written as a number, and the file as its value. -/
theorem s3_epsg_parameter (code : ℤ) (name file : String) :
    (proj_grid_substitution.epsg_parameter (α := α) code name file).name = name ∧
      (proj_grid_substitution.epsg_parameter (α := α) code name file).code_space = "EPSG" ∧
      (proj_grid_substitution.epsg_parameter (α := α) code name file).code = toString code ∧
      (proj_grid_substitution.epsg_parameter (α := α) code name file).value = .Filename file := ⟨rfl, rfl, rfl, rfl⟩

/-- The grid of PROJ for a grid, with its format, is read in the first row the registry gives for its name, and is to be read backwards
exactly when that row says 1; there is none exactly when there is no row, and it fails exactly when the registry does, for the same reason. -/
theorem s3_alternative_format (db : DatabaseContext α) (original : String) :
    let asked := db.query "SELECT proj_grid_name, proj_grid_format, inverse_direction FROM grid_alternatives WHERE original_grid_name = ? AND proj_grid_name <> ''" #[original]
    (∀ e, db.proj_grid_alternative_format original = .error e ↔ asked = .error e) ∧
      (db.proj_grid_alternative_format original = .ok none ↔ asked = .ok #[]) ∧
      ∀ name format backwards, db.proj_grid_alternative_format original = .ok (some (name, format, backwards)) ↔
        ∃ rows r, asked = .ok rows ∧ rows[0]? = some r ∧ name = (Rs.idx r 0).text ∧ format = (Rs.idx r 1).text ∧
          (backwards = true ↔ (Rs.idx r 2).text = "1") := by
  intro asked
  unfold DatabaseContext.proj_grid_alternative_format
  change (∀ e, (asked >>= _) = _ ↔ _) ∧ ((asked >>= _) = _ ↔ _) ∧ ∀ _ _ _, (asked >>= _) = _ ↔ _
  clear_value asked
  cases asked with
  | error x => exact ⟨fun e => ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun _ _ _ => ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩⟩
  | ok rows =>
    refine ⟨fun e => ⟨fun h => (by cases h), fun h => (by cases h)⟩, ?_, fun name format backwards => ?_⟩
    · change Except.ok (Option.map _ rows[0]?) = _ ↔ _
      simp
    · change Except.ok (Option.map _ rows[0]?) = _ ↔ _
      cases hr : rows[0]? with
      | none => simp [hr]
      | some r =>
        simp only [Option.map_some, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rows, r, rfl, hr, rfl, rfl, by simp⟩
        · rintro ⟨_, r', rfl, h, rfl, rfl, h2⟩
          rw [hr] at h; cases h
          refine ⟨rfl, rfl, ?_⟩
          cases backwards <;> simp_all

end ProjModel.S3Iso
