import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.proj_grid_substitution.s00
import ProjModel.Gen.iso19111.proj_grid_substitution.s01
import ProjModel.Gen.iso19111.proj_grid_substitution.s02
import ProjModel.Gen.iso19111.proj_grid_substitution.s04

/-! # Grid names of PROJ in place of those of the registry -/

namespace ProjModel.M8GridSubstitution

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.proj_grid_substitution

/-- Only an EPSG method has a code here: with another authority the answer is 0, whatever the code says. -/
theorem m8_epsg_method_code (t : Transformation α) (h : t.method.code_space ≠ "EPSG") : epsg_method_code t = 0 := by
  unfold epsg_method_code
  exact ite_eq_right h

/-- The file name comes from a parameter of the operation, found by its EPSG code or by its name. -/
theorem m8_file_value_sound (t : Transformation α) (c : ℤ) (n f : String) (h : file_value t c n = some f) :
    ∃ p ∈ t.parameters, p.value = .Filename f ∧ ((p.code_space = "EPSG" ∧ p.code = toString c) ∨ p.name = n) := by
  unfold file_value at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, hv⟩ := h
  have v : p.value = .Filename f := by
    cases e : p.value <;> rw [e] at hv <;> first | (cases hv; rfl) | cases hv
  rcases Option.or_eq_some_iff.1 hp with g | ⟨-, g⟩
  · have a := Array.find?_some g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at a
    exact ⟨p, Array.mem_of_find?_eq_some g, v, Or.inl a⟩
  · have a := Array.find?_some g
    simp only [decide_eq_true_eq] at a
    exact ⟨p, Array.mem_of_find?_eq_some g, v, Or.inr a⟩

/-- The EPSG code wins over the name: with a parameter of that code first, the name is not looked at. -/
theorem m8_file_value_code (t : Transformation α) (c : ℤ) (n f : String) (p : Parameter α) (l : List (Parameter α))
    (e : t.parameters = ⟨p :: l⟩) (h : p.code_space = "EPSG") (k : p.code = toString c) (v : p.value = .Filename f) :
    file_value t c n = some f := by
  unfold file_value
  simp [e, h, k, v]

/-- The substituted operation keeps the name, the remarks, the domains, the accuracy and the interpolation CRS; it is
neither inverted, nor a ballpark, nor a point motion, and every identifier says `DERIVED_FROM`. -/
theorem m8_similar_operation (t : Transformation α) (m : OperationMethod α) (p : Array (Parameter α)) (s g : Option (Crs α)) :
    (similar_operation t m p s g).name = t.name
      ∧ (similar_operation t m p s g).identified.remarks = t.identified.remarks
      ∧ (similar_operation t m p s g).identified.domains = t.identified.domains
      ∧ (similar_operation t m p s g).accuracy = t.accuracy
      ∧ (similar_operation t m p s g).interpolation = t.interpolation
      ∧ (similar_operation t m p s g).method = m ∧ (similar_operation t m p s g).parameters = p
      ∧ (similar_operation t m p s g).source = s ∧ (similar_operation t m p s g).target = g
      ∧ (similar_operation t m p s g).inverted = false ∧ (similar_operation t m p s g).ballpark = false
      ∧ (similar_operation t m p s g).identified.identifiers
          = t.identified.identifiers.map (fun i => Identifier.new (α := α) ("DERIVED_FROM(" ++ i.code_space ++ ")") i.code) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The method keeps its name and its code; its list of parameters is emptied. -/
theorem m8_similar_method (t : Transformation α) :
    similar_method t = { t.method with parameters := #[] } := rfl

/-- The GTiff operation has one parameter, the PROJ file, and `GENERAL_SHIFT_GTIFF` is for the two NADCON5 methods only. -/
theorem m8_gtiff_horizontal (t : Transformation α) (m : ℤ) (f : String) :
    (∃ p, (gtiff_horizontal t m f).parameters = #[p] ∧ p.value = .Filename f)
      ∧ (m = 1074 ∨ m = 1075 → (gtiff_horizontal t m f).method.name = "GENERAL_SHIFT_GTIFF")
      ∧ (m ≠ 1074 → m ≠ 1075 → (gtiff_horizontal t m f).method.name = "HORIZONTAL_SHIFT_GTIFF") := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : m = 1075
    · subst h; exact ⟨_, rfl, rfl⟩
    · refine ⟨epsg_parameter 8656 "Latitude and longitude difference file" f, ?_, rfl⟩
      unfold gtiff_horizontal
      simp only [METHOD_NADCON5_3D, h, ite_false]; rfl
  · rintro (rfl | rfl) <;> rfl
  · intro h k
    have e : ¬ (m = METHOD_NADCON5_2D (α := α) ∨ m = METHOD_NADCON5_3D (α := α)) := by
      rintro (g | g)
      · exact h g
      · exact k g
    unfold gtiff_horizontal
    simp only [e, decide_false, Bool.false_eq_true, ite_false]; rfl

/-- Each rule leaves an operation of another method alone: no substitution, and the database is not asked. -/
theorem m8_other_method (t : Transformation α) (db : factory.DatabaseContext α) :
    (epsg_method_code t ≠ 1087 → geocentric_grid t db = .ok none)
      ∧ (bound.is_gravity_related_height t = false → geoid_model t db = .ok none)
      ∧ (t.point_motion = false → point_motion_grid t db = .ok none)
      ∧ (epsg_method_code t ≠ 9658 → (REGULAR_VERTICAL_GRID_METHODS (α := α)).contains (epsg_method_code t) = false →
          vertical_grid t db = .ok none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h k => ?_⟩
  · unfold geocentric_grid; rw [ite_eq_left (show epsg_method_code t ≠ METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_IGN (α := α) from h)]; rfl
  · unfold geoid_model; rw [ite_eq_left (by rw [h]; decide)]; rfl
  · unfold point_motion_grid; rw [ite_eq_left (by unfold Transformation.is_point_motion; rw [h]; decide)]; rfl
  · unfold vertical_grid
    have : (epsg_method_code t ≠ METHOD_VERTCON (α := α)) ∧ ¬ ((REGULAR_VERTICAL_GRID_METHODS (α := α)).contains (epsg_method_code t) = true) :=
      ⟨h, by rw [k]; decide⟩
    simp only []
    rw [ite_eq_left this]; rfl

/-- With a method of no known family, none of the rules on velocity and offset files answers. -/
theorem m8_no_epsg_method (t : Transformation α) (db : factory.DatabaseContext α) (h : epsg_method_code t = 0) :
    single_file_grid t db = .ok none ∧ velocity_grids t db = .ok none ∧ horizontal_grid t db = .ok none := by
  refine ⟨?_, ?_, ?_⟩
  · unfold single_file_grid; simp only [h]; rfl
  · unfold velocity_grids; simp only [h]; rfl
  · unfold horizontal_grid; simp only [h]; rfl

/-- A method that asks for a file which the operation does not name: nothing is substituted. -/
theorem m8_no_file (t : Transformation α) (db : factory.DatabaseContext α) (h : t.parameters = #[]) :
    geocentric_grid t db = .ok none ∧ geoid_model t db = .ok none ∧ vertical_grid t db = .ok none := by
  have f (c : ℤ) (n : String) : file_value t c n = none := by unfold file_value; simp [h]
  refine ⟨?_, ?_, ?_⟩
  · unfold geocentric_grid; simp only [f]; split <;> rfl
  · unfold geoid_model; simp only [f]; split <;> rfl
  · unfold vertical_grid; simp only [f]; split <;> rfl

/-- `substitute_proj_alternative_grid_names`: an operation without an EPSG method, that is neither a point motion nor a transform to
gravity-related heights, keeps its files; this is not an error. -/
theorem m8_substitute_none (t : Transformation α) (db : factory.DatabaseContext α) (h : epsg_method_code t = 0)
    (p : t.point_motion = false) (g : bound.is_gravity_related_height t = false) :
    substitute_proj_alternative_grid_names t db = .ok none := by
  have o := m8_other_method t db
  have n := m8_no_epsg_method t db h
  have a := o.1 (by rw [h]; decide)
  have b := o.2.1 g
  have c := o.2.2.1 p
  have d := o.2.2.2 (by rw [h]; decide)
    (by rw [h]; exact (by simp : (#[1071, 1080, 1084, 1085, 1101, 1112, 1126, 1129] : Array ℤ).contains 0 = false))
  unfold substitute_proj_alternative_grid_names
  rw [a, b, c, d, n.1, n.2.1, n.2.2]
  rfl

end ProjModel.M8GridSubstitution
