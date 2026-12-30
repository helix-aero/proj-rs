import ProjProofs.Iso.Equiv
import ProjModel.Gen.iso19111.equiv.s05

/-! # `iso19111::equiv`: axes, coordinate systems, ellipsoids, parameter names, domains -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

theorem axis_equivalent_refl (a : Axis ℝ) : axis_equivalent a a = true := by
  unfold axis_equivalent
  cases meridian_value a <;> simp [same_name_refl]

theorem axis_equivalent_comm (a b : Axis ℝ) : axis_equivalent a b = axis_equivalent b a := by
  unfold axis_equivalent
  rw [same_name_comm]
  cases meridian_value a <;> cases meridian_value b <;> simp [eq_comm]

theorem zip_all_comm {β : Type} (f : β → β → Bool) (h : ∀ a b, f a b = f b a) (l r : List β) :
    (l.zip r).all (fun x => f x.1 x.2) = (r.zip l).all (fun x => f x.1 x.2) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => cases r <;> simp [h, ih]

theorem zip_all_refl {β : Type} (f : β → β → Bool) (h : ∀ a, f a a = true) (l : List β) :
    (l.zip l).all (fun x => f x.1 x.2) = true := by
  induction l <;> simp_all

theorem cs_axes_match_refs_comm (l r : Array (Axis ℝ)) : cs_axes_match_refs l r = cs_axes_match_refs r l := by
  unfold cs_axes_match_refs
  have := zip_all_comm (axis_equivalent (α := ℝ)) axis_equivalent_comm l.toList r.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
  simp only [eq_comm (a := Int.ofNat l.size)]
  exact congrArg _ this

/-- Two coordinate systems compare the same way in either order. -/
theorem coordinate_system_equivalent_comm (l r : CoordinateSystem ℝ) :
    coordinate_system_equivalent l r = coordinate_system_equivalent r l := by
  unfold coordinate_system_equivalent
  rw [cs_axes_match_refs_comm]
  simp only [eq_comm]

theorem coordinate_system_equivalent_refl (c : CoordinateSystem ℝ) : coordinate_system_equivalent c c = true := by
  have := zip_all_refl (axis_equivalent (α := ℝ)) axis_equivalent_refl (CoordinateSystem.axes c).toList
  unfold coordinate_system_equivalent cs_axes_match_refs
  rw [← Array.all_toList, Array.toList_zip]
  simpa using this

/-- Outside `Strict`, one axis against one axis: only the direction and the size of the unit count, to `1e-10` of the
left unit. -/
theorem cs_axes_match_loose_one (a b : Axis ℝ) (c : Equivalence) (h : c ≠ .Strict) :
    cs_axes_match_for #[a] #[b] c = true ↔ a.direction' = b.direction' ∧
      |a.unit'.conversion_to_si - b.unit'.conversion_to_si| ≤ 1e-10 * |a.unit'.conversion_to_si| := by
  have l : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  unfold cs_axes_match_for
  simp [h, l, num_ofScientific]

theorem ellipsoid_equivalent_by_comm (names : String → String → Bool) (h : ∀ a b, names a b = names b a) (l r : Ellipsoid ℝ) :
    ellipsoid_equivalent_by l r names = ellipsoid_equivalent_by r l names := by
  unfold ellipsoid_equivalent_by
  rw [h]
  cases l.semi_minor_axis <;> cases r.semi_minor_axis <;> simp [eq_comm]

/-- Two parameter names are "equivalent" in either order. -/
theorem are_equivalent_parameters_comm (l r : String) :
    are_equivalent_parameters (α := ℝ) l r = are_equivalent_parameters (α := ℝ) r l := by
  unfold are_equivalent_parameters
  simp only [id_run, id_pure, eq_comm (a := folded_name (α := ℝ) l), Bool.and_comm]

/-- Names that fold to the same text are not reported: the function only knows the groups of different names. -/
theorem are_equivalent_parameters_same (n : String) : are_equivalent_parameters (α := ℝ) n n = false := by
  unfold are_equivalent_parameters
  simp

/-! ## Datums under `Strict` -/

theorem names_strict (a b : String) (f : String → String → Bool) : names_equivalent_with (α := ℝ) a b .Strict f = same_name (α := ℝ) a b := by
  rfl

theorem measure_strict_comm (a b : Measure ℝ) : measure_equivalent a b .Strict = measure_equivalent b a .Strict := by
  unfold measure_equivalent
  simp only [if_true, Measure.beq, UnitOfMeasure.eq, num_eq]
  refine decide_eq_decide.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [eq_comm (a := a.value), eq_comm (a := a.unit.name), num_abs, num_abs, num_abs, num_abs, num_sub, num_sub, num_max, num_max, abs_sub_comm, max_comm]

theorem meridian_strict_comm (a b : PrimeMeridian ℝ) :
    meridian_equivalent_criterion a b .Strict = meridian_equivalent_criterion b a .Strict := by
  unfold meridian_equivalent_criterion object_name_equivalent
  simp only [names_strict, if_true]
  rw [same_name_comm]
  congr 1
  exact decide_eq_decide.mpr (by simp only [num_abs, num_sub, num_le, abs_sub_comm])

theorem shares_epsg_code_iff (a b : GeodeticReferenceFrame ℝ) : shares_epsg_code a b = true ↔
    ∃ x ∈ a.identifiers, ∃ y ∈ b.identifiers, x.code_space = "EPSG" ∧ y.code_space = "EPSG" ∧ y.code = x.code := by
  unfold shares_epsg_code Identifier.code_space' Identifier.code'
  simp only [← Array.any_toList, List.any_eq_true, Array.mem_toList_iff, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, p, y, hy, q, r⟩; exact ⟨x, hx, y, hy, p, q, r⟩
  · rintro ⟨x, hx, y, hy, p, q, r⟩; exact ⟨x, hx, p, y, hy, q, r⟩

theorem shares_epsg_code_comm (a b : GeodeticReferenceFrame ℝ) : shares_epsg_code a b = shares_epsg_code b a := by
  rw [Bool.eq_iff_iff, shares_epsg_code_iff, shares_epsg_code_iff]
  constructor <;> rintro ⟨x, hx, y, hy, p, q, r⟩ <;> exact ⟨y, hy, x, hx, q, p, r.symm⟩

/-- The names of two deformation models compare alike in either order. See `equivalent_name_not_symmetric` for two that do not. -/
def ModelsAgree (a b : Option String) : Prop := models_equivalent (α := ℝ) a b = models_equivalent (α := ℝ) b a

/-- So it is when a datum is static, or when both name the same model. -/
theorem ModelsAgree.of (a b : Option String) (h : a = none ∨ b = none ∨ a = b) : ModelsAgree a b := by
  unfold ModelsAgree
  rcases h with rfl | rfl | rfl
  · cases b <;> rfl
  · cases a <;> rfl
  · rfl

/-- Two geodetic datums compare the same way in either order under `Strict`, when their deformation models do. -/
theorem frame_strict_comm (a b : GeodeticReferenceFrame ℝ) (hm : ModelsAgree (geodetic_motion a) (geodetic_motion b)) :
    frame_equivalent_by a b .Strict = frame_equivalent_by b a .Strict := by
  have ep : ∀ x y : Option ℝ, epoch_equivalent (α := ℝ) x y .Strict = epoch_equivalent (α := ℝ) y x .Strict := by
    intro x y; cases x <;> cases y <;> simp [epoch_equivalent, eq_comm]
  unfold frame_equivalent_by datum_name_equivalent
  simp only [names_strict, if_true]
  rw [same_name_comm, shares_epsg_code_comm, ep, meridian_strict_comm, hm,
    ellipsoid_equivalent_by_comm (same_name (α := ℝ)) same_name_comm]

/-- Engineering datums: symmetric, reflexive, and two unnamed or unknown ones match each other. -/
theorem engineering_datum_equivalent_comm (a b : EngineeringDatum ℝ) :
    engineering_datum_equivalent a b = engineering_datum_equivalent b a := by
  unfold engineering_datum_equivalent
  simp only [id_run, id_pure, and_comm, same_name_comm]

theorem engineering_datum_equivalent_refl (a : EngineeringDatum ℝ) : engineering_datum_equivalent a a = true := by
  unfold engineering_datum_equivalent
  simp only [id_run, id_pure, same_name_refl]
  split_ifs <;> rfl

theorem ellipsoid_strict_comm (a b : Ellipsoid ℝ) :
    ellipsoid_equivalent_criterion a b .Strict = ellipsoid_equivalent_criterion b a .Strict := by
  unfold ellipsoid_equivalent_criterion
  simp only [id_run, id_pure, decide_true, not_true, false_and, if_false, true_and, if_true]
  rw [same_name_comm a.name, measure_strict_comm a.semi_major_axis]
  cases a.semi_minor_axis <;> cases b.semi_minor_axis <;> cases a.declared_inverse_flattening <;>
    cases b.declared_inverse_flattening <;>
    simp only [measure_strict_comm, eq_comm, Option.isSome_some, Option.isSome_none, Bool.true_eq_false, Bool.false_eq_true]

theorem vertical_strict_comm (a b : VerticalReferenceFrame ℝ) (hm : ModelsAgree (vertical_motion a) (vertical_motion b)) :
    vertical_equivalent a b .Strict = vertical_equivalent b a .Strict := by
  have ep : ∀ x y : Option ℝ, epoch_equivalent (α := ℝ) x y .Strict = epoch_equivalent (α := ℝ) y x .Strict := by
    intro x y; cases x <;> cases y <;> simp [epoch_equivalent, eq_comm]
  unfold vertical_equivalent object_name_equivalent
  simp only [names_strict]
  rw [same_name_comm, ep, hm]
  simp only [eq_comm]

end ProjModel.Gen.iso19111.equiv

namespace ProjModel.Gen.iso19111.model

open LotC

theorem same_optional_comm (a b : Option ℝ) : same_optional a b = same_optional b a := by
  cases a <;> cases b <;> simp [same_optional, eq_comm]

/-- Domains compare the area and the four bounds, in either order; scope, vertical and temporal extents are not read. -/
theorem object_domain_equivalent (a b : ObjectDomain ℝ) :
    a.is_equivalent_to b = b.is_equivalent_to a ∧
      ∀ s v t, ObjectDomain.is_equivalent_to { a with scope := s, vertical := v, temporal := t } b = a.is_equivalent_to b := by
  refine ⟨?_, fun s v t => rfl⟩
  unfold ObjectDomain.is_equivalent_to
  rw [same_optional_comm a.south, same_optional_comm a.west, same_optional_comm a.north, same_optional_comm a.east]
  simp only [eq_comm]

end ProjModel.Gen.iso19111.model
