import ProjProofs.Iso.RcEquivSelf
import ProjProofs.Iso.Equiv
import ProjProofs.Iso.ModelParams
import ProjModel.Gen.iso19111.model.s10

/-! # `iso19111::equiv`: what the strict comparison reads, and what the loose one adds -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- Two epochs that are strictly equivalent are so in every criterion. -/
theorem m1_epoch_mono (a b : Option ℝ) (c : Equivalence) (h : epoch_equivalent a b .Strict = true) : epoch_equivalent a b c = true := by
  by_cases hc : c = .Strict
  · exact hc ▸ h
  cases a <;> cases b
  · rfl
  · exact absurd h (by simp [epoch_equivalent])
  · exact absurd h (by simp [epoch_equivalent])
  · rename_i x y
    have e : x = y := of_decide_eq_true (p := Num.eq x y) h
    rw [e]
    exact epoch_equivalent_refl _ _

/-- An engineering system is compared by its name in the strict criterion alone; then its datum and its axes count. -/
theorem m1_engineering_crs_strict (l r : EngineeringCRS ℝ) : l.is_equivalent_to r = true ↔
    same_name (α := ℝ) l.name r.name = true ∧ l.datum'.is_equivalent_to r.datum' = true ∧ l.coordinate_system'.is_equivalent_to r.coordinate_system' = true := by
  unfold EngineeringCRS.is_equivalent_to EngineeringCRS.is_equivalent_to_with
  simp only [id_run, id_pure, if_true, Bool.and_eq_true, and_assoc]
  rfl

/-- Out of it, the name of the system is not read: only the datum and the axes, or the pair X, Y against Easting, Northing. -/
theorem m1_engineering_crs_loose (l r : EngineeringCRS ℝ) (c : Equivalence) (hc : c ≠ .Strict) : l.is_equivalent_to_with r c = true ↔
    engineering_datum_equivalent l.datum' r.datum' = true ∧
      (axes_direction_and_unit l.coordinate_system' r.coordinate_system' = true ∨ cartesian_xy_versus_en l.coordinate_system' r.coordinate_system' = true) := by
  unfold EngineeringCRS.is_equivalent_to_with
  simp only [id_run, id_pure, hc, if_false, Bool.and_eq_true, Bool.or_eq_true]

/-- The strict comparison reads the name of a unit and not its factor: two axes in a unit `foot`, one of 0.3048 m and the other of 1 m,
make systems that are strictly equivalent, and that are not so in the looser criterion. Strict does not imply loose. -/
theorem m1_strict_ignores_factor : ∃ l r : CoordinateSystem ℝ, l.is_equivalent_to r = true ∧ axes_direction_and_unit l r = false := by
  refine ⟨.Vertical (VerticalCS.create_gravity_related_height (UnitOfMeasure.new "foot" 0.3048 .Linear)),
    .Vertical (VerticalCS.create_gravity_related_height (UnitOfMeasure.new "foot" 1 .Linear)), ?_, ?_⟩
  · unfold CoordinateSystem.is_equivalent_to coordinate_system_equivalent cs_axes_match_refs
    simp [CoordinateSystem.axes, VerticalCS.create_gravity_related_height, axis_equivalent, Axis.new, Axis.name', Axis.abbreviation', Axis.direction', Axis.unit',
      UnitOfMeasure.name', UnitOfMeasure.new, meridian_value, same_name_refl]
    exact ⟨rfl, rfl⟩
  · unfold axes_direction_and_unit
    simp [CoordinateSystem.axes, VerticalCS.create_gravity_related_height, Axis.new, Axis.direction', Axis.unit',
      UnitOfMeasure.conversion_to_si, UnitOfMeasure.new]
    norm_num [abs_of_neg]

/-- With one factor for one unit name, the strict comparison does imply the loose one. -/
theorem m1_strict_implies_loose (l r : CoordinateSystem ℝ) (h : l.is_equivalent_to r = true)
    (u : ∀ a ∈ l.axes, ∀ b ∈ r.axes, a.unit.name = b.unit.name → a.unit.factor = b.unit.factor) : axes_direction_and_unit l r = true := by
  unfold CoordinateSystem.is_equivalent_to coordinate_system_equivalent cs_axes_match_refs at h
  unfold axes_direction_and_unit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨k, n, a⟩ := h
  refine ⟨⟨k, n⟩, ?_⟩
  rw [Array.all_eq_true] at a ⊢
  intro i hi
  have q := a i hi
  have hl : i < l.axes.size := by simp at hi; omega
  have hr : i < r.axes.size := by simp at hi; omega
  simp only [Array.getElem_zip] at q ⊢
  unfold axis_equivalent at q
  simp only [Bool.and_eq_true, decide_eq_true_eq] at q
  have e := u _ (Array.getElem_mem hl) _ (Array.getElem_mem hr) q.1.2
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true q.1.1.2, decide_eq_true ?_⟩
  show |l.axes[i].unit.factor - r.axes[i].unit.factor| ≤ 1.0e-10 * |l.axes[i].unit.factor|
  rw [e, sub_self, abs_zero]
  positivity

/-- Strictly equivalent geodetic frames have ellipsoids of one name and one shape, and one epoch, even when it is a shared EPSG code that makes their names agree. -/
theorem m1_frame_strict_parts (l r : GeodeticReferenceFrame ℝ) (h : l.is_equivalent_to r = true) :
    epoch_equivalent l.frame_reference_epoch r.frame_reference_epoch .Strict = true ∧ Rs.lower l.ellipsoid'.name = Rs.lower r.ellipsoid'.name ∧
      l.ellipsoid'.semi_major_axis.si_value = r.ellipsoid'.semi_major_axis.si_value ∧ l.ellipsoid'.inverse_flattening' = r.ellipsoid'.inverse_flattening' := by
  unfold GeodeticReferenceFrame.is_equivalent_to frame_equivalent frame_equivalent_by at h
  rw [if_pos rfl] at h
  simp only [Bool.and_eq_true] at h
  have e := h.1.2
  unfold ellipsoid_equivalent_by at e
  simp only [Bool.and_eq_true] at e
  refine ⟨h.1.1.1.2, ?_, of_decide_eq_true e.1.1.2, of_decide_eq_true e.1.2⟩
  have := e.1.1.1
  simpa [same_name, Rs.eqIgnoreCase] using this

/-- A vertical frame and one realized in another way are never equivalent, in any criterion. -/
theorem m1_vertical_realization (l r : VerticalReferenceFrame ℝ) (c : Equivalence) (h : l.is_equivalent_to_with r c = true) :
    l.realization_method' = r.realization_method' := by
  unfold VerticalReferenceFrame.is_equivalent_to_with vertical_equivalent at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2

end ProjModel.Gen.iso19111.equiv
