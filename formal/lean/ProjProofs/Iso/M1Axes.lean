import ProjProofs.Iso.ModelAxisEquiv
import ProjProofs.Iso.Equiv

/-! # `iso19111::equiv`: axes, epochs and parameters compared by the identification -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- The meridian of an axis counts by the number written, whatever its unit. -/
theorem m1_meridian_value (a : Axis ℝ) (m : Meridian ℝ) :
    meridian_value (a.with_meridian m) = some m.longitude.value ∧ (a.meridian = none → meridian_value a = none) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [meridian_value, Axis.meridian', h]

/-- Two parameter values of a spherical pair agree only when both are measures, with the same number and the same unit name. -/
theorem m1_parameter_value_iff (p q : Parameter ℝ) : parameter_value_equivalent p q = true ↔
    ∃ a b : Measure ℝ, p.value = .Measure a ∧ q.value = .Measure b ∧ a.value = b.value ∧ a.unit.name = b.unit.name := by
  unfold parameter_value_equivalent Parameter.value'
  cases p.value <;> cases q.value <;>
    simp [Measure.value', Measure.unit', UnitOfMeasure.name']
  exact fun _ => decide_eq_true_iff

theorem m1_parameter_value_comm (p q : Parameter ℝ) : parameter_value_equivalent p q = parameter_value_equivalent q p := by
  rw [Bool.eq_iff_iff, m1_parameter_value_iff, m1_parameter_value_iff]
  constructor <;> rintro ⟨a, b, h1, h2, h3, h4⟩ <;> exact ⟨b, a, h2, h1, h3.symm, h4.symm⟩

/-- An axis has its own direction and unit. -/
theorem m1_direction_and_unit_refl (a : Axis ℝ) : direction_and_unit a a = true := by
  unfold direction_and_unit
  simp only [decide_true, Bool.true_and, num_sub, sub_self, num_abs, abs_zero, num_mul, num_le, decide_eq_true_eq]
  positivity

/-- Lists of axes that agree have one length, and axis by axis the same direction and kind of unit. -/
theorem m1_directions_and_units (l r : Array (Axis ℝ)) (h : directions_and_units l r = true) :
    l.size = r.size ∧ ∀ (i : ℕ) (h1 : i < l.size) (h2 : i < r.size),
      l[i].direction = r[i].direction ∧ l[i].unit.kind = r[i].unit.kind ∧
        |l[i].unit.factor - r[i].unit.factor| ≤ 1.0e-10 * |l[i].unit.factor| := by
  unfold directions_and_units at h
  rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Int.ofNat.inj h1, fun i a b => ?_⟩
  have := h2 i (by simp; omega)
  simp only [Array.getElem_zip, direction_and_unit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem m1_directions_and_units_refl (l : Array (Axis ℝ)) : directions_and_units l l = true := by
  unfold directions_and_units
  rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [Array.getElem_zip]
  exact m1_direction_and_unit_refl _

/-- Two axes listed the other way round agree only in the implicit order. -/
theorem m1_geographic_axes (l r : GeographicCRS ℝ) (o : IdentifyAxisOrder) : geographic_axes_for_identify l r o = true ↔
    directions_and_units l.coordinate_system.axes r.coordinate_system.axes = true ∨
      (o = .Implicit ∧ l.coordinate_system.axes.size = 2 ∧ r.coordinate_system.axes.size = 2 ∧
        direction_and_unit (Rs.idx l.coordinate_system.axes 0) (Rs.idx r.coordinate_system.axes 1) = true ∧
        direction_and_unit (Rs.idx l.coordinate_system.axes 1) (Rs.idx r.coordinate_system.axes 0) = true) := by
  have e (n : ℕ) : Int.ofNat n = 2 ↔ n = 2 := by simp only [Int.ofNat_eq_natCast]; omega
  change _ ↔ directions_and_units l.coordinate_system'.axes' r.coordinate_system'.axes' = true ∨
      (o = .Implicit ∧ l.coordinate_system'.axes'.size = 2 ∧ r.coordinate_system'.axes'.size = 2 ∧
        direction_and_unit (Rs.idx l.coordinate_system'.axes' 0) (Rs.idx r.coordinate_system'.axes' 1) = true ∧
        direction_and_unit (Rs.idx l.coordinate_system'.axes' 1) (Rs.idx r.coordinate_system'.axes' 0) = true)
  unfold geographic_axes_for_identify
  simp only [id_run, id_pure]
  by_cases h : directions_and_units l.coordinate_system'.axes' r.coordinate_system'.axes' = true
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]
    simp only [h, Bool.false_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq, e, and_assoc]

/-- In the exact order, a match means the same number of axes with the same directions. -/
theorem m1_geographic_axes_exact (l r : GeographicCRS ℝ) : geographic_axes_for_identify l r .Exact =
    directions_and_units l.coordinate_system.axes r.coordinate_system.axes := by
  rw [Bool.eq_iff_iff, m1_geographic_axes]
  simp

/-- A geographic or geocentric system has its own axes; a spherical one never matches, in either order. -/
theorem m1_identify_axes (g : GeodeticCRS ℝ) (o : IdentifyAxisOrder) :
    identify_axes_match g g o = true ↔ ∀ s, g ≠ .Spherical s := by
  cases g with
  | Geographic g =>
    refine iff_of_true ?_ (fun s h => by cases h)
    exact (m1_geographic_axes g g o).mpr (.inl (m1_directions_and_units_refl _))
  | Geocentric g => exact iff_of_true (m1_directions_and_units_refl _) (fun s h => by cases h)
  | Spherical g => exact iff_of_false (by simp [identify_axes_match]) (fun h => h g rfl)

/-- What matches in the exact order matches in the implicit one. -/
theorem m1_identify_axes_mono (g c : GeodeticCRS ℝ) (h : identify_axes_match g c .Exact = true) : identify_axes_match g c .Implicit = true := by
  cases g <;> cases c <;> try cases h
  · exact (m1_geographic_axes _ _ _).mpr (.inl ((m1_geographic_axes_exact _ _).symm.trans h))
  · exact h

/-- The swapped comparison is one of two geographic systems of 2 or 3 axes, whose candidate has no PROJ.4 extension; and the
first axis of one then has the direction of the second of the other. -/
theorem m1_identify_swapped (g c : GeodeticCRS ℝ) (h : identify_axes_swapped g c = true) :
    ∃ l r : GeographicCRS ℝ, g = .Geographic l ∧ c = .Geographic r ∧ r.identified.extension_proj4 = none ∧
      (l.coordinate_system.axes.size = 2 ∨ l.coordinate_system.axes.size = 3) ∧
      l.coordinate_system.axes.size = r.coordinate_system.axes.size ∧
      (Rs.idx l.coordinate_system.axes 1).direction = (Rs.idx r.coordinate_system.axes 0).direction ∧
      (Rs.idx l.coordinate_system.axes 0).direction = (Rs.idx r.coordinate_system.axes 1).direction := by
  cases g <;> cases c <;> try cases h
  rename_i l r
  refine ⟨l, r, rfl, rfl, ?_⟩
  unfold identify_axes_swapped at h
  simp only [id_run, id_pure, id_bind, EllipsoidalCS.axes', GeographicCRS.coordinate_system'] at h
  split_ifs at h with h1 h2
  · have n : r.identified.extension_proj4 = none := by simpa using h1
    rw [Bool.and_eq_true] at h2
    have lo := of_decide_eq_true h2.1
    have hi := of_decide_eq_true h2.2
    simp only [Int.ofNat_eq_natCast] at lo hi
    obtain ⟨s, d⟩ := m1_directions_and_units _ _ h
    simp only [Rs.setIdx, Array.size_setIfInBounds] at s
    have b0 : Rs.idx (Rs.setIdx (Rs.setIdx l.coordinate_system.axes 0 (Rs.idx l.coordinate_system.axes 1)) 1
        (Rs.idx l.coordinate_system.axes 0)) 0 = Rs.idx l.coordinate_system.axes 1 := by
      rw [idx_setIdx _ _ _ _ (by norm_num) (by norm_num) (by simp [Rs.setIdx]; omega), if_neg (by norm_num),
        idx_setIdx _ _ _ _ (by norm_num) (by norm_num) (by simp; omega), if_pos rfl]
    have b1 : Rs.idx (Rs.setIdx (Rs.setIdx l.coordinate_system.axes 0 (Rs.idx l.coordinate_system.axes 1)) 1
        (Rs.idx l.coordinate_system.axes 0)) 1 = Rs.idx l.coordinate_system.axes 0 := by
      rw [idx_setIdx _ _ _ _ (by norm_num) (by norm_num) (by simp [Rs.setIdx]; omega), if_pos rfl]
    have a0 := (d 0 (by simp [Rs.setIdx]; omega) (by omega)).1
    have a1 := (d 1 (by simp [Rs.setIdx]; omega) (by omega)).1
    refine ⟨n, by omega, s, ?_, ?_⟩
    · rw [← b0, idx_eq _ 0 (by simp [Rs.setIdx]; omega), idx_eq r.coordinate_system.axes 0 (by simp; omega)]
      exact a0
    · rw [← b1, idx_eq _ 1 (by simp [Rs.setIdx]; omega), idx_eq r.coordinate_system.axes 1 (by simp; omega)]
      exact a1

end ProjModel.Gen.iso19111.equiv
