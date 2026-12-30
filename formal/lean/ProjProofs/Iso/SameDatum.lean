import ProjProofs.Iso.ModelAxisEquiv
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.model.s04

/-! # "Same datum": what the operation factory may treat as one place -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv.Same

open LotC Gen.iso19111.model Gen.iso19111.equiv Gen.iso19111.geodetic_ops

/-- A strictly equivalent pair of datums has the same semi-major axis, inverse flattening and semi-minor axis in SI, to
the last digit, and prime meridians within `1e-12` radian. -/
theorem frame_strict_exact (f g : GeodeticReferenceFrame ℝ) (h : frame_equivalent_by f g .Strict = true) :
    f.ellipsoid'.semi_major_axis.si_value = g.ellipsoid'.semi_major_axis.si_value ∧
      f.ellipsoid'.inverse_flattening' = g.ellipsoid'.inverse_flattening' ∧
      (f.ellipsoid'.semi_minor_axis.map fun m => m.si_value) = (g.ellipsoid'.semi_minor_axis.map fun m => m.si_value) ∧
      |f.prime_meridian'.longitude'.si_value - g.prime_meridian'.longitude'.si_value| ≤ 1e-12 := by
  unfold frame_equivalent_by at h
  rw [if_pos rfl] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, e⟩, m⟩ := h
  unfold ellipsoid_equivalent_by at e
  simp only [Bool.and_eq_true, decide_eq_true_eq, num_eq] at e
  unfold meridian_equivalent_criterion at m
  rw [if_pos rfl, Bool.and_eq_true, decide_eq_true_eq] at m
  refine ⟨e.1.1.2, e.1.2, ?_, m.2.trans (le_of_eq (by show (1.0e-12 : ℝ) = 1e-12; norm_num))⟩
  have s := e.2
  revert s
  cases f.ellipsoid'.semi_minor_axis <;> cases g.ellipsoid'.semi_minor_axis <;> simp

private theorem same_geodetic_datum_some (l r : Crs ℝ) (h : same_geodetic_datum l r = true) :
    ∃ f g, geodetic_frame l = some f ∧ geodetic_frame r = some g ∧ frame_equivalent_by f g .Strict = true ∧
      (f.identified.name = "unknown" ↔ g.identified.name = "unknown") := by
  unfold same_geodetic_datum at h
  cases a : geodetic_frame l with
  | none => simp [a, id_run] at h
  | some f =>
    cases b : geodetic_frame r with
    | none => simp [a, b, id_run] at h
    | some g =>
      simp only [a, b, id_run, id_pure, id_bind] at h
      split_ifs at h with u
      refine ⟨f, g, rfl, rfl, h, ?_⟩
      simpa using u

/-- `isSameGeodeticDatum` accepts only CRS that both have a datum with exactly the same ellipsoid, meridians within
`1e-12` radian, and it never mixes an `unknown` datum with a named one. -/
theorem same_geodetic_datum_exact (l r : Crs ℝ) (h : same_geodetic_datum l r = true) :
    ∃ f g, geodetic_frame l = some f ∧ geodetic_frame r = some g ∧
      (f.identified.name = "unknown" ↔ g.identified.name = "unknown") ∧
      f.ellipsoid'.semi_major_axis.si_value = g.ellipsoid'.semi_major_axis.si_value ∧
      f.ellipsoid'.inverse_flattening' = g.ellipsoid'.inverse_flattening' ∧
      |f.prime_meridian'.longitude'.si_value - g.prime_meridian'.longitude'.si_value| ≤ 1e-12 := by
  obtain ⟨f, g, a, b, e, u⟩ := same_geodetic_datum_some l r h
  obtain ⟨x, y, -, z⟩ := frame_strict_exact f g e
  exact ⟨f, g, a, b, u, x, y, z⟩

/-- Its answer does not depend on the order of the two CRS, when the deformation models of the datums compare alike. -/
theorem same_geodetic_datum_comm (l r : Crs ℝ) (hm : ∀ f g, geodetic_frame l = some f → geodetic_frame r = some g →
    ModelsAgree (geodetic_motion f) (geodetic_motion g)) : same_geodetic_datum l r = same_geodetic_datum r l := by
  unfold same_geodetic_datum
  revert hm
  cases geodetic_frame l with
  | none => cases geodetic_frame r <;> simp [id_run]
  | some f =>
    cases geodetic_frame r with
    | none => simp [id_run]
    | some g =>
      intro hm
      simp only [id_run, id_pure, id_bind]
      unfold frame_equivalent
      rw [frame_strict_comm _ _ (hm _ _ rfl rfl)]
      simp only [ne_comm]

/-- Identification: an ellipsoid accepted by `ellipsoid_parameters_match`, "Clarke 1880 mod." apart, has the semi-major
axis within `1e-10` and the inverse flattening within `1e-10 · max(|1/f|, 1)` of the left one. -/
theorem ellipsoid_parameters_bound (l r : Ellipsoid ℝ) (hl : l.name ≠ "Clarke 1880 mod.")
    (hr : r.name ≠ "Clarke 1880 mod.") (h : ellipsoid_parameters_match l r = true) :
    |l.semi_major_axis.si_value - r.semi_major_axis.si_value| ≤ 1e-10 * |l.semi_major_axis.si_value| ∧
      |l.inverse_flattening' - r.inverse_flattening'| ≤ 1e-10 * max |l.inverse_flattening'| 1 := by
  have t : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  unfold ellipsoid_parameters_match at h
  simp only [id_run, id_pure, id_bind, hl, hr, or_self, if_false, t, o, num_abs, num_sub, num_mul, num_max,
    num_ofScientific] at h
  by_cases m : |l.semi_major_axis.si_value - r.semi_major_axis.si_value| > 1e-10 * |l.semi_major_axis.si_value|
  · simp [m] at h
  · simp [m] at h
    exact ⟨not_lt.mp m, h⟩

private theorem all_zip_swap {β : Type} (p : β × β → Bool) (h : ∀ a b, p (a, b) = p (b, a)) (l r : List β) :
    (l.zip r).all p = (r.zip l).all p := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => cases r <;> simp [h, ih]

/-- `axisReversal`: the unit factors are compared to `1e-12` absolute, and the answer does not depend on the order. -/
theorem coordinate_systems_comm (l r : GeographicCRS ℝ) :
    coordinate_systems_equivalent l r = coordinate_systems_equivalent r l := by
  unfold coordinate_systems_equivalent
  simp only
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
  congr 1
  · exact decide_eq_decide.mpr eq_comm
  · refine all_zip_swap _ (fun a b => ?_) _ _
    simp only [eq_comm, num_abs, num_sub, abs_sub_comm]

/-- So whether a latitude/longitude swap step is needed does not depend on the direction of the transformation. -/
theorem axis_reversal_between_comm (l r : GeographicCRS ℝ) : axis_reversal_between l r = axis_reversal_between r l := by
  unfold axis_reversal_between
  rw [coordinate_systems_comm]
  rcases latitude_first l with _ | (_ | _) <;> rcases latitude_first r with _ | (_ | _) <;> rfl

end ProjModel.Gen.iso19111.equiv.Same
