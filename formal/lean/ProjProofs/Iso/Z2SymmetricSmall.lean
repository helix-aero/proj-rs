import ProjProofs.Iso.Z2SymmetricDb
import ProjModel.Gen.iso19111.factory.s09
import ProjModel.Gen.iso19111.bound_ops.s03
import ProjModel.Gen.iso19111.bound_ops.s09
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.identify.s06
import ProjModel.Gen.iso19111.wkt_import.s11

/-! # The comparisons the search of operations and the readers make: same answer in both orders -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- Two CRS by the identifier the database gives them, or by what they hold. -/
theorem z2_registered_comm (l r : Crs ℝ) : factory.same_registered_crs l r = factory.same_registered_crs r l := by
  have e : ∀ a b : String, Rs.eqIgnoreCase a b = Rs.eqIgnoreCase b a := same_name_comm
  unfold factory.same_registered_crs
  rw [crs_is_equivalent_to_comm l r]
  cases Rs.getO l.identifiers 0 <;> cases Rs.getO r.identifiers 0 <;> simp only
  rename_i a b
  rw [e a.code_space']
  simp only [eq_comm (a := a.code')]

/-- The axes of two CRS in the search of operations. -/
theorem z2_same_system_comm (l r : Crs ℝ) : factory.same_coordinate_system l r = factory.same_coordinate_system r l := by
  have k : ∀ a b : Array (String × ℝ × String),
      (decide (Int.ofNat a.size = Int.ofNat b.size) && (a.zip b).all fun x => (decide (x.1.1 = x.2.1) && decide (x.1.2.2 = x.2.2.2)) &&
        close_si x.1.2.1 x.2.2.1 1.0e-10) =
      (decide (Int.ofNat b.size = Int.ofNat a.size) && (b.zip a).all fun x => (decide (x.1.1 = x.2.1) && decide (x.1.2.2 = x.2.2.2)) &&
        close_si x.1.2.1 x.2.2.1 1.0e-10) := by
    intro a b
    have z := zip_all_comm (fun x y : String × ℝ × String => (decide (x.1 = y.1) && decide (x.2.2 = y.2.2)) && close_si x.2.1 y.2.1 1.0e-10)
      (fun x y => by rw [close_si_comm]; simp only [eq_comm]) a.toList b.toList
    rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
    simp only [eq_comm]
  exact k _ _

/-- Two CRS at the ends of a bound operation. -/
theorem z2_bound_crs_comm (l r : Crs ℝ) : bound_ops.crs_equivalent l r = bound_ops.crs_equivalent r l := by
  unfold bound_ops.crs_equivalent
  cases factory.geographic_of l <;> cases factory.geographic_of r <;> simp only
  · exact crs_is_equivalent_to_comm _ _
  · exact crs_is_equivalent_to_comm _ _
  · exact crs_is_equivalent_to_comm _ _
  · exact z1_geographic_comm _ _ _

/-- The datums of two CRS of a bound operation. -/
theorem z2_bound_datums_comm (l r : Crs ℝ) : bound_ops.datums_equivalent l r = bound_ops.datums_equivalent r l := by
  unfold bound_ops.datums_equivalent datum_equivalent_to_frame
  cases geodetic_frame l <;> cases geodetic_frame r <;>
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
  exact z1_frame_comm _ _ _

/-- The datums of the bases of two projected CRS. -/
theorem z2_loose_datum_comm (l r : ProjectedCRS ℝ) : identify.datum_equivalent_loose l r = identify.datum_equivalent_loose r l := by
  unfold identify.datum_equivalent_loose meridian_equivalent
  simp only [id_run, id_pure, id_bind]
  cases identify.owning_frame l.base_crs <;> cases identify.owning_frame r.base_crs <;> simp only
  rename_i a b
  have e : same_epoch a.frame_reference_epoch b.frame_reference_epoch = same_epoch b.frame_reference_epoch a.frame_reference_epoch := by
    unfold same_epoch
    cases a.frame_reference_epoch <;> cases b.frame_reference_epoch <;> simp only [num_eq, eq_comm]
  rw [e, models_equivalent_comm, Same.meridian_comm, z1_ellipsoid_parameters_comm, equivalent_name_bigger_differences_comm]
  congr 4
  simp only [Bool.or_assoc]
  congr 1
  rw [Bool.or_comm]
  congr 1 <;> rw [Bool.and_comm]

/-- The ellipsoids and the prime meridians of two CRS. -/
theorem z2_shape_comm (l r : Crs ℝ) : geodetic_ops.same_ellipsoid l r = geodetic_ops.same_ellipsoid r l ∧
    geodetic_ops.same_prime_meridian l r = geodetic_ops.same_prime_meridian r l := by
  constructor
  · unfold geodetic_ops.same_ellipsoid
    simp only [id_run, id_pure, id_bind]
    cases geodetic_frame l <;> cases geodetic_frame r <;> simp only
    exact z1_ellipsoid_comm _ _ _
  · unfold geodetic_ops.same_prime_meridian
    simp only [num_eq, eq_comm]

/-- The base of a projected CRS and a geographic CRS. -/
theorem z2_base_comm (l r : GeographicCRS ℝ) : same_geographic_base l r = same_geographic_base r l := by
  unfold same_geographic_base frame_equivalent
  simp only [id_run, id_pure, id_bind]
  cases datum_frame l <;> cases datum_frame r <;> simp only
  rename_i a b
  rw [z1_frame_comm a b]
  split
  · rfl
  cases Option.map Axis.unit' (Rs.getO l.coordinate_system'.axes' 0) <;> cases Option.map Axis.unit' (Rs.getO r.coordinate_system'.axes' 0) <;>
    simp only [num_eq, eq_comm]

/-- The datums of two vertical CRS, an ensemble read in any database. -/
theorem z2_vertical_datum_comm (l r : VerticalCRS ℝ) (db : factory.DatabaseContext ℝ) : l.same_datum r db = r.same_datum l db := by
  unfold VerticalCRS.same_datum
  cases l.datum_non_null db <;> cases r.datum_non_null db <;> simp only
  exact z1_vertical_comm _ _ _

/-- Two geodetic CRS of any kind for `identify`, with any database. -/
theorem z2_geodetic_with_db_comm (l r : GeodeticCRS ℝ) (c : Equivalence) (db : factory.DatabaseContext ℝ) :
    identify.geodetic_equivalent_with_database l r c db = identify.geodetic_equivalent_with_database r l c db := by
  unfold identify.geodetic_equivalent_with_database
  cases l <;> cases r <;> simp only <;>
    first
      | exact z2_geographic_db_comm _ _ _ _
      | exact z1_geodetic_comm _ _ _

private theorem chained_comm (f : Crs ℝ → Crs ℝ → Bool) (ih : ∀ l r, f l r = f r l) (l r : Crs ℝ) :
    wkt_import.are_more_or_less_equivalent.once f l r = wkt_import.are_more_or_less_equivalent.once f r l := by
  unfold wkt_import.are_more_or_less_equivalent.once
  simp only [id_run, id_pure, id_bind]
  have s := z2_crs_comm l r .Equivalent
  simp only [and_comm (a := l.identifiers.size = 1), eq_comm (a := (Rs.idx l.identifiers 0).code'),
    eq_comm (a := (Rs.idx l.identifiers 0).code_space')]
  cases l <;> cases r <;> simp only [s, z1_geographic_comm, GeographicCRS.is_equivalent_to_with, ih, Bool.false_eq_true, not_false_eq_true,
    not_true, if_true, if_false]
  rfl

theorem z2_chained_deep (n : ℕ) : ∀ l r : Crs ℝ,
    wkt_import.are_more_or_less_equivalent.deep n l r = wkt_import.are_more_or_less_equivalent.deep n r l := by
  induction n with
  | zero => intro l r; rfl
  | succ n ih => exact chained_comm _ ih

/-- The ends of two steps of a concatenated operation: the same identifier, or equivalent, a compound CRS standing for its height. -/
theorem z2_chained_comm (l r : Crs ℝ) : wkt_import.are_more_or_less_equivalent l r = wkt_import.are_more_or_less_equivalent r l :=
  z2_chained_deep (Rs.loopFuel + 1) l r

end ProjModel.Gen.iso19111.equiv
