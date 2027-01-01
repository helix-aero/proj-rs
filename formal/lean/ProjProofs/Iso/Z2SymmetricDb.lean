import ProjProofs.Iso.Z2Symmetric
import ProjModel.Gen.iso19111.model.s05

/-! # With the database too, the order of two CRS does not count; nor does it for the units and ellipsoids of an exported operation -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

private theorem compared_names (a b : String) (s : String → Bool) (p q r t : Bool) :
    (if (a = b ∨ a = "unknown") ∨ b = "unknown" then true else if s a = true ∨ s b = true then false else ((p || q) || r) || t) =
      (if (b = a ∨ b = "unknown") ∨ a = "unknown" then true else if s b = true ∨ s a = true then false else ((q || p) || t) || r) := by
  have h : ((a = b ∨ a = "unknown") ∨ b = "unknown") = ((b = a ∨ b = "unknown") ∨ a = "unknown") := by
    rw [eq_comm (a := a), or_right_comm]
  simp only [h, or_comm (a := s a = true)]
  congr 2
  cases p <;> cases q <;> cases r <;> cases t <;> rfl

/-- The names of two datums through the official names and the aliases of the database. -/
theorem z2_frame_names_comm (a b : GeodeticReferenceFrame ℝ) (db : factory.DatabaseContext ℝ) :
    frame_names_equivalent_by_db a b db = frame_names_equivalent_by_db b a db := by
  unfold frame_names_equivalent_by_db
  simp only [id_run, id_pure]
  cases starts_with_ci (α := ℝ) a.name "D_" <;> cases starts_with_ci (α := ℝ) b.name "D_" <;>
    simp only [Bool.false_eq_true, not_false_eq_true, not_true, and_true, and_false, false_and, true_and, if_true, if_false] <;>
    first
      | exact compared_names _ _ (fun x => starts_with_ci (α := ℝ) x "Unknown based on ") _ _ _ _
      | exact congrArg₂ (· || ·) (equivalent_name_bigger_differences_comm _ _)
          (compared_names _ _ (fun x => starts_with_ci (α := ℝ) x "Unknown based on ") _ _ _ _)

/-- The datums of two CRS with the database, for the choice of an operation. -/
theorem z2_same_datum_db_comm (l r : Crs ℝ) (db : factory.DatabaseContext ℝ) :
    same_geodetic_datum_with_database l r db = same_geodetic_datum_with_database r l db := by
  unfold same_geodetic_datum_with_database frames_equivalent_with_database
  simp only [id_run, id_pure, id_bind]
  cases geodetic_frame l <;> cases geodetic_frame r <;> simp only
  rename_i a b
  have n : equivalent_name (α := ℝ) a.name b.name = equivalent_name (α := ℝ) b.name a.name := equivalent_name_comm _ _
  rw [n, z2_frame_names_comm, z1_ellipsoid_comm, Same.meridian_comm, z1_epoch_comm, models_equivalent_comm]
  simp only [eq_comm]

/-- The name of the datum replaced, or that of the ensemble when there is no datum; the axes, the ellipsoid and the prime meridian stay. -/
theorem z2_with_datum_name (g : GeographicCRS ℝ) (n : String) :
    (g.with_datum_name n).coordinate_system = g.coordinate_system ∧ (g.with_datum_name n).identified = g.identified ∧
      (∀ d, g.datum = some d → ∃ e, (g.with_datum_name n).datum = some e ∧ e.identified.name = n ∧ e.ellipsoid = d.ellipsoid ∧
        e.prime_meridian = d.prime_meridian) ∧
      (g.datum = none → g.ensemble = none → g.with_datum_name n = g) := by
  unfold GeographicCRS.with_datum_name
  simp only [id_run, id_pure, id_bind]
  cases hd : g.datum <;> cases he : g.ensemble <;> simp

/-- Two geographic CRS with the database. -/
theorem z2_geographic_db_comm (l r : GeographicCRS ℝ) (c : Equivalence) (db : factory.DatabaseContext ℝ) :
    l.is_equivalent_to_with_database r c db = r.is_equivalent_to_with_database l c db := by
  unfold GeographicCRS.is_equivalent_to_with_database
  simp only [id_run, id_pure, id_bind]
  rw [show l.is_equivalent_to_with r c = r.is_equivalent_to_with l c from z1_geographic_comm l r c]
  split
  · rfl
  split
  · rfl
  cases datum_frame l <;> cases datum_frame r <;> simp only
  rename_i a b
  rw [z2_frame_names_comm a b, Bool.or_comm (GeographicCRS.is_equivalent_to_with l _ c)]
  cases Option.map (fun found : String × String × String => found.1) (factory.DatabaseContext.geodetic_datum_equivalent db a.name) <;>
    cases Option.map (fun found : String × String × String => found.1) (factory.DatabaseContext.geodetic_datum_equivalent db b.name) <;>
    simp only [eq_comm]

/-- Two projected CRS with the database. -/
theorem z2_projected_db_comm (l r : ProjectedCRS ℝ) (c : Equivalence) (db : factory.DatabaseContext ℝ) :
    l.is_equivalent_to_with_database r c db = r.is_equivalent_to_with_database l c db := by
  unfold ProjectedCRS.is_equivalent_to_with_database
  simp only [id_run, id_pure, id_bind]
  rw [z2_projected_comm l r c, z2_projected_conversion_comm l, z1_axes_comm l.coordinate_system'.axes']
  split
  · rfl
  split
  · rfl
  cases l.base_crs <;> cases r.base_crs <;> simp only
  rw [z2_geographic_db_comm]

private theorem axis_comm (a b : Axis ℝ) : direction_and_unit a b = direction_and_unit b a := by
  unfold direction_and_unit
  rw [close_si_comm]
  simp only [eq_comm]

private theorem axes_comm (l r : Array (Axis ℝ)) : directions_and_units l r = directions_and_units r l := by
  unfold directions_and_units
  have z := zip_all_comm (direction_and_unit (α := ℝ)) axis_comm l.toList r.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
  simp only [eq_comm]

/-- The axes of two CRS for `identify`, a swap of latitude and longitude allowed or not. -/
theorem z2_identify_axes_comm (a b : GeodeticCRS ℝ) (o : IdentifyAxisOrder) : identify_axes_match a b o = identify_axes_match b a o := by
  unfold identify_axes_match
  cases a <;> cases b <;> simp only
  · unfold geographic_axes_for_identify
    simp only [id_run, id_pure]
    rename_i l r
    rw [axes_comm l.coordinate_system'.axes', axis_comm (Rs.idx l.coordinate_system'.axes' 0), axis_comm (Rs.idx l.coordinate_system'.axes' 1)]
    simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · exact axes_comm _ _

private theorem alias_comm (a b : GeodeticReferenceFrame ℝ) (x y : String) (db : factory.DatabaseContext ℝ) :
    identify.names_alias a x b y db = identify.names_alias b y a x db := by
  unfold identify.names_alias
  simp only [id_run, id_pure]
  have h : ((x = y ∨ x = "unknown") ∨ y = "unknown") = ((y = x ∨ y = "unknown") ∨ x = "unknown") := by
    rw [eq_comm (a := x), or_right_comm]
  simp only [h, or_comm (a := identify.starts_unknown_based (α := ℝ) x = true), Bool.or_comm (identify.alias_from_name x y db)]
  split
  · rfl
  split
  · rfl
  split <;> split <;> rfl

/-- The datums of two CRS for `identify`. -/
theorem z2_frames_match_comm (a b : GeodeticReferenceFrame ℝ) (db : factory.DatabaseContext ℝ) :
    identify.frames_match a b db = identify.frames_match b a db := by
  have e : same_epoch a.frame_reference_epoch b.frame_reference_epoch = same_epoch b.frame_reference_epoch a.frame_reference_epoch := by
    unfold same_epoch
    cases a.frame_reference_epoch <;> cases b.frame_reference_epoch <;> simp only [num_eq, eq_comm]
  have m : meridian_equivalent a.prime_meridian' b.prime_meridian' = meridian_equivalent b.prime_meridian' a.prime_meridian' := by
    unfold meridian_equivalent
    exact Same.meridian_comm _ _ _
  unfold identify.frames_match
  rw [e, m, models_equivalent_comm, z1_ellipsoid_parameters_comm]
  congr 4
  unfold identify.datum_names_match
  simp only [id_run, id_pure]
  cases identify.has_d_prefix (α := ℝ) a.name <;> cases identify.has_d_prefix (α := ℝ) b.name <;>
    simp only [Bool.false_eq_true, not_false_eq_true, not_true, and_true, and_false, false_and, true_and, if_true, if_false] <;>
    first
      | exact alias_comm _ _ _ _ _
      | exact congrArg₂ (· || ·) (equivalent_name_bigger_differences_comm _ _) (alias_comm _ _ _ _ _)

/-- Two geodetic CRS with the database, their axes in order. -/
theorem z2_geodetic_db_comm (a b : GeodeticCRS ℝ) (db : factory.DatabaseContext ℝ) :
    identify.db_equivalent a b .Exact db = identify.db_equivalent b a .Exact db := by
  have x : geodetic_extensions_compatible a b = geodetic_extensions_compatible b a := by
    unfold geodetic_extensions_compatible
    exact decide_eq_decide.mpr eq_comm
  unfold identify.db_equivalent
  simp only [id_run, id_pure, id_bind, reduceCtorEq, decide_false, Bool.false_and]
  cases identify.owning_frame a <;> cases identify.owning_frame b <;> simp only
  rw [z2_frames_match_comm, x, z2_identify_axes_comm]

theorem z2_crs_db_deep (n : ℕ) : ∀ (l r : Crs ℝ) (db : factory.DatabaseContext ℝ),
    Crs.is_equivalent_to_db.deep n l r db = Crs.is_equivalent_to_db.deep n r l db := by
  induction n with
  | zero => intro l r db; rfl
  | succ n ih =>
    intro l r db
    show Crs.is_equivalent_to_db.once _ l r db = Crs.is_equivalent_to_db.once _ r l db
    unfold Crs.is_equivalent_to_db.once
    have s := z2_crs_comm l r .Equivalent
    cases l <;> cases r <;> simp only [identify.as_geodetic] <;>
      first
        | exact s
        | exact z2_projected_db_comm _ _ _ _
        | exact z2_geodetic_db_comm _ _ _
        | (rename_i a b
           have z := zip_all_comm (fun x y : Crs ℝ => x.is_equivalent_to_with y .Equivalent || Crs.is_equivalent_to_db.deep n x y db)
             (fun x y => by rw [z2_crs_comm x y, ih x y]) a.components'.toList b.components'.toList
           rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
           simp only [eq_comm]
           done)
        | (simp only [BoundCRS.source_crs, BoundCRS.target_crs, BoundCRS.transformation']
           rename_i a b
           rw [z2_crs_comm a.source, ih a.source, z2_crs_comm a.target, ih a.target, z2_operation_comm])

/-- **`proj_is_equivalent_to_with_ctx`**: any two CRS with the database, whatever the database holds. -/
theorem z2_crs_db_comm (l r : Crs ℝ) (db : factory.DatabaseContext ℝ) : l.is_equivalent_to_db r db = r.is_equivalent_to_db l db :=
  z2_crs_db_deep (Rs.loopFuel + 1) l r db

/-- Two units of an exported operation. -/
theorem z2_units_comm (a b : UnitOfMeasure ℝ) : transform_export.units_equivalent a b = transform_export.units_equivalent b a :=
  close_si_comm _ _ _

/-- Two ellipsoids of an exported operation. -/
theorem z2_ellipsoids_comm (a b : Ellipsoid ℝ) : transform_export.ellipsoids_equivalent a b = transform_export.ellipsoids_equivalent b a := by
  unfold transform_export.ellipsoids_equivalent
  rw [close_si_comm, close_si_comm a.inverse_flattening']

/-- Two units of the factory. -/
theorem z2_same_unit_comm (a b : UnitOfMeasure ℝ) : factory.same_unit a b = factory.same_unit b a := by
  unfold factory.same_unit
  rw [close_si_comm]
  simp only [eq_comm]

end ProjModel.Gen.iso19111.equiv
