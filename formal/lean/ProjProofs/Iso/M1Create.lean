import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # `iso19111::model`: what the constructors accept, the built-in systems, and the operations -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.model

open LotC

private theorem any_not (A : Array (Datum ℝ)) (q : Datum ℝ → Bool) (P : Datum ℝ → Prop) (h : ∀ m, q m = true ↔ ¬ P m) :
    A.any q = true ↔ ¬ ∀ m ∈ A, P m := by
  simp only [Array.any_eq_true', not_forall]
  exact ⟨fun ⟨m, hm, k⟩ => ⟨m, hm, (h m).mp k⟩, fun ⟨m, hm, k⟩ => ⟨m, hm, (h m).mpr k⟩⟩

/-- A geographic system is built from a datum alone, or from an ensemble whose members are all geodetic; anything else is refused. -/
theorem m1_geographic_create (n : String) (d : Option (GeodeticReferenceFrame ℝ)) (e : Option (DatumEnsemble ℝ)) (s : EllipsoidalCS ℝ) :
    (∃ g, GeographicCRS.create n d e s = .ok g) ↔
      (d.isSome = true ∧ e = none) ∨ (d = none ∧ ∃ k, e = some k ∧ ∀ m ∈ k.members, ∃ f, m = Datum.Geodetic f) := by
  unfold GeographicCRS.create
  cases d <;> cases e <;> simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  · simp
  · rename_i k
    by_cases h : ∀ m ∈ k.members, ∃ f, m = Datum.Geodetic f
    · rw [if_neg (by rw [any_not _ _ (fun m => ∃ f, m = Datum.Geodetic f) (by intro m; cases m <;> simp)]; exact not_not.mpr h)]
      simpa using h
    · rw [if_pos (by rw [any_not _ _ (fun m => ∃ f, m = Datum.Geodetic f) (by intro m; cases m <;> simp)]; exact h)]
      simp only [reduceCtorEq, exists_false, false_iff]
      rintro (⟨x, _⟩ | ⟨_, k', hk, h'⟩)
      · cases x
      · cases hk; exact h h'
  · simp
  · simp

/-- What is accepted is kept: the name, the datum, the ensemble and the axes. -/
theorem m1_geographic_create_fields (n : String) (d : Option (GeodeticReferenceFrame ℝ)) (e : Option (DatumEnsemble ℝ)) (s : EllipsoidalCS ℝ)
    (g : GeographicCRS ℝ) (h : GeographicCRS.create n d e s = .ok g) :
    g.name = n ∧ g.datum' = d ∧ g.datum_ensemble = e ∧ g.coordinate_system' = s ∧ g.identifiers = #[] := by
  unfold GeographicCRS.create at h
  cases d <;> cases e <;> simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  · cases h
  · split at h <;> cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- A vertical system over an ensemble is built exactly when every member is a vertical frame; it then has no single datum. -/
theorem m1_vertical_ensemble (n : String) (e : DatumEnsemble ℝ) (s : VerticalCS ℝ) :
    ((∃ v, VerticalCRS.create_ensemble n e s = .ok v) ↔ ∀ m ∈ e.members, ∃ f, m = Datum.Vertical f) ∧
    ∀ v, VerticalCRS.create_ensemble n e s = .ok v → v.name = n ∧ v.datum' = none ∧ v.datum_ensemble = some e ∧ v.coordinate_system' = s := by
  unfold VerticalCRS.create_ensemble
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  by_cases h : ∀ m ∈ e.members, ∃ f, m = Datum.Vertical f
  · rw [if_neg (by rw [any_not _ _ (fun m => ∃ f, m = Datum.Vertical f) (by intro m; cases m <;> simp)]; exact not_not.mpr h)]
    exact ⟨⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩, fun v k => by cases k; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  · rw [if_pos (by rw [any_not _ _ (fun m => ∃ f, m = Datum.Vertical f) (by intro m; cases m <;> simp)]; exact h)]
    exact ⟨⟨fun ⟨_, k⟩ => by (cases k), fun k => absurd k h⟩, fun v k => by cases k⟩

/-- Both kinds of coordinate system have two or three axes, and keep those they are given. -/
theorem m1_two_or_three (a : Array (Axis ℝ)) :
    ((∃ s, CartesianCS.create_allowing_mixed_units a = .ok s) ↔ a.size = 2 ∨ a.size = 3) ∧
    ((∃ s, EllipsoidalCS.create a = .ok s) ↔ a.size = 2 ∨ a.size = 3) ∧
    (∀ s, CartesianCS.create_allowing_mixed_units a = .ok s → s.axes' = a) ∧ ∀ s, EllipsoidalCS.create a = .ok s → s.axes' = a := by
  unfold CartesianCS.create_allowing_mixed_units EllipsoidalCS.create
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  by_cases h : a.size = 2 ∨ a.size = 3
  · rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega), if_neg (by simp only [Int.ofNat_eq_natCast, Bool.and_eq_true, decide_eq_true_eq]; omega)]
    exact ⟨⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩, ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩, fun s k => by (cases k; rfl), fun s k => by (cases k; rfl)⟩
  · rw [if_pos (by simp only [Int.ofNat_eq_natCast]; omega), if_pos (by simp only [Int.ofNat_eq_natCast, Bool.and_eq_true, decide_eq_true_eq]; omega)]
    exact ⟨⟨fun ⟨_, k⟩ => by (cases k), fun k => absurd k h⟩, ⟨fun ⟨_, k⟩ => by (cases k), fun k => absurd k h⟩, fun s k => by (cases k), fun s k => by (cases k)⟩

/-- The directions of the built-in plane systems, in order; every axis has the unit given. -/
theorem m1_plane_axes (u : UnitOfMeasure ℝ) :
    (CartesianCS.create_easting_northing u).axes'.map Axis.direction' = #["east", "north"] ∧
    (CartesianCS.create_northing_easting u).axes'.map Axis.direction' = #["north", "east"] ∧
    (CartesianCS.create_westing_southing u).axes'.map Axis.direction' = #["west", "south"] ∧
    (CartesianCS.create_geocentric u).axes'.map Axis.direction' = #["geocentricX", "geocentricY", "geocentricZ"] ∧
    (CartesianCS.create_northing_easting u).axes' = (CartesianCS.create_easting_northing u).axes'.reverse ∧
    (∀ a ∈ (CartesianCS.create_easting_northing u).axes', a.unit' = u) ∧ (∀ a ∈ (CartesianCS.create_westing_southing u).axes', a.unit' = u) ∧
    ∀ a ∈ (CartesianCS.create_geocentric u).axes', a.unit' = u := by
  refine ⟨by simp [CartesianCS.axes', CartesianCS.create_easting_northing]; exact ⟨rfl, rfl⟩, by simp [CartesianCS.axes', CartesianCS.create_northing_easting]; exact ⟨rfl, rfl⟩,
    by simp [CartesianCS.axes', CartesianCS.create_westing_southing]; exact ⟨rfl, rfl⟩, by simp [CartesianCS.axes', CartesianCS.create_geocentric]; exact ⟨rfl, rfl, rfl⟩, by simp [CartesianCS.axes', CartesianCS.create_easting_northing, CartesianCS.create_northing_easting], ?_, ?_, ?_⟩ <;> intro a h <;>
    simp [CartesianCS.axes', CartesianCS.create_easting_northing, CartesianCS.create_westing_southing, CartesianCS.create_geocentric] at h
  · rcases h with rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl <;> rfl

/-- The latitude and longitude come in the order of the name; the height is third, in its own unit. -/
theorem m1_ellipsoidal_axes (u l : UnitOfMeasure ℝ) :
    (EllipsoidalCS.create_latitude_longitude u).axes'.map Axis.direction' = #["north", "east"] ∧
    (EllipsoidalCS.create_longitude_latitude u).axes' = (EllipsoidalCS.create_latitude_longitude u).axes'.reverse ∧
    (EllipsoidalCS.create_latitude_longitude_height u l).axes' = (EllipsoidalCS.create_latitude_longitude u).axes'.push (Axis.new "Ellipsoidal height" "h" "up" l) ∧
    (EllipsoidalCS.create_longitude_latitude_height u l).axes' = (EllipsoidalCS.create_longitude_latitude u).axes'.push (Axis.new "Ellipsoidal height" "h" "up" l) ∧
    (VerticalCS.create_gravity_related_height l).axis'.direction' = "up" ∧ (VerticalCS.create_gravity_related_height l).axis'.unit' = l :=
  ⟨by simp [EllipsoidalCS.axes', EllipsoidalCS.create_latitude_longitude]; exact ⟨rfl, rfl⟩, by simp [EllipsoidalCS.axes', EllipsoidalCS.create_longitude_latitude, EllipsoidalCS.create_latitude_longitude], rfl, rfl, rfl, rfl⟩

/-- At a pole the two axes have one direction, away from the pole or to it, along two meridians a quarter turn apart. -/
theorem m1_polar_axes (u : UnitOfMeasure ℝ) :
    (CartesianCS.create_north_pole_easting_south_northing_south u).axes'.map Axis.direction' = #["south", "south"] ∧
    (CartesianCS.create_north_pole_easting_south_northing_south u).axes'.map (fun a => a.meridian'.map (fun m => m.longitude'.value')) = #[some 90, some 180] ∧
    (CartesianCS.create_south_pole_easting_north_northing_north u).axes'.map Axis.direction' = #["north", "north"] ∧
    (CartesianCS.create_south_pole_easting_north_northing_north u).axes'.map (fun a => a.meridian'.map (fun m => m.longitude'.value')) = #[some 90, some 0] :=
by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Axis.direction', Axis.new, CartesianCS.axes', CartesianCS.create_north_pole_easting_south_northing_south, CartesianCS.create_south_pole_easting_north_northing_north,
      Axis.with_meridian, Axis.meridian', Meridian.longitude', Meridian.create, Measure.value', Measure.angle, id_run, id_pure] <;> norm_num

/-! ## Built-in systems -/

/-- EPSG:4326 and OGC:CRS84 have one datum and the same two axes, in the reverse order. -/
theorem m1_crs84 : (GeographicCRS.ogc_crs84 (α := ℝ)).datum' = (GeographicCRS.epsg_4326 (α := ℝ)).datum' ∧
    (GeographicCRS.ogc_crs84 (α := ℝ)).coordinate_system'.axes' = (GeographicCRS.epsg_4326 (α := ℝ)).coordinate_system'.axes'.reverse := by
  refine ⟨rfl, ?_⟩
  show (EllipsoidalCS.create_longitude_latitude UnitOfMeasure.degree).axes = (EllipsoidalCS.create_latitude_longitude UnitOfMeasure.degree).axes.reverse
  simp [EllipsoidalCS.create_longitude_latitude, EllipsoidalCS.create_latitude_longitude]

/-- EPSG:4326 made three-dimensional has the datum, name and axes of EPSG:4979. EPSG:4978 is on the same datum. -/
theorem m1_wgs84_3d : (GeographicCRS.epsg_4326 (α := ℝ)).promote_to_3d.coordinate_system' = (GeographicCRS.epsg_4979 (α := ℝ)).coordinate_system' ∧
    (GeographicCRS.epsg_4326 (α := ℝ)).promote_to_3d.datum' = (GeographicCRS.epsg_4979 (α := ℝ)).datum' ∧
    (GeographicCRS.epsg_4326 (α := ℝ)).promote_to_3d.name = (GeographicCRS.epsg_4979 (α := ℝ)).name ∧
    (GeodeticCRS.epsg_4978 (α := ℝ)).datum = (GeographicCRS.epsg_4979 (α := ℝ)).datum' := by
  have e : (GeographicCRS.epsg_4326 (α := ℝ)).promote_to_3d = { GeographicCRS.epsg_4326 (α := ℝ) with
      coordinate_system := EllipsoidalCS.create_latitude_longitude_height UnitOfMeasure.degree UnitOfMeasure.metre } := by
    unfold GeographicCRS.promote_to_3d
    simp only [id_run, id_pure]
    rw [if_neg (fun h => h rfl)]
    rfl
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The built-in systems have the code of their name, and the ellipsoid of their datum. -/
theorem m1_builtin_codes :
    (GeographicCRS.epsg_4326 (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "4326"] ∧
    (GeographicCRS.epsg_4269 (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "4269"] ∧
    (GeographicCRS.epsg_4267 (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "4267"] ∧
    (GeographicCRS.epsg_4807 (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "4807"] ∧
    (GeographicCRS.epsg_4267 (α := ℝ)).ellipsoid = some Ellipsoid.clarke_1866 ∧ (GeographicCRS.epsg_4269 (α := ℝ)).ellipsoid = some Ellipsoid.grs80 ∧
    (GeographicCRS.epsg_4807 (α := ℝ)).ellipsoid = some Ellipsoid.clarke_1880_ign ∧
    (GeographicCRS.epsg_4807 (α := ℝ)).datum'.map GeodeticReferenceFrame.prime_meridian' = some PrimeMeridian.paris := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
    simp [GeographicCRS.identifiers, GeographicCRS.epsg_4326, GeographicCRS.epsg_4269, GeographicCRS.epsg_4267, GeographicCRS.epsg_4807, GeographicCRS.from_datum,
      Identified.with_id, Identified.named]

/-- The anonymous frame on WGS 84 has the shape of EPSG:6326 and neither its name nor its code. -/
theorem m1_anonymous_wgs84 : (GeodeticReferenceFrame.anonymous_wgs84 (α := ℝ)).ellipsoid' = (GeodeticReferenceFrame.epsg_6326 (α := ℝ)).ellipsoid' ∧
    (GeodeticReferenceFrame.anonymous_wgs84 (α := ℝ)).prime_meridian' = (GeodeticReferenceFrame.epsg_6326 (α := ℝ)).prime_meridian' ∧
    (GeodeticReferenceFrame.anonymous_wgs84 (α := ℝ)).name = "" ∧ (GeodeticReferenceFrame.anonymous_wgs84 (α := ℝ)).identifiers = #[] ∧
    (GeodeticReferenceFrame.epsg_6267 (α := ℝ)).ellipsoid' = Ellipsoid.clarke_1866 ∧ (GeodeticReferenceFrame.epsg_6269 (α := ℝ)).ellipsoid' = Ellipsoid.grs80 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Ensembles as datums -/

/-- An ensemble reads as a datum when it has a first member that is not an engineering one, and the datum is of the kind of that member. -/
theorem m1_as_datum (e : DatumEnsemble ℝ) (m : Datum ℝ) (r : List (Datum ℝ)) (h : e.members = ⟨m :: r⟩) :
    ((∃ d, e.as_datum = some d) ↔ ∀ x, m ≠ .Engineering x) ∧ ∀ d, e.as_datum = some d → d.ctorIdx = m.ctorIdx ∧ d.identifiers = e.identifiers := by
  unfold DatumEnsemble.as_datum
  simp only [h, bind, Option.bind, Rs.getO]
  cases m
  · simp
    split <;> exact ⟨⟨_, rfl⟩, fun d h => by cases h; exact ⟨rfl, rfl⟩⟩
  · simp
    exact ⟨rfl, rfl⟩
  · simp

/-- An ensemble without member is no datum. -/
theorem m1_as_datum_empty (e : DatumEnsemble ℝ) (h : e.members = #[]) : e.as_datum = none := by
  unfold DatumEnsemble.as_datum
  simp [h, Rs.getO]

/-! ## Operations -/

/-- The name, identifiers, remarks and domains of an operation are those of its record; a conversion is exact and states no accuracy. -/
theorem m1_operation_fields (c : Conversion ℝ) (t : Transformation ℝ) (k : ConcatenatedOperation ℝ) :
    (CoordinateOperation.Conversion c).accuracy = none ∧ (CoordinateOperation.Transformation t).accuracy = t.accuracy' ∧
    (CoordinateOperation.Concatenated k).accuracy = k.accuracy' ∧ (CoordinateOperation.Conversion c).accuracy_text = none ∧
    (CoordinateOperation.Transformation t).name = t.identified.name ∧ (CoordinateOperation.Conversion c).name = c.identified.name ∧
    (CoordinateOperation.Concatenated k).name = k.identified.name ∧ (CoordinateOperation.Transformation t).identifiers = t.identified.identifiers ∧
    (CoordinateOperation.Transformation t).remarks = t.identified.remarks ∧ (CoordinateOperation.Conversion c).domains = c.identified.domains :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A chain that declares its two systems goes from one to the other, whatever its steps. -/
theorem m1_crs_pair (k : ConcatenatedOperation ℝ) (a b : Crs ℝ) (ha : k.source_crs = some a) (hb : k.target_crs = some b) : k.crs_pair = some (a, b) := by
  unfold ConcatenatedOperation.crs_pair
  simp [ha, hb]

/-- Without them, a chain without step has no pair. -/
theorem m1_crs_pair_empty (k : ConcatenatedOperation ℝ) (h : k.steps = #[]) (hs : k.source_crs = none) : k.crs_pair = none := by
  unfold ConcatenatedOperation.crs_pair
  simp [hs, h, Rs.getO]

/-- The two ends of a step are those of its operation; no step has no end. -/
theorem m1_step_end (s : ConcatenatedStep ℝ) (c : Conversion ℝ) (t : Transformation ℝ) :
    (s.operation = .Conversion c → step_end (some s) .Source = c.source_crs ∧ step_end (some s) .Target = c.target_crs) ∧
    (s.operation = .Transformation t → step_end (some s) .Source = t.source_crs ∧ step_end (some s) .Target = t.target_crs) ∧
    ∀ d, step_end (α := ℝ) none d = none := by
  refine ⟨fun h => ?_, fun h => ?_, fun d => rfl⟩ <;> constructor <;> simp [step_end, h]

/-! ## Errors and small helpers -/

/-- Each error is written after what is already there: what is missing with its authority and code, a failure with its cause. -/
theorem m1_error_text (o a c d f : String) :
    (FactoryError.missing (α := ℝ) o a c).fmt (α := ℝ) f = .ok (f ++ (o ++ " not found (" ++ a ++ ":" ++ c ++ ")")) ∧
    (FactoryError.wrap (α := ℝ) o a c d).fmt (α := ℝ) f = .ok (f ++ (o ++ " " ++ a ++ ":" ++ c ++ ": " ++ d)) ∧
    (FactoryError.Invalid d).fmt (α := ℝ) f = .ok (f ++ d) := ⟨rfl, rfl, rfl⟩

/-- A message that does not end with a parenthesis is passed as it is. -/
theorem m1_proj_wording (m : String) (h : Rs.stripSuffix m (Rs.pChar ')') = none) : proj_wording (α := ℝ) m = m := by
  simp [proj_wording, h]

/-- Two optional numbers are the same when both are absent or both present and equal. -/
theorem m1_same_optional (a b : Option ℝ) : same_optional a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [same_optional]

end ProjModel.Gen.iso19111.model
