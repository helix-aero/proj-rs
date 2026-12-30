import ProjProofs.LemmasC
import ProjProofs.LemmasA
import ProjModel.Gen.iso19111.bound_import.s01
import ProjModel.Gen.iso19111.bound_import.s02
import ProjModel.Gen.iso19111.bound_import.s03
import ProjModel.Gen.iso19111.bound_import.s04

/-! # `iso19111::bound_import`: the bound CRS made from `+nadgrids`, `+towgs84` and `+geoidgrids` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.bound_import
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- The axis that was built, or a longitude in degrees when it could not be. -/
theorem m5_axis_or_default (a : Axis α) (e : FactoryError) :
    axis_or_default (.ok a) = a ∧ (axis_or_default (.error e : Except FactoryError (Axis α))).direction = "east" := ⟨rfl, rfl⟩

/-- A unit of the table keeps its name and its factor, and has an EPSG code when the table gives one, code 0 meaning none. -/
theorem m5_linear_unit (k n : String) (f : α) (c : Int) :
    (linear_unit (k, f, n, c)).name = n ∧ (linear_unit (k, f, n, c)).conversion_to_si = f ∧
    (c ≠ 0 → (linear_unit (k, f, n, c)).code_space = "EPSG" ∧ (linear_unit (k, f, n, c)).code = toString c) := by
  unfold linear_unit
  simp only [Id.run, pure, bind]
  by_cases h : c = 0
  · subst h; exact ⟨rfl, rfl, fun h => (h rfl).elim⟩
  · simp only [ne_eq, h, not_false_iff, ite_true]
    simp [UnitOfMeasure.new, UnitOfMeasure.conversion_to_si]

/-- Without a unit nor a factor the unit is the metre. -/
theorem m5_build_unit_default (tokens : Array (String × String)) (u m : String)
    (h1 : (projstring.token (α := α) tokens u).isEmpty = true) (h2 : (projstring.token (α := α) tokens m).isEmpty = true) :
    build_unit (α := α) tokens u m = .ok UnitOfMeasure.metre := by
  unfold build_unit
  simp only [h1, h2, not_true, ite_false]
  rfl

/-- A unit name that is not in the table is refused, even when a factor is given with it. -/
theorem m5_build_unit_unknown (tokens : Array (String × String)) (u m : String)
    (h1 : (projstring.token (α := α) tokens u).isEmpty = false)
    (h2 : (LINEAR_UNITS (α := α)).find? (fun r => decide (r.1 = projstring.token (α := α) tokens u)) = none) :
    build_unit (α := α) tokens u m = .error (.Invalid ("unhandled " ++ u ++ "=" ++ projstring.token (α := α) tokens u)) := by
  unfold build_unit
  simp only [h1, h2, Bool.false_eq_true, not_false_iff, ite_true]
  rfl

/-- A factor that is not a number is refused. -/
theorem m5_build_unit_not_a_number (tokens : Array (String × String)) (u m : String)
    (h1 : (projstring.token (α := α) tokens u).isEmpty = true) (h2 : (projstring.token (α := α) tokens m).isEmpty = false)
    (h3 : (Rs.parseF (projstring.token (α := α) tokens m) : Except Unit α) = .error ()) :
    build_unit (α := α) tokens u m = .error (.Invalid ("invalid value for " ++ m)) := by
  unfold build_unit
  simp only [h1, h2, h3, Bool.false_eq_true, not_true, not_false_iff, ite_true, ite_false]
  rfl

/-- A vertical unit is there as soon as `+vunits` or `+vto_meter` has a value. -/
theorem m5_has_vertical_unit (tokens : Array (String × String)) :
    has_vertical_unit (α := α) tokens = false ↔
      (projstring.token (α := α) tokens "vunits").isEmpty = true ∧ (projstring.token (α := α) tokens "vto_meter").isEmpty = true := by
  unfold has_vertical_unit
  cases (projstring.token (α := α) tokens "vunits").isEmpty <;>
    cases (projstring.token (α := α) tokens "vto_meter").isEmpty <;> simp

/-- The third axis of a geographic CRS is asked for by a vertical unit without `+geoidgrids`; otherwise there is none. -/
theorem m5_height_axis (tokens : Array (String × String)) :
    ((projstring.token (α := α) tokens "geoidgrids").isEmpty = false ∨ has_vertical_unit (α := α) tokens = false →
      ellipsoidal_height_axis (α := α) tokens = .ok none) ∧
    (∀ a, ellipsoidal_height_axis (α := α) tokens = .ok (some a) → a.direction = "up" ∧
      build_unit (α := α) tokens "vunits" "vto_meter" = .ok a.unit) := by
  unfold ellipsoidal_height_axis
  constructor
  · rintro (h | h) <;> simp only [h, Bool.false_eq_true, not_false_iff, true_or, or_true, ite_true] <;> rfl
  · intro a h
    split at h
    · cases h
    · cases e : build_unit (α := α) tokens "vunits" "vto_meter" with
      | error x => rw [e] at h; cases h
      | ok u => rw [e] at h; cases h; exact ⟨rfl, rfl⟩

/-- A vertical CRS is made from the units only when there is no `+proj` and a vertical unit is given; it then has that unit. -/
theorem m5_vertical_from_units (tokens : Array (String × String)) :
    ((projstring.token (α := α) tokens "proj").isEmpty = false ∨ has_vertical_unit (α := α) tokens = false →
      vertical_from_units (α := α) tokens = .ok none) ∧
    (∀ c, vertical_from_units (α := α) tokens = .ok (some c) → ∃ v, c = .Vertical v ∧
      build_unit (α := α) tokens "vunits" "vto_meter" = .ok v.coordinate_system.axis.unit) := by
  unfold vertical_from_units
  constructor
  · rintro (h | h) <;> simp only [h, Bool.false_eq_true, not_false_iff, true_or, or_true, ite_true] <;> rfl
  · intro a h
    split at h
    · cases h
    · cases e : build_unit (α := α) tokens "vunits" "vto_meter" with
      | error x => rw [e] at h; cases h
      | ok u => rw [e] at h; cases h; exact ⟨_, rfl, rfl⟩

/-- The geodetic CRS under a CRS: itself, the base of a projected one, that of the source of a bound one, the first found
in a compound one, and none under a vertical one. -/
theorem m5_extract_geodetic (g : GeographicCRS α) (d : GeodeticCRS α) (p : ProjectedCRS α) (v : VerticalCRS α)
    (b : BoundCRS α) (hb : b.source = .Projected p) :
    extract_geodetic (.Geographic g) = some (.Geographic g) ∧ extract_geodetic (.Geodetic d) = some d ∧
    extract_geodetic (.Projected p) = some p.base_crs ∧ extract_geodetic (.Vertical v) = none ∧
    extract_geodetic (.Bound b) = some p.base_crs := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have d : ∀ n c, extract_geodetic.deep (α := α) (n + 1) c = extract_geodetic.once (extract_geodetic.deep n) c := fun _ _ => rfl
  obtain ⟨n, hn⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨999999, by simp [Rs.loopFuel]⟩
  unfold extract_geodetic
  rw [hn]
  show extract_geodetic.deep (α := α) (n + 1) b.source = _
  rw [d, hb]
  rfl

/-- `geodetic_as_crs` is undone by `extract_geodetic`, and a geographic CRS is never wrapped as a geodetic one. -/
theorem m5_geodetic_as_crs (d : GeodeticCRS α) (g : GeographicCRS α) :
    extract_geodetic (geodetic_as_crs d) = some d ∧ geodetic_as_crs (.Geographic g) = .Geographic g := by
  refine ⟨?_, rfl⟩
  cases d <;> rfl

/-- A geographic CRS is found under a CRS exactly when the geodetic CRS under it is geographic. -/
theorem m5_geographic_of (crs : Crs α) (g : GeographicCRS α) :
    geographic_of crs = some g ↔ extract_geodetic crs = some (.Geographic g) := by
  unfold geographic_of
  cases h : extract_geodetic crs with
  | none => simp
  | some d => cases d <;> simp

/-- The method of a bound CRS is one of EPSG, and the vertical CRS made for it has one axis, up, in the unit asked. -/
theorem m5_parts (n c : String) (u : UnitOfMeasure α) :
    (epsg_method (α := α) n c).code_space = "EPSG" ∧ (epsg_method (α := α) n c).code = c ∧
    (epsg_method (α := α) n c).name = n ∧ (gravity_related_height u).axis.unit = u ∧
    (gravity_related_height u).axis.direction = "up" ∧ (unknown_vertical n u).coordinate_system = gravity_related_height u ∧
    (unknown_vertical n u).identified.name = "unknown" := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A CRS already on Greenwich, or without a meridian, is kept as it is. -/
theorem m5_greenwich_kept (g : GeographicCRS ℝ)
    (h : ∀ m, projstring.meridian_of g = some m → m.longitude.si_value = 0) : greenwich_based g = g := by
  unfold greenwich_based
  simp only [Id.run, pure, bind]
  cases e : projstring.meridian_of g with
  | none => rfl
  | some m =>
    have z : Num.eq (Measure.si_value (PrimeMeridian.longitude' m)) (0.0 : ℝ) := by
      show m.longitude.si_value = (0.0 : ℝ)
      rw [h m e]; norm_num
    simp only [Option.map_some, Option.getD_some, z, decide_true, ite_true]

/-- A CRS on another meridian is copied on Greenwich, with a datum of its own and no ensemble. -/
theorem m5_greenwich_copy (g : GeographicCRS α) (n : String) (k : EllipsoidalCsKind) :
    ∃ f, (greenwich_copy g n k).datum = some f ∧ f.prime_meridian = PrimeMeridian.greenwich ∧
      f.ellipsoid = g.ellipsoid.getD Ellipsoid.wgs84 := ⟨_, rfl, rfl, rfl⟩

/-- `+geoid_crs` is empty, `WGS84` or `horizontal_crs`; the first two give EPSG:4979, any other value is refused. -/
theorem m5_geoid_hub (crs : Crs α) :
    geoid_hub crs "" = .ok GeographicCRS.epsg_4979 ∧ geoid_hub crs "WGS84" = .ok GeographicCRS.epsg_4979 ∧
    ∀ s, s ≠ "" → s ≠ "WGS84" → s ≠ "horizontal_crs" →
      geoid_hub crs s = .error (.Invalid "Unsupported value for geoid_crs: should be 'WGS84' or 'horizontal_crs'") := by
  refine ⟨rfl, rfl, ?_⟩
  intro s h1 h2 h3
  unfold geoid_hub
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · rfl

/-- `+nadgrids` binds the CRS itself to WGS 84 by a grid shift 9615 that reads the file given. -/
theorem m5_bind_nadgrids (crs : Crs α) (f : String) :
    ∃ b t p, bind_nadgrids crs f = .Bound b ∧ b.source = crs ∧ b.target = .Geographic GeographicCRS.epsg_4326 ∧
      b.transformation = .Transformation t ∧ t.method.code = "9615" ∧ t.parameters = #[p] ∧ p.code = "8656" ∧
      p.value = .Filename f := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The source of the shift under `+nadgrids` is the CRS itself when no geographic CRS is under it. -/
theorem m5_transformation_source (crs : Crs α) (h : geographic_of crs = none) : transformation_source_of crs = crs := by
  unfold transformation_source_of
  rw [h]
  rfl

/-- `+geoidgrids` binds a vertical CRS in the unit asked to the hub, by a geoid model 8666 that reads the file given; it is
refused exactly when the hub is. -/
theorem m5_bind_geoid (crs : Crs α) (tokens : Array (String × String)) (f : String) (u : UnitOfMeasure α) :
    (∀ e, geoid_hub crs (projstring.token (α := α) tokens "geoid_crs") = .error e → bind_geoid crs tokens f u = .error e) ∧
    (∀ g, geoid_hub crs (projstring.token (α := α) tokens "geoid_crs") = .ok g → ∃ b v t p, bind_geoid crs tokens f u = .ok (.Bound b) ∧
      b.source = .Vertical v ∧ v.coordinate_system.axis.unit = u ∧ b.target = .Geographic g ∧
      b.transformation = .Transformation t ∧ t.parameters = #[p] ∧ p.code = "8666" ∧ p.value = .Filename f) := by
  unfold bind_geoid
  constructor
  · intro e h; rw [h]; rfl
  · intro g h; rw [h]; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `+towgs84` has three or seven numbers: any other count is refused, whatever the CRS. -/
theorem m5_bind_towgs84_size (crs : Crs α) (v : Array α) (h3 : v.size ≠ 3) (h7 : v.size ≠ 7) :
    bind_towgs84 crs v = .error (.Invalid "Invalid number of elements in TOWGS84Parameters") := by
  unfold bind_towgs84
  have a : Int.ofNat v.size ≠ 3 := fun e => h3 (Int.ofNat_inj.mp e)
  have b : Int.ofNat v.size ≠ 7 := fun e => h7 (Int.ofNat_inj.mp e)
  simp only [a, b, ne_eq, not_false_iff, and_self, ite_true]
  rfl

/-- A vertical CRS has no `+towgs84`: there is no geodetic CRS to shift. -/
theorem m5_bind_towgs84_vertical (c : VerticalCRS α) (v : Array α) (h : v.size = 3 ∨ v.size = 7) :
    bind_towgs84 (.Vertical c) v = .error (.Invalid "Cannot find GeodeticCRS in sourceCRS of TOWGS84 transformation") := by
  unfold bind_towgs84
  have a : ¬ (Int.ofNat v.size ≠ 3 ∧ Int.ofNat v.size ≠ 7) := by
    rintro ⟨x, y⟩
    rcases h with h | h
    · exact x (by rw [h]; rfl)
    · exact y (by rw [h]; rfl)
  simp only [a, ite_false]
  rfl

/-- On a geocentric CRS three numbers are the translations 1031, seven the position vector 1033, to EPSG:4978. -/
theorem m5_bind_towgs84_geocentric (g : GeocentricCRS α) (v : Array α) (h : v.size = 3 ∨ v.size = 7) :
    ∃ b t, bind_towgs84 (.Geodetic (.Geocentric g)) v = .ok (.Bound b) ∧ b.source = .Geodetic (.Geocentric g) ∧
      b.target = .Geodetic GeodeticCRS.epsg_4978 ∧ b.transformation = .Transformation t ∧
      t.method.code = if v.size = 3 then "1031" else "1033" := by
  unfold bind_towgs84
  rcases h with h | h
  · have s : Int.ofNat v.size = 3 := by rw [h]; rfl
    simp only [s, h, ite_true]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  · have s : Int.ofNat v.size = 7 := by rw [h]; rfl
    simp only [s, h]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-- On a derived geographic CRS the method follows the number of values and of axes: 9603 or 1035, 9606 or 1037. -/
theorem m5_bind_towgs84_derived (crs : Crs α) (axes : Int) (v : Array α) :
    ∃ b t, bind_towgs84_derived_geographic crs axes v = .ok (.Bound b) ∧ b.source = crs ∧
      b.target = .Geographic GeographicCRS.epsg_4326 ∧ b.transformation = .Transformation t ∧
      t.method.code = if v.size = 3 then (if axes = 2 then "9603" else "1035") else (if axes = 2 then "9606" else "1037") := by
  unfold bind_towgs84_derived_geographic
  by_cases h : v.size = 3 <;> by_cases k : axes = 2
  all_goals
    have s : decide (Int.ofNat v.size = 3) = decide (v.size = 3) := decide_eq_decide.mpr ⟨fun e => Int.ofNat_inj.mp e, fun e => by rw [e]; rfl⟩
    refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
    simp only [s, h, k, ne_eq, decide_true, decide_false, not_true, not_false_iff, ite_true, ite_false]
    rfl

/-- Without `+nadgrids`, `+towgs84` and `+geoidgrids` the CRS stays as it is, not bound. -/
theorem m5_not_bound (tokens : Array (String × String)) (crs : Crs α) (db : Option (factory.DatabaseContext α))
    (h1 : (projstring.token (α := α) tokens "nadgrids").isEmpty = true) (h2 : (projstring.token (α := α) tokens "towgs84").isEmpty = true)
    (h3 : (projstring.token (α := α) tokens "geoidgrids").isEmpty = true) : bind_if_needed tokens crs db = .ok crs := by
  unfold bind_if_needed
  simp only [h1, h2, h3, not_true, false_and, ite_false, ite_true]
  rfl

/-- `+nadgrids` wins over `+towgs84`, which is then not even read, but where the grids are the `@null` of the web Mercator. -/
theorem m5_nadgrids_first (tokens : Array (String × String)) (crs : Crs α) (db : Option (factory.DatabaseContext α))
    (h1 : (projstring.token (α := α) tokens "nadgrids").isEmpty = false) (h2 : ignores_nadgrids (α := α) tokens = false)
    (h3 : (projstring.token (α := α) tokens "geoidgrids").isEmpty = true) :
    bind_if_needed tokens crs db = .ok (bind_nadgrids crs (projstring.token (α := α) tokens "nadgrids")) := by
  unfold bind_if_needed
  simp only [h1, h2, h3, Bool.false_eq_true, not_false_iff, and_self, ite_true]
  rfl

/-- `+nadgrids` is ignored only for `+proj=merc +nadgrids=@null`. -/
theorem m5_ignores_nadgrids (tokens : Array (String × String)) (h : ignores_nadgrids (α := α) tokens = true) :
    projstring.token (α := α) tokens "proj" = "merc" ∧ projstring.token (α := α) tokens "nadgrids" = "@null" := by
  unfold ignores_nadgrids at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

end ProjModel.Gen.iso19111.bound_import
