import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # `iso19111::model`: what `Crs` answers for every kind of system, and what renaming keeps -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.model

open LotC

/-- The name, identifiers, domains and deprecation of a system are those of the one record its kind carries. -/
theorem m1_crs_identified (c : Crs ℝ) : c.identified_mut = c.identified ∧ c.name = c.identified.name ∧ c.identifiers = c.identified.identifiers ∧
    c.domains = c.identified.domains ∧ c.is_deprecated = c.identified.deprecated := by
  cases c <;> try exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rename_i g
  cases g <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The same for a geodetic system, seen through `GeodeticCRS`. -/
theorem m1_geodetic_identified (c : GeodeticCRS ℝ) : c.name = (Crs.Geodetic c).identified.name ∧
    c.identifiers = (Crs.Geodetic c).identified.identifiers ∧ c.domains = (Crs.Geodetic c).identified.domains := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- A name without the suffix ` (deprecated)` replaces the name, and only the name. -/
theorem m1_alter_name (c : Crs ℝ) (n : String) (h : Rs.stripSuffix n (Rs.pStr " (deprecated)") = none) :
    (c.alter_name n).identified = { c.identified with name := n } ∧ (c.alter_name n).ctorIdx = c.ctorIdx := by
  unfold Crs.alter_name
  simp only [h]
  cases c <;> try exact ⟨rfl, rfl⟩
  rename_i g
  cases g <;> exact ⟨rfl, rfl⟩

/-- The suffix ` (deprecated)` is cut from the name and marks the system as deprecated; the rest is kept. -/
theorem m1_alter_name_deprecated (c : Crs ℝ) (n s : String) (h : Rs.stripSuffix n (Rs.pStr " (deprecated)") = some s) :
    (c.alter_name n).identified = { c.identified with name := s, deprecated := true } ∧ (c.alter_name n).ctorIdx = c.ctorIdx := by
  unfold Crs.alter_name
  simp only [h]
  cases c <;> try exact ⟨rfl, rfl⟩
  rename_i g
  cases g <;> exact ⟨rfl, rfl⟩

/-- The canonical bound system put on a system is read back; nothing else of the record changes. -/
theorem m1_canonical_bound (c : Crs ℝ) (b : BoundCRS ℝ) : (c.with_canonical_bound b).canonical_bound_crs = some b ∧
    (c.with_canonical_bound b).identified = { c.identified with canonical_bound := some b } ∧ (c.with_canonical_bound b).name = c.name ∧
    (c.with_canonical_bound b).identifiers = c.identifiers := by
  cases c <;> try exact ⟨rfl, rfl, rfl, rfl⟩
  rename_i g
  cases g <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The code found for an authority is one of the identifiers, in the space asked for, the case put aside. -/
theorem m1_authority_code (c : Crs ℝ) (a : String) : (∀ i, c.authority_code a = some i → i ∈ c.identifiers ∧ Rs.lower i.code_space = Rs.lower a) ∧
    (c.authority_code a = none ↔ ∀ i ∈ c.identifiers, Rs.lower i.code_space ≠ Rs.lower a) := by
  unfold Crs.authority_code
  constructor
  · intro i h
    have p := Array.find?_some h
    exact ⟨Array.mem_of_find?_eq_some h, by simpa [Rs.eqIgnoreCase] using p⟩
  · simp [Rs.eqIgnoreCase]

/-- The derived systems are the projected ones and those that carry a conversion from a base. -/
theorem m1_is_derived (c : Crs ℝ) : c.is_derived = true ↔ (∃ p, c = .Projected p) ∨ (∃ p, c = .DerivedProjected p) ∨ ∃ d, c = .Derived d := by
  cases c <;> simp [Crs.is_derived]

/-- A bound system answers for its source, a derived one for its base, and a vertical one for itself; a horizontal system has no vertical frame. -/
theorem m1_vertical_frame (v : VerticalCRS ℝ) (g : GeographicCRS ℝ) (p : ProjectedCRS ℝ) (e : EngineeringCRS ℝ) : (Crs.Vertical v).vertical_frame = v.datum' ∧
    (Crs.Geographic g).vertical_frame = none ∧ (Crs.Projected p).vertical_frame = none ∧ (Crs.Engineering e).vertical_frame = none := ⟨rfl, rfl, rfl, rfl⟩

/-- A geographic or vertical system is dynamic exactly when its frame has a reference epoch. -/
theorem m1_is_dynamic (v : VerticalCRS ℝ) (e : EngineeringCRS ℝ) :
    ((Crs.Vertical v).is_dynamic = true ↔ ∃ f, v.datum' = some f ∧ f.frame_reference_epoch.isSome = true) ∧ (Crs.Engineering e).is_dynamic = false := by
  refine ⟨?_, rfl⟩
  unfold Crs.is_dynamic
  rw [show (Crs.Vertical v).geodetic_frame = none from rfl, (m1_vertical_frame v default default default).1]
  cases v.datum' <;> simp

/-- Allowing WKT1 out of the standard marks a geographic or projected system, or the source of a bound one, and changes no name nor identifier. -/
theorem m1_non_conformant (c : Crs ℝ) : (set_non_conformant_wkt1 c).name = c.name ∧ (set_non_conformant_wkt1 c).identifiers = c.identifiers ∧
    (set_non_conformant_wkt1 c).ctorIdx = c.ctorIdx := by
  unfold set_non_conformant_wkt1 set_non_conformant_wkt1.once
  cases c <;> exact ⟨rfl, rfl, rfl⟩

theorem m1_non_conformant_mark (g : GeographicCRS ℝ) (p : ProjectedCRS ℝ) (v : VerticalCRS ℝ) :
    (set_non_conformant_wkt1 (.Geographic g)).identified.allow_non_conformant_wkt1 = true ∧
    (set_non_conformant_wkt1 (.Projected p)).identified.allow_non_conformant_wkt1 = true ∧ set_non_conformant_wkt1 (.Vertical v) = .Vertical v :=
  ⟨rfl, rfl, rfl⟩

/-- A second derivation applies to a projected system: it is refused for the others that hold no projected component. -/
theorem m1_horizontal_derived (n : String) (k : Conversion ℝ) (s : CoordinateSystem ℝ) (p : ProjectedCRS ℝ) (g : GeographicCRS ℝ) (v : VerticalCRS ℝ) :
    (Crs.Projected p).add_horizontal_derived_conversion n k s = .ok (.DerivedProjected (DerivedProjectedCRS.create n p k s)) ∧
    (∃ e, (Crs.Geographic g).add_horizontal_derived_conversion n k s = .error e) ∧ ∃ e, (Crs.Vertical v).add_horizontal_derived_conversion n k s = .error e :=
  ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-! ## The systems of one kind -/

/-- Adding an identifier appends it, for each kind of system, even with an empty part. -/
theorem m1_with_identifier (g : GeographicCRS ℝ) (p : ProjectedCRS ℝ) (v : VerticalCRS ℝ) (c : CompoundCRS ℝ) (d : GeodeticCRS ℝ) (s k : String) :
    (g.with_identifier s k).identifiers = g.identifiers.push (Identifier.new (α := ℝ) s k) ∧
    (p.with_identifier s k).identifiers = p.identifiers.push (Identifier.new (α := ℝ) s k) ∧
    (v.with_identifier s k).identifiers = v.identifiers.push (Identifier.new (α := ℝ) s k) ∧
    (c.with_identifier s k).identifiers = c.identifiers.push (Identifier.new (α := ℝ) s k) ∧
    (d.with_identifier s k).identifiers = d.identifiers.push (Identifier.new (α := ℝ) s k) ∧ (d.with_identifier s k).name = d.name := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> cases d <;> rfl

/-- The domains given replace the old ones and leave the datum, axes and name of a geodetic system. -/
theorem m1_geodetic_with_domains (c : GeodeticCRS ℝ) (d : Array (ObjectDomain ℝ)) : (c.with_domains d).domains = d ∧ (c.with_domains d).name = c.name ∧
    (c.with_domains d).datum = c.datum ∧ (c.with_domains d).datum_ensemble = c.datum_ensemble ∧
    (c.with_domains d).coordinate_system = c.coordinate_system ∧ (c.with_domains d).identifiers = c.identifiers := by
  cases c <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A geodetic system with a datum has the ellipsoid and the prime meridian of that datum, whatever its kind and its ensemble. -/
theorem m1_geodetic_of_datum (c : GeodeticCRS ℝ) (f : GeodeticReferenceFrame ℝ) (h : c.datum = some f) :
    c.ellipsoid = some f.ellipsoid' ∧ c.prime_meridian = some f.prime_meridian' := by
  constructor
  · cases c <;> simp only [GeodeticCRS.datum] at h
    · unfold GeodeticCRS.ellipsoid GeographicCRS.ellipsoid
      unfold GeographicCRS.datum' at h
      simp only [h]; rfl
    · simp [GeodeticCRS.ellipsoid, h]
    · simp [GeodeticCRS.ellipsoid, h]
  · simp [GeodeticCRS.prime_meridian, h]

/-- Without a datum, a geographic system takes the ellipsoid of the first geodetic member of its ensemble. -/
theorem m1_geographic_ellipsoid (g : GeographicCRS ℝ) (e : DatumEnsemble ℝ) (f : GeodeticReferenceFrame ℝ) (r : List (Datum ℝ)) (hd : g.datum = none)
    (he : g.ensemble = some e) (hm : e.members = ⟨.Geodetic f :: r⟩) : g.ellipsoid = some f.ellipsoid' := by
  unfold GeographicCRS.ellipsoid
  simp only [hd, he]
  simp [DatumEnsemble.members', hm, id_run, id_pure]

/-- The third axis is added once: a second call changes nothing, and a system that has not two axes is kept as it is. -/
theorem m1_promote (g : GeographicCRS ℝ) : g.promote_to_3d.promote_to_3d = g.promote_to_3d ∧
    (g.coordinate_system.axes.size = 2 → g.promote_to_3d.coordinate_system.axes.size = 3) ∧ (g.coordinate_system.axes.size ≠ 2 → g.promote_to_3d = g) ∧
    g.promote_to_3d.name = g.name ∧ g.promote_to_3d.identifiers = g.identifiers ∧ g.promote_to_3d.datum' = g.datum' := by
  by_cases h : g.coordinate_system.axes.size = 2
  · have e : g.promote_to_3d = { g with coordinate_system := { g.coordinate_system with axes := g.coordinate_system.axes.push (Axis.new "Ellipsoidal height" "h" "up" UnitOfMeasure.metre) } } := by
      unfold GeographicCRS.promote_to_3d
      simp [h]
    refine ⟨?_, fun _ => ?_, fun k => absurd h k, ?_, ?_, ?_⟩
    · rw [e]
      unfold GeographicCRS.promote_to_3d
      simp [h]
    · rw [e]; simp [h]
    all_goals rw [e]; rfl
  · have e : g.promote_to_3d = g := by
      unfold GeographicCRS.promote_to_3d
      have : ¬ ((g.coordinate_system.axes.size : ℤ) = 2) := by omega
      simp [this]
    rw [e, e]
    exact ⟨rfl, fun k => absurd k h, fun _ => rfl, rfl, rfl, rfl⟩

/-- A geographic system and a vertical one give a three-dimensional system without identifier, on the datum of the first, whose third axis
has the direction and the unit of the vertical one. -/
theorem m1_ellipsoidal_height (g : GeographicCRS ℝ) (v : VerticalCRS ℝ) :
    (ellipsoidal_height_geographic g v).identifiers = #[] ∧ (ellipsoidal_height_geographic g v).datum' = g.datum' ∧
    (ellipsoidal_height_geographic g v).coordinate_system.axes = g.coordinate_system.axes.push
      (Axis.new "Ellipsoidal height" "h" v.coordinate_system.axis.direction v.coordinate_system.axis.unit) := by
  unfold ellipsoidal_height_geographic
  simp only [id_run, id_pure, id_bind]
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A vertical system keeps one geoid model: the last given. -/
theorem m1_geoid_models (v : VerticalCRS ℝ) (m k : GeoidModel ℝ) : ((v.with_geoid_model m).with_geoid_model k).geoid_models' = #[k] ∧
    (v.with_geoid_model m).name = v.name ∧ (v.with_geoid_model m).datum' = v.datum' := ⟨rfl, rfl, rfl⟩

/-- The operation that derives a projected system goes from its base to itself, and is its conversion. -/
theorem m1_deriving_operation (p : ProjectedCRS ℝ) : p.deriving_operation.source_crs = p.base_crs ∧ p.deriving_operation.target_crs = p ∧
    p.deriving_operation.conversion' = p.deriving_conversion := ⟨rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.model
