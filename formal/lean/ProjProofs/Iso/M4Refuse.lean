import ProjProofs.Reals
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.wkt.niche.s17
import ProjModel.Gen.iso19111.wkt.s20

/-! # What the reader and the writer of WKT refuse, with the message -/

namespace ProjModel.M4Refuse

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

variable {α : Type} [Num α]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## The reader: a node that must be there -/

/-- A projected CRS without its conversion is refused. -/
theorem m4_projected_missing (p : WktParser α) (n : WktNode)
    (h : WktNode.child (α := α) n #["CONVERSION", "PROJECTION"] = none) :
    WktParser.build_projected (α := α) p n = .error (invalid (α := α) "missing CONVERSION node") := by
  unfold WktParser.build_projected
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d
  unfold WktParser.build_projected.once
  exact Eq.trans (ite_eq_left (by rw [h]; rfl)) rfl

/-- A geodetic CRS with neither a datum nor an ensemble is refused. -/
theorem m4_geodetic_missing (p : WktParser α) (n : WktNode)
    (h : WktNode.child (α := α) n #["DATUM", "GEODETICDATUM", "TRF"] = none) (k : WktNode.child (α := α) n #["ENSEMBLE"] = none) :
    WktParser.build_geodetic_crs (α := α) p n = .error (invalid (α := α) "Missing DATUM or ENSEMBLE node") := by
  unfold WktParser.build_geodetic_crs
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d
  unfold WktParser.build_geodetic_crs.once
  simp only [h, k, Option.isNone_none, and_self, ite_true]; rfl

/-- A conversion without a method is refused. -/
theorem m4_conversion_missing (p : WktParser α) (n : WktNode) (l a : UnitOfMeasure α)
    (h : WktNode.child (α := α) n #["METHOD", "PROJECTION"] = none) :
    WktParser.build_conversion (α := α) p n l a = .error (invalid (α := α) "missing METHOD node") := by
  unfold WktParser.build_conversion
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d
  unfold WktParser.build_conversion.once
  simp only [h]; rfl

/-- A derived projected CRS without its base is refused, and a derived vertical one too. -/
theorem m4_derived_missing (p : WktParser α) (n : WktNode) :
    (WktNode.child (α := α) n #["BASEPROJCRS"] = none →
      WktParser.build_derived_projected (α := α) p n = .error (invalid (α := α) "not enough children in BASEPROJCRS node")) ∧
    (WktNode.child (α := α) n #["BASEVERTCRS"] = none →
      WktParser.build_derived_vertical (α := α) p n = .error (niche.missing (α := α) "BASEVERTCRS")) := by
  constructor <;> intro h
  · unfold WktParser.build_derived_projected
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d
    unfold WktParser.build_derived_projected.once
    simp only [h]; rfl
  · unfold WktParser.build_derived_vertical
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d
    unfold WktParser.build_derived_vertical.once
    simp only [h]; rfl

/-- A datum without its ellipsoid is refused. -/
theorem m4_datum_missing (p : WktParser α) (n : WktNode) (m : PrimeMeridian α) (y : Option WktNode)
    (h : WktNode.child (α := α) n #["ELLIPSOID", "SPHEROID"] = none) :
    WktParser.build_geodetic_datum (α := α) p n m y = .error (invalid (α := α) "missing ELLIPSOID") ∧
      ∀ q, WktParser.build_ensemble (α := α) p n q .Ellipsoid = .error (invalid (α := α) "missing ELLIPSOID") := by
  constructor
  · unfold WktParser.build_geodetic_datum
    simp only [h]; rfl
  · intro q
    unfold WktParser.build_ensemble
    simp only [h, Option.isNone_none, and_self, ite_true]; rfl

/-- A vertical CRS without a datum of any kind is refused. -/
theorem m4_vertical_missing (p : WktParser α) (n : WktNode)
    (h1 : WktNode.child (α := α) n #["VDATUM", "VERT_DATUM", "VERTICALDATUM", "VRF"] = none)
    (h2 : WktNode.child (α := α) n #["ENSEMBLE"] = none)
    (h3 : ci_eq (α := α) n.value "VERTCS" = false ∨ WktNode.child (α := α) n #["DATUM"] = none) :
    WktParser.build_vertical (α := α) p n = .error (invalid (α := α) "Missing VDATUM or ENSEMBLE node") := by
  have e : (if ci_eq (α := α) n.value "VERTCS" = true then WktNode.child (α := α) n #["DATUM"] else none) = none := by
    rcases h3 with h | h <;> simp [h]
  unfold WktParser.build_vertical
  simp only [h1, h2, e, Option.isNone_none, and_self, ite_true]; rfl

/-- An ellipsoid needs three children and a prime meridian two. -/
theorem m4_too_short (p : WktParser α) (n : WktNode) (u : UnitOfMeasure α) :
    (n.children.size < 3 → WktParser.build_ellipsoid (α := α) p n =
      .error (invalid (α := α) ("not enough children in " ++ n.value ++ " node"))) ∧
    (n.children.size < 2 → WktParser.build_prime_meridian (α := α) p n u =
      .error (invalid (α := α) ("not enough children in " ++ n.value ++ " node"))) := by
  constructor <;> intro h
  · unfold WktParser.build_ellipsoid
    have : (Int.ofNat n.children.size) < (3 : Int) := by simp; omega
    simp only [this, ite_true]; rfl
  · unfold WktParser.build_prime_meridian
    have : (Int.ofNat n.children.size) < (2 : Int) := by simp; omega
    simp only [this, ite_true]; rfl

/-- A temporal CRS and a parametric CRS need their datum. -/
theorem m4_niche_missing (p : WktParser α) (n : WktNode) :
    (WktNode.child (α := α) n #["TDATUM", "TIMEDATUM"] = none →
      WktParser.build_temporal_crs (α := α) p n = .error (invalid (α := α) "Missing TDATUM / TIMEDATUM node")) ∧
    (WktNode.child (α := α) n #["PDATUM", "PARAMETRICDATUM"] = none →
      WktParser.build_parametric_crs (α := α) p n = .error (invalid (α := α) "Missing PDATUM / PARAMETRICDATUM node")) := by
  constructor <;> intro h
  · unfold WktParser.build_temporal_crs; simp only [h]; rfl
  · unfold WktParser.build_parametric_crs; simp only [h]; rfl

/-- An engineering CRS without its datum is never accepted, but for the `LOCAL_CS` of WKT 1. -/
theorem m4_engineering_missing (p : WktParser α) (n : WktNode)
    (h : WktNode.child (α := α) n #["EDATUM", "ENGINEERINGDATUM", "LOCAL_DATUM"] = none)
    (k : ci_eq (α := α) n.value "LOCAL_CS" = false) : ∃ e, WktParser.build_engineering (α := α) p n = .error e := by
  unfold WktParser.build_engineering
  simp only [h, k, Bool.false_eq_true, ite_false, bind, Except.bind]
  cases WktParser.build_properties (α := α) p n with
  | error e => exact ⟨e, rfl⟩
  | ok r => exact ⟨_, rfl⟩

/-- A transformation without a method is never accepted. -/
theorem m4_transformation_missing (p : WktParser α) (n : WktNode) (h : WktNode.child (α := α) n #["METHOD"] = none) :
    ∃ e, WktParser.build_transformation (α := α) p n = .error e := by
  unfold WktParser.build_transformation
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d
  unfold WktParser.build_transformation.once
  simp only [h, bind, Except.bind]
  cases WktParser.build_properties (α := α) p n with
  | error e => exact ⟨e, rfl⟩
  | ok r => exact ⟨_, rfl⟩

/-- Without scope, area, box, heights or dates there is no domain, and the reader is unchanged. -/
theorem m4_no_domain (p : WktParser α) (n : WktNode)
    (h : ∀ k ∈ ["SCOPE", "AREA", "BBOX", "VERTICALEXTENT", "TIMEEXTENT"], WktNode.child (α := α) n #[k] = none) :
    WktParser.build_domain (α := α) p n = .ok (none, p) := by
  unfold WktParser.build_domain
  simp only [h "SCOPE" (by simp), h "AREA" (by simp), h "BBOX" (by simp), h "VERTICALEXTENT" (by simp), h "TIMEEXTENT" (by simp),
    Option.isNone_none, and_self, ite_true]
  rfl

/-! ## The writer: what an edition cannot say -/

open Gen.iso19111.wkt in
/-- A derived projected CRS is written in WKT 2 of 2019 only. -/
theorem m4_write_derived_projected (c : DerivedProjectedCRS α) (f : WktFormatter α)
    (h : f.wkt2 = false ∨ f.keywords_2019 = false) :
    wkt.niche.export_derived_projected (α := α) c f =
      .error (.Format "DerivedProjectedCRS can only be exported to WKT2:2019") := by
  unfold wkt.niche.export_derived_projected
  have : (¬ (f.wkt2 = true)) ∨ (¬ (f.keywords_2019 = true)) := by simpa using h
  simp only [this, ite_true]; rfl

open Gen.iso19111.wkt in
/-- A derived CRS that is not vertical is refused by WKT 1, with the message of its kind. -/
theorem m4_write_derived (c : niche.DerivedCRS α) (f : WktFormatter α) (h : f.wkt2 = false)
    (k : niche.DerivedCRS.kind (α := α) c ≠ .Vertical) :
    wkt.niche.export_derived (α := α) c f =
      .error (.Format (wkt.niche.derived_wkt_refusal (α := α) (niche.DerivedCRS.kind (α := α) c))) := by
  unfold wkt.niche.export_derived
  simp only [h, k, Bool.false_eq_true, not_false_eq_true, false_and, ite_true, ite_false]; rfl

open Gen.iso19111.wkt in
/-- A motion of points is written in WKT 2 of 2019 only. -/
theorem m4_write_motion (t : model.Transformation α) (f : WktFormatter α) (m : Transformation.is_point_motion (α := α) t = true)
    (h : f.wkt2 = false ∨ f.keywords_2019 = false) :
    wkt.export_transformation (α := α) t f = .error (.Format "Transformation can only be exported to WKT2:2019") := by
  unfold wkt.export_transformation
  generalize wkt.export_bound.deep (α := α) Rs.loopFuel = d
  unfold wkt.export_transformation.once
  have : ¬ ((f.wkt2 = true) ∧ (f.keywords_2019 = true)) := by
    rcases h with h | h <;> simp [h]
  simp only [m, this, not_false_eq_true, and_self, ite_true]; rfl

open Gen.iso19111.wkt in
/-- A height is needed to write a geographic CRS as a compound one. -/
theorem m4_write_height (c : GeographicCRS α) (f : WktFormatter α) (h : c.coordinate_system.axes.size ≤ 2) :
    wkt.export_ellipsoidal_height_compound (α := α) c f =
      .error (.Format "a geographic 3D CRS has no ellipsoidal height axis") := by
  unfold wkt.export_ellipsoidal_height_compound
  generalize wkt.export_bound.deep (α := α) Rs.loopFuel = d
  unfold wkt.export_ellipsoidal_height_compound.once
  have : Rs.getO c.coordinate_system.axes (2 : Int) = none := by simp [Rs.getO, h]
  simp only [this]; rfl

end ProjModel.M4Refuse
