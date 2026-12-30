import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.projstring.s03

/-! # `iso19111::projstring`: the export of a CRS as a PROJ string, and what it refuses -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- A geographic CRS always has a PROJ string; a spherical one never has, and the refusal says so. -/
theorem m5_geodetic_export (g : GeographicCRS α) (s : SphericalGeodeticCRS α) (x : ProjExtras α) :
    (GeodeticCRS.Geographic g).export_with x = .ok (geographic_proj g x) ∧
    (GeodeticCRS.Geographic g).export_to_proj_string = .ok g.export_to_proj_string ∧
    (GeodeticCRS.Spherical s).export_with x = .error (.Format "GeodeticCRS::exportToPROJString() not supported on spherical planetocentric coordinate systems") := ⟨rfl, rfl, rfl⟩

/-- A geocentric CRS with `+towgs84` needs axes, in metres; without the shift it is the plain export. -/
theorem m5_geocentric_export (g : GeocentricCRS α) (x : ProjExtras α) (v : Array α) :
    (x.towgs84 = none → g.export_with x = g.export_to_proj_string) ∧
    (x.towgs84 = some v → Rs.getO g.coordinate_system.axes 0 = none → g.export_with x = .error (.Format "a geocentric CRS has no axis")) ∧
    (∀ a, x.towgs84 = some v → Rs.getO g.coordinate_system.axes 0 = some a → a.unit.name ≠ "metre" →
      g.export_with x = .error (.Format "geocentric CRS PROJ export requires a metre unit")) := by
  unfold GeocentricCRS.export_with CartesianCS.axes'
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h]
  · intro h k; rw [h]; dsimp only; rw [k]; rfl
  · intro a h k n
    have n' : a.unit'.name' ≠ "metre" := n
    rw [h]; dsimp only; rw [k]
    show (if a.unit'.name' ≠ "metre" then _ else _) = _
    rw [ite_eq_left n']; rfl

/-- The clauses of a geocentric CRS: none without a datum, the ellipsoid alone on Greenwich, the ellipsoid then `+pm` elsewhere. -/
theorem m5_geocentric_clauses (g : GeocentricCRS α) :
    (g.frame = none → g.ellipsoid_and_meridian_clauses = #[]) ∧
    (∀ f, g.frame = some f → prime_meridian_proj f.prime_meridian = none → g.ellipsoid_and_meridian_clauses = #[ellipsoid_proj f.ellipsoid]) ∧
    (∀ f c, g.frame = some f → prime_meridian_proj f.prime_meridian = some c →
      g.ellipsoid_and_meridian_clauses = #[ellipsoid_proj f.ellipsoid, c]) := by
  unfold GeocentricCRS.ellipsoid_and_meridian_clauses GeodeticReferenceFrame.prime_meridian' GeodeticReferenceFrame.ellipsoid'
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h]; rfl
  · intro f h k; rw [h]; simp only [Id.run, pure, bind, k]; rfl
  · intro f c h k; rw [h]; simp only [Id.run, pure, bind, k]; rfl

/-- The string of PROJ kept with a geographic CRS goes before the one built from its datum, whatever the shift. -/
theorem m5_geographic_extension (g : GeographicCRS α) (x : ProjExtras α) (t : String) (h : extension_proj g.identified = some t) :
    geographic_proj g x = t ∧ g.export_to_proj_string = t := by
  have e : ∀ y : ProjExtras α, geographic_proj g y = t := by
    intro y; unfold geographic_proj; rw [h]; rfl
  exact ⟨e x, e _⟩

/-- Without a shift a datum that PROJ knows is written by its name alone, not by its ellipsoid. -/
theorem m5_datum_clause (g : GeographicCRS α) (x : ProjExtras α) (t : String) (h : x.has_shift = false)
    (k : x.datum_token_of (datum_token g) = some t) : crs_datum_clause (.Geographic g) x = "+datum=" ++ t := by
  unfold crs_datum_clause
  rw [h]; dsimp only; rw [k]; rfl

/-- The affine transformation is the method 9624 or one of the two names; another method has no such string. -/
theorem m5_affine_method (c : Conversion α) (h : c.method.code ≠ "9624")
    (h1 : Rs.eqIgnoreCase c.method.name "3D Affine parametric transformation" = false)
    (h2 : Rs.eqIgnoreCase c.method.name "Affine parametric transformation" = false) : c.affine_parametric_proj_string = none := by
  unfold Conversion.affine_parametric_proj_string OperationMethod.name'
  simp only [Id.run, pure, bind, h, h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, not_false_iff, and_self, ite_true]

/-- A derived CRS that is not geographic has no PROJ string, and the refusal starts and ends the same for every kind. -/
theorem m5_derived_kind (c : niche.DerivedCRS α) (x : ProjExtras α) (h : c.kind ≠ .Geographic) :
    ∃ kind, derived_geographic_proj c x = .error (.Format ("Derived" ++ kind ++ "CRS cannot be exported to PROJ string")) := by
  unfold derived_geographic_proj
  rw [ite_eq_left h]
  exact ⟨_, rfl⟩

/-- The pseudo-Mercator string is the export of a projected CRS as long as it has no shift and no `+over`. -/
theorem m5_projected_pseudo (p : ProjectedCRS α) (x : ProjExtras α) (t : String) (h : p.pseudo_mercator_proj = some t)
    (s : x.has_shift = false) (o : p.identified.over = false) : p.export_with x = .ok t := by
  unfold ProjectedCRS.export_with
  rw [h]
  simp only [Option.filter, s, Bool.not_false, ite_true, o, Bool.false_eq_true, ite_false]; rfl

/-- A pipeline that makes a geocentric CRS is refused, with the same error, when the datum of its first step is. -/
theorem m5_geocentric_pipeline (s : Array PipeStep) (e : FactoryError)
    (h : (datum_from_proj (step_tokens (α := α) (Rs.idx s 0)) : Except FactoryError (GeodeticReferenceFrame α)) = .error e) :
    (geocentric_from_pipeline s : Except FactoryError (Crs α)) = .error e := by
  unfold geocentric_from_pipeline
  dsimp only
  rw [h]; rfl

/-- A derived CRS on a geocentric base has no pole step. -/
theorem m5_no_pole_step (d : niche.DerivedCRS α) (g : GeocentricCRS α) (h : d.geodetic_base = some (.Geocentric g)) :
    derived_pole_step d = none := by
  unfold derived_pole_step; rw [h]

end ProjModel.Gen.iso19111.projstring
