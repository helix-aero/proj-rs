import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.geodetic_ops.s00
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.geodetic_ops.s03
import ProjModel.Gen.iso19111.geodetic_ops.s04

/-! # Operations between geodetic CRS: small rules -/

namespace ProjModel.M8GeodeticOps

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.geodetic_ops

/-- A null offset is chosen only when the caller found the same datum on both sides; a forced ballpark never is one. -/
theorem m8_same_datum (r : BallparkRule) : BallparkRule.same_datum (α := α) r = true ↔ r = .ByDatum true := by
  cases r with
  | ByDatum b => cases b <;> simp [BallparkRule.same_datum]
  | Forced => simp [BallparkRule.same_datum]

theorem m8_is_geocentric (c : Crs α) : geodetic_ops.is_geocentric c = true ↔ ∃ g, c = .Geodetic (.Geocentric g) := by
  constructor
  · intro h
    cases c with
    | Geodetic g =>
      cases g with
      | Geocentric d => exact ⟨d, rfl⟩
      | _ => cases h
    | _ => cases h
  · rintro ⟨g, rfl⟩; rfl

/-- A planetocentric CRS is spherical, with exactly two axes. -/
theorem m8_is_spherical_planetocentric (c : Crs α) (h : is_spherical_planetocentric c = true) :
    ∃ g, c = .Geodetic (.Spherical g) ∧ g.coordinate_system.axes.size = 2 := by
  cases c with
  | Geodetic g =>
    cases g with
    | Spherical d =>
      refine ⟨d, rfl, ?_⟩
      by_contra k
      have e : ¬ ((SphericalCS.axes' d.coordinate_system).size = 2) := k
      unfold is_spherical_planetocentric at h
      simp only [e, false_and, ite_false] at h
      cases h
    | _ => cases h
  | _ => cases h

/-- The number of axes exists for a geographic CRS only. -/
theorem m8_geographic_axes (c : Crs α) (g : GeographicCRS α) :
    geographic_axes (.Geographic g) = some (g.coordinate_system.axes.size : ℤ)
      ∧ (geographic_axes c = none ↔ factory.geographic_of c = none) := by
  refine ⟨rfl, ?_⟩
  unfold geographic_axes
  rw [Option.map_eq_none_iff]

/-- Without a datum on one side, the ellipsoids are not the same, and the prime meridian is Greenwich's 0. -/
theorem m8_no_frame (a b : Crs α) (h : equiv.geodetic_frame a = none) :
    same_ellipsoid a b = false ∧ same_ellipsoid b a = false ∧ prime_meridian_si a = 0.0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold same_ellipsoid; rw [h]; rfl
  · unfold same_ellipsoid; rw [h]
    cases equiv.geodetic_frame b <;> rfl
  · unfold prime_meridian_si; rw [h]; rfl

/-- With a datum on both sides, only the two ellipsoids count. -/
theorem m8_same_ellipsoid (a b : Crs α) (x y : GeodeticReferenceFrame α) (h : equiv.geodetic_frame a = some x)
    (k : equiv.geodetic_frame b = some y) :
    same_ellipsoid a b = x.ellipsoid.is_equivalent_to_with y.ellipsoid equiv.Equivalence.Equivalent ∧ prime_meridian_si a = x.prime_meridian.longitude.si_value := by
  constructor
  · unfold same_ellipsoid; rw [h, k]; rfl
  · unfold prime_meridian_si; rw [h]; rfl

/-- The geographic step of a geocentric CRS: longitude, latitude, height, on the same datum; anything else is refused. -/
theorem m8_geocentric_intermediate (c : Crs α) :
    ((∀ g, c ≠ .Geodetic g) → ∃ m, geocentric_intermediate c = .error (.Format m))
      ∧ (∀ g d, c = .Geodetic g → g.datum = some d → g.datum_ensemble = none →
          ∃ r, geocentric_intermediate c = .ok (.Geographic r) ∧ r.datum = some d ∧ r.identified.name = c.name ++ " (geographic)"
            ∧ r.coordinate_system.axes
              = (EllipsoidalCS.create_longitude_latitude .degree).axes.push (Axis.new "Ellipsoidal height" "h" "up" .metre) ∧ r.identified.domains = c.domains) := by
  constructor
  · intro h
    refine ⟨"geocentric CRS expected for its geographic intermediate", ?_⟩
    cases c <;> first | rfl | exact absurd rfl (h _)
  · rintro g d rfl h k
    unfold geocentric_intermediate GeographicCRS.create
    simp only [h, k]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- A change of axis order is a conversion between the two CRS asked for. -/
theorem m8_axis_order_change (s t : Crs α) (a b : GeographicCRS α) (o : CoordinateOperation α)
    (h : axis_order_change s t a b = .ok o) : ∃ c, o = .Conversion c ∧ c.source = some s ∧ c.target = some t := by
  unfold axis_order_change at h
  simp only [] at h
  generalize Conversion.create_axis_order_reversal (α := α) _ = r at h
  cases r with
  | error e => cases h
  | ok c => cases h; exact ⟨_, rfl, rfl, rfl⟩

/-- The operation carried by the two PROJ strings has no parameter, links the two CRS and is valid on the whole world; forced
between a geographic and a geocentric CRS, it is marked as a ballpark. -/
theorem m8_proj_based (s t : Crs α) :
    ∃ o, geodetic_proj_based s t = .ok o ∧ o.source = some s ∧ o.target = some t ∧ o.parameters = #[] ∧ o.ballpark = false
      ∧ o.identified.domains = #[factory.world_extent]
      ∧ forced_geographic_geocentric s t = .ok (.Transformation { o with ballpark := true }) :=
  ⟨_, rfl, rfl, rfl, (by simp), rfl, rfl, rfl⟩

/-- A transformation without its two CRS is inverted by its name alone. -/
theorem m8_inverse_operation_name (n : String) (t : Option (Crs α)) (h : n ≠ "") :
    inverse_operation_name n none t .Transformation = prefixed_inverse_name (α := α) n
      ∧ inverse_operation_name n none t .Concatenated = prefixed_inverse_name (α := α) n := by
  have e : n.isEmpty = false := by simpa using h
  constructor <;>
  · unfold inverse_operation_name
    simp [e, Id.run, pure]

end ProjModel.M8GeodeticOps
