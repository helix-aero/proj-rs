import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s03
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s05
import ProjModel.Gen.iso19111.select.s08
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.iso19111.select.s17

/-! # Choice of the operation: bases, boxes, axis orders -/

namespace ProjModel.M8Select

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.select

/-- The horizontal part: the first of the two components of a compound CRS, the CRS itself when it is not compound or has
another number of components. -/
theorem m8_horizontal_crs (c : Crs α) :
    (∀ k a b, c = .Compound k → k.components = #[a, b] → horizontal_crs c = a)
      ∧ (∀ k, c = .Compound k → k.components.size ≠ 2 → horizontal_crs c = c)
      ∧ ((∀ k, c ≠ .Compound k) → horizontal_crs c = c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro k a b rfl h
    unfold horizontal_crs CompoundCRS.components'
    simp only [h]; rfl
  · rintro k rfl h
    unfold horizontal_crs CompoundCRS.components'
    simp only [h, ite_false]
  · intro h
    cases c <;> first | rfl | exact absurd rfl (h _)

/-- The whole world has no limit in the target either; without an operation the box is given as it is. -/
theorem m8_reproject_box (o : Option (Gen.engine.Operation ℝ)) (w s e n : ℝ) :
    (∃ b, reproject_box o (-180) (-90) 180 90 = some b ∧ b.min_x = -b.max_x ∧ b.min_y = -b.max_y ∧ 1e308 < b.max_x ∧ 1e308 < b.max_y)
      ∧ (¬ (w = -180 ∧ e = 180 ∧ s = -90 ∧ n = 90) → reproject_box none w s e n = some ⟨w, s, e, n⟩) := by
  constructor
  · refine ⟨⟨-(1.7976931348623157e308 : ℝ), -(1.7976931348623157e308 : ℝ), (1.7976931348623157e308 : ℝ), (1.7976931348623157e308 : ℝ)⟩,
      ?_, rfl, rfl, by norm_num, by norm_num⟩
    unfold reproject_box
    rw [ite_eq_left (by simp only [num_eq, LotC.num_neg]; norm_num)]; rfl
  · intro h
    unfold reproject_box
    rw [ite_eq_right (by
      simp only [num_eq, LotC.num_neg]
      rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      exact h ⟨by rw [a]; norm_num, by rw [b]; norm_num, by rw [c]; norm_num, by rw [d]; norm_num⟩)]
    rfl

/-- Without geographic coordinates there is no axis in degrees to look for. -/
theorem m8_degree_order (c : Crs α) (h : factory.geographic_of c = none) : degree_order c = (false, false) := by
  unfold degree_order; rw [h]; rfl

/-- An engineering CRS, or a CRS derived from one. -/
theorem m8_is_engineering (c : Crs α) :
    select.is_engineering c = true ↔ (∃ e, c = .Engineering e) ∨ ∃ d, c = .Derived d ∧ d.kind = .Engineering := by
  cases c with
  | Engineering e => exact ⟨fun _ => Or.inl ⟨e, rfl⟩, fun _ => rfl⟩
  | Derived d =>
    have : select.is_engineering (.Derived d) = decide (d.kind = .Engineering) := rfl
    rw [this, decide_eq_true_eq]
    constructor
    · exact fun h => Or.inr ⟨d, rfl, h⟩
    · rintro (⟨e, h⟩ | ⟨e, h, k⟩)
      · cases h
      · cases h; exact k
  | _ =>
    constructor
    · intro h; cases h
    · rintro (⟨e, h⟩ | ⟨e, h, k⟩) <;> cases h

/-- A conversion is never a pair of national ETRS89 realizations; a transformation is one exactly when both names start
with `ETRS89-`. -/
theorem m8_etrs_pair (c : Conversion α) (t : Transformation α) (a b : Crs α) (h : t.source = some a) (k : t.target = some b) :
    etrs_pair (.Conversion c) = false
      ∧ etrs_pair (.Transformation t) = (Rs.startsWith a.name (Rs.pStr "ETRS89-") && Rs.startsWith b.name (Rs.pStr "ETRS89-")) := by
  refine ⟨rfl, ?_⟩
  have e : etrs_pair (.Transformation t) = (((t.source.map fun c => Rs.startsWith c.name (Rs.pStr "ETRS89-")).getD false)
      && ((t.target.map fun c => Rs.startsWith c.name (Rs.pStr "ETRS89-")).getD false)) := rfl
  rw [e, h, k]; rfl

/-- The base of a geographic or projected CRS, for boxes: the same ellipsoid, the Greenwich meridian, longitude then
latitude in degrees. -/
theorem m8_lon_lat_base (g : GeographicCRS α) (p : ProjectedCRS α) (e : Ellipsoid α) (h : g.ellipsoid = some e)
    (k : p.base = .Geographic g) :
    ∃ r, lon_lat_base (.Geographic g) = some (.Geographic r) ∧ lon_lat_base (.Projected p) = some (.Geographic r)
      ∧ lon_lat_base (.Geodetic (.Geographic g)) = some (.Geographic r)
      ∧ r.coordinate_system = .create_longitude_latitude .degree
      ∧ ∃ d, r.datum = some d ∧ d.ellipsoid = e ∧ d.prime_meridian = .greenwich := by
  refine ⟨⟨.named "unnamed crs", some (.create "unnamed datum" e .greenwich), none, .create_longitude_latitude .degree, false⟩,
    ?_, ?_, ?_, rfl, _, rfl, rfl, rfl⟩
  · unfold lon_lat_base lon_lat_base.once; simp only [h]; rfl
  · unfold lon_lat_base lon_lat_base.once ProjectedCRS.base_crs; simp only [k, h]; rfl
  · unfold lon_lat_base lon_lat_base.once; simp only [h]; rfl

/-- A geocentric CRS is its own reference, and has no longitude-latitude base of its own. -/
theorem m8_reference_base (c : GeocentricCRS α) :
    reference_base (.Geodetic (.Geocentric c)) = some (.Geodetic (.Geocentric c))
      ∧ lon_lat_base (.Geodetic (.Geocentric c)) = none := ⟨rfl, rfl⟩

/-- A conversion asks for no grid, whatever the database says. -/
theorem m8_grid_names (c : Conversion α) (db : factory.DatabaseContext α) :
    grid_names (.Conversion c) = #[] ∧ proj_grid_names (.Conversion c) db = .ok #[] ∧ proj_grids (.Conversion c) db = .ok #[] := by
  have a : grid_names (.Conversion c) = #[] := rfl
  have b : proj_grid_names (.Conversion c) db = .ok #[] := rfl
  refine ⟨a, b, ?_⟩
  unfold proj_grids
  rw [a, b]
  change Except.ok (Rs.dedupBy _ (Rs.sortBy Rs.cmpS (#[].map _))) = _
  simp [Rs.sortBy, Rs.dedupBy]

end ProjModel.M8Select
