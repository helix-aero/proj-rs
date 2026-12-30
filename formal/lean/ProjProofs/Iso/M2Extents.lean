import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: areas, ellipsoids and identifiers derived from others -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

section any
variable {α : Type} [Num α]

/-- An operation without an identifier, or with several, is not marked: only a single one can be derived from. -/
theorem derived_from_only_one (o : model.CoordinateOperation α) (h : o.identifiers.size ≠ 1) :
    derived_from_identifier o = o := by
  cases o <;>
  · unfold derived_from_identifier
    dsimp only
    rw [ite_eq_right (by intro k; apply h; exact Int.ofNat.inj k)]
    rfl

/-- An operation already marked `DERIVED_FROM` is not marked a second time. -/
theorem derived_from_marked (o : model.CoordinateOperation α)
    (h : Rs.contains ((Rs.idx o.identifiers 0).code_space' (α := α)) (Rs.pStr "DERIVED_FROM") = true) :
    derived_from_identifier o = o := by
  cases o <;>
  · unfold derived_from_identifier
    dsimp only
    split_ifs <;> first
      | rfl
      | exact absurd h (by assumption)

/-- Between two NAD83(CSRS) systems, neither NAD83 nor WGS 84 is a pivot. -/
theorem pivot_allowed_csrs (a b p : model.Crs α) (ha : Rs.startsWith (model.Crs.name a) (Rs.pStr "NAD83(CSRS)") = true)
    (hb : Rs.startsWith (model.Crs.name b) (Rs.pStr "NAD83(CSRS)") = true)
    (hp : model.Crs.name p = "NAD83" ∨ model.Crs.name p = "WGS 84") : pivot_allowed a b p = false := by
  have np : Rs.startsWith (model.Crs.name p) (Rs.pStr "ITRF") = false := by
    rcases hp with hp | hp <;> rw [hp] <;> decide
  unfold pivot_allowed
  dsimp only
  simp only [np]
  rw [ite_eq_right (by simp)]
  simp only [ha, hb]
  rcases hp with hp | hp <;> simp [hp]

/-- The area asked for wins over the extents of the CRSs. -/
theorem sort_extents_area (c : CoordinateOperationContext α) (s t : Option (model.ObjectDomain α)) (a : model.ObjectDomain α)
    (h : c.area_of_interest = some a) : (SortExtents.new c s t).area = some a := by
  simp [SortExtents.new, h]

/-- The base of a projected CRS that has the identifier of the source is that source, whatever is said of the registry. -/
theorem projection_uses_source_same (s : model.Crs α) (p : model.ProjectedCRS α) (r : RegistryUse)
    (h : same_authority s p.base_crs = true) : projection_uses_source s p r = true := by
  unfold projection_uses_source
  simp only [h]
  rfl

/-- The depth that goes with a height: the same datum and the same unit, down instead of up, and no geoid model. -/
theorem depth_from_height (v : model.VerticalCRS α) : ∃ d, depth_crs_from_height v = .Vertical d ∧ d.datum' = v.datum'
    ∧ d.coordinate_system'.axis'.direction' = "down" ∧ d.coordinate_system'.axis'.unit' = v.coordinate_system'.axis'.unit' :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- The tail adds one conversion at most, after the steps given. -/
theorem append_tail_spec (steps : Array (model.ConcatenatedStep α)) (t : model.Crs α) :
    append_geographic_geocentric_tail steps t = steps
      ∨ ∃ b, append_geographic_geocentric_tail steps t = steps.push { operation := .Conversion b, reverse := false } := by
  unfold append_geographic_geocentric_tail
  dsimp only
  cases steps.back? with
  | none => exact .inl rfl
  | some l =>
    dsimp only
    split
    · split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    · exact .inl rfl

end any

/-- The semi-minor axis is the one given; without it, it is the major axis when the flattening is zero, and
`a (1 - 1/rf)` otherwise. -/
theorem semi_minor_si_real (e : model.Ellipsoid ℝ) :
    semi_minor_si e = match model.Ellipsoid.semi_minor_axis e with
      | some m => m.si_value
      | none => if model.Ellipsoid.inverse_flattening' e = 0 then (model.Ellipsoid.semi_major_axis e).si_value
          else (model.Ellipsoid.semi_major_axis e).si_value * (1 - 1 / model.Ellipsoid.inverse_flattening' e) := by
  unfold semi_minor_si
  cases model.Ellipsoid.semi_minor_axis e with
  | some m => rfl
  | none =>
    simp only [num_eq]
    norm_num

/-- The pseudo area of a row of four numbers is `Δλ (sin φn - sin φs)`, and an east bound under the west one counts a whole
turn more. -/
theorem pseudo_area_real (s w n e : ℝ) : pseudo_area (.Real s) (.Real w) (.Real n) (.Real e)
    = ((if e < w then e + 360 else e) - w) * (Real.sin (n * DEGREE_SI) - Real.sin (s * DEGREE_SI)) := by
  unfold pseudo_area
  simp only [Cell.f64, Except.toOption, Option.getD_some]
  have e360 : (360.0 : ℝ) = 360 := by norm_num
  rw [e360]
  by_cases h : e < w
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; rfl

/-- An extent without a box has no area. -/
theorem extent_pseudo_area_none (d : model.ObjectDomain ℝ) (h : d.bounding_box = none) : extent_pseudo_area d = 0 := by
  simp [extent_pseudo_area, h]; norm_num

end ProjModel.Gen.iso19111.factory.M2
