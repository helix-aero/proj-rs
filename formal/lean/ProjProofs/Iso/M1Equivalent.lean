import ProjProofs.Iso.RcEquivSelf
import ProjProofs.Iso.SameOrder
import ProjModel.Gen.iso19111.model.s10

/-! # `iso19111::model`: the methods `is_equivalent_to`, one against the other -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.model

open LotC Gen.iso19111.equiv

/-- Without a criterion, every object is compared by the strict one. -/
theorem m1_default_is_strict (e e' : Ellipsoid ℝ) (m m' : PrimeMeridian ℝ) (f f' : GeodeticReferenceFrame ℝ) (v v' : VerticalReferenceFrame ℝ)
    (g g' : GeographicCRS ℝ) (c c' : GeodeticCRS ℝ) :
    e.is_equivalent_to e' = e.is_equivalent_to_with e' .Strict ∧ m.is_equivalent_to m' = m.is_equivalent_to_with m' .Strict ∧
    f.is_equivalent_to f' = f.is_equivalent_to_with f' .Strict ∧ v.is_equivalent_to v' = v.is_equivalent_to_with v' .Strict ∧
    g.is_equivalent_to g' = g.is_equivalent_to_with g' .Strict ∧ c.is_equivalent_to c' = c.is_equivalent_to_with c' .Strict :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Against a datum of unknown kind, a frame is equivalent only to one of its own kind, and as it is to that one. -/
theorem m1_geodetic_frame_to_datum (f : GeodeticReferenceFrame ℝ) (d : Datum ℝ) :
    f.is_equivalent_to_datum d = true ↔ ∃ g, d = .Geodetic g ∧ f.is_equivalent_to g = true := by
  cases d <;> simp [GeodeticReferenceFrame.is_equivalent_to_datum, GeodeticReferenceFrame.is_equivalent_to]

theorem m1_vertical_frame_to_datum (f : VerticalReferenceFrame ℝ) (d : Datum ℝ) :
    f.is_equivalent_to_datum d = true ↔ ∃ g, d = .Vertical g ∧ f.is_equivalent_to g = true := by
  cases d <;> simp [VerticalReferenceFrame.is_equivalent_to_datum, VerticalReferenceFrame.is_equivalent_to, VerticalReferenceFrame.is_equivalent_to_with]

theorem m1_engineering_to_datum (f : EngineeringDatum ℝ) (d : Datum ℝ) :
    f.is_equivalent_to_datum d = true ↔ ∃ g, d = .Engineering g ∧ f.is_equivalent_to g = true := by
  cases d <;> simp [EngineeringDatum.is_equivalent_to_datum]

/-- `Datum::is_equivalent_to` says the same as the method of the frame it holds. -/
theorem m1_datum_to_datum (f : GeodeticReferenceFrame ℝ) (v : VerticalReferenceFrame ℝ) (e : EngineeringDatum ℝ) (d : Datum ℝ) :
    (Datum.Geodetic f).is_equivalent_to d = f.is_equivalent_to_datum d ∧ (Datum.Vertical v).is_equivalent_to d = v.is_equivalent_to_datum d ∧
      (Datum.Engineering e).is_equivalent_to d = e.is_equivalent_to_datum d := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.eq_iff_iff]
  · rw [m1_geodetic_frame_to_datum]
    cases d <;> simp [Datum.is_equivalent_to, datum_equivalent, GeodeticReferenceFrame.is_equivalent_to]
  · rw [m1_vertical_frame_to_datum]
    cases d <;> simp [Datum.is_equivalent_to, datum_equivalent, VerticalReferenceFrame.is_equivalent_to, VerticalReferenceFrame.is_equivalent_to_with]
  · rw [m1_engineering_to_datum]
    cases d <;> simp [Datum.is_equivalent_to, datum_equivalent, EngineeringDatum.is_equivalent_to]

/-- An engineering datum is compared by name, without the case. -/
theorem m1_engineering_name (a b : EngineeringDatum ℝ) : a.is_equivalent_to b = true ↔ Rs.lower a.name = Rs.lower b.name :=
  m1_same_name_iff' _ _
where
  m1_same_name_iff' (a b : String) : same_name (α := ℝ) a b = true ↔ Rs.lower a = Rs.lower b := by simp [same_name, Rs.eqIgnoreCase]

/-- Geodetic systems of two kinds are never equivalent, in any criterion. -/
theorem m1_geodetic_kinds (l r : GeodeticCRS ℝ) (c : Equivalence) (h : l.is_equivalent_to_with r c = true) : l.ctorIdx = r.ctorIdx := by
  cases l <;> cases r <;> first | rfl | cases h

/-- Nothing is equivalent to a system that is absent. -/
theorem m1_geographic_option (l : GeographicCRS ℝ) (o : Option (GeographicCRS ℝ)) (c : Equivalence) :
    l.is_equivalent_to_geographic o c = true ↔ ∃ r, o = some r ∧ l.is_equivalent_to_with r c = true := by
  unfold GeographicCRS.is_equivalent_to_geographic
  cases o <;> simp

/-- Coordinate systems of two kinds are never equivalent, and those that are have as many axes. -/
theorem m1_coordinate_system (l r : CoordinateSystem ℝ) (h : l.is_equivalent_to r = true) :
    l.ctorIdx = r.ctorIdx ∧ l.axes.size = r.axes.size := by
  unfold CoordinateSystem.is_equivalent_to coordinate_system_equivalent cs_axes_match_refs at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Int.ofNat.inj h.1, Int.ofNat.inj h.2.1⟩

theorem m1_coordinate_system_comm (l r : CoordinateSystem ℝ) : l.is_equivalent_to r = r.is_equivalent_to l ∧ l.is_equivalent_to l = true :=
  ⟨coordinate_system_equivalent_comm l r, coordinate_system_equivalent_refl l⟩

/-- Two projected systems that carry a PROJ.4 extension are compared by it alone, out of the strict criterion. -/
theorem m1_projected_extension (l r : ProjectedCRS ℝ) (c : Equivalence) (hc : c ≠ .Strict) (a b : String)
    (hl : l.identified.extension_proj4 = some a) (hr : r.identified.extension_proj4 = some b) :
    l.is_equivalent_to_with r c = proj_extensions_equivalent (α := ℝ) a b := by
  unfold ProjectedCRS.is_equivalent_to_with
  simp only [id_run, id_pure, id_bind, hl, hr, ne_eq, hc, not_false_eq_true, if_true]

/-- Without that, equivalent projected systems have equivalent conversions and axes. -/
theorem m1_projected_parts (l r : ProjectedCRS ℝ) (c : Equivalence)
    (hx : c = .Strict ∨ l.identified.extension_proj4 = none ∨ r.identified.extension_proj4 = none) (h : l.is_equivalent_to_with r c = true) :
    projected_conversion_equivalent l r c = true ∧ cs_axes_match_for l.coordinate_system.axes r.coordinate_system.axes c = true := by
  unfold ProjectedCRS.is_equivalent_to_with at h
  simp only [id_run, id_pure, id_bind] at h
  by_cases hc : c = .Strict
  · simp only [hc, ne_eq, not_true, if_false, Bool.and_eq_true] at h
    exact hc ▸ ⟨h.1.2, h.2⟩
  · simp only [hc, false_or] at hx
    simp only [hc, ne_eq, not_false_eq_true, if_true] at h
    rcases hx with e | e <;> simp only [e] at h
    · simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩
    · cases q : l.identified.extension_proj4 <;> simp only [q, Bool.and_eq_true] at h <;> exact ⟨h.1.2, h.2⟩

/-- Out of the strict criterion, a vertical system is compared by its name, its datum and the direction and unit of its axis. -/
theorem m1_vertical_loose (l r : VerticalCRS ℝ) (c : Equivalence) (hc : c ≠ .Strict) : l.is_equivalent_to_with r c = true ↔
    equivalent_name (α := ℝ) l.name r.name = true ∧ vertical_anchor l r = true ∧
      axes_direction_and_unit (.Vertical l.coordinate_system) (.Vertical r.coordinate_system) = true := by
  unfold VerticalCRS.is_equivalent_to_with
  simp only [id_run, id_pure, hc, if_false, Bool.and_eq_true, and_assoc]
  rfl

/-- Compound systems that are equivalent have as many components, in every criterion but the strict one, where the name counts too. -/
theorem m1_compound_size (l r : CompoundCRS ℝ) (c : Equivalence) (hc : c ≠ .Strict) (h : l.is_equivalent_to_with r c = true) :
    l.components.size = r.components.size := by
  unfold CompoundCRS.is_equivalent_to_with CompoundCRS.is_equivalent_to_with.once at h
  simp only [id_run, id_pure, hc, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Int.ofNat.inj h.1

/-- The system made three-dimensional has the first one as its 2D part, when that one has two axes and a datum. -/
theorem m1_2d_part (g : GeographicCRS ℝ) (f : GeodeticReferenceFrame ℝ) (h : g.coordinate_system.axes.size = 2)
    (hd : g.datum = some f) (hs : (f.deformation_model'.getD "").toList.length < 400000) : g.is_2d_part_of_3d g.promote_to_3d = true := by
  have self (a : Axis ℝ) : axis_direction_unit a a = true := by
    unfold axis_direction_unit
    cases meridian_value a <;> simp
  let up : Axis ℝ := Axis.new "Ellipsoidal height" "h" "up" UnitOfMeasure.metre
  have e : g.promote_to_3d = { g with coordinate_system := { g.coordinate_system with axes := g.coordinate_system.axes.push up } } := by
    unfold GeographicCRS.promote_to_3d
    simp [h, up]
  have i (k : ℤ) (h0 : 0 ≤ k) (h2 : k < 2) (a : Axis ℝ) : Rs.idx (g.coordinate_system.axes.push a) k = Rs.idx g.coordinate_system.axes k := by
    rw [idx_eq _ _ (by simp; omega), idx_eq _ _ (by omega), Array.getElem_push_lt]
  have d : datum_frame g = some f := by simp [datum_frame, GeographicCRS.datum', hd, frame_of]
  have d' : datum_frame g.promote_to_3d = some f := by rw [e]; simp [datum_frame, GeographicCRS.datum', hd, frame_of]
  unfold GeographicCRS.is_2d_part_of_3d
  simp only [id_run, id_pure, d, d']
  rw [e]
  rw [if_neg (by simp [EllipsoidalCS.axes', GeographicCRS.coordinate_system', h])]
  simp only [EllipsoidalCS.axes', GeographicCRS.coordinate_system', i 0 (by norm_num) (by norm_num), i 1 (by norm_num) (by norm_num), self]
  exact Same.frame_strict_refl f hs

/-- A system is no 2D part of itself. -/
theorem m1_2d_part_irrefl (g : GeographicCRS ℝ) : g.is_2d_part_of_3d g = false := by
  unfold GeographicCRS.is_2d_part_of_3d
  simp only [id_run, id_pure]
  rw [if_pos]
  simp only [Int.ofNat_eq_natCast]
  omega

end ProjModel.Gen.iso19111.model
