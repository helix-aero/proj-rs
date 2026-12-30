import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.geodetic_ops.s03
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s03
import ProjModel.Gen.iso19111.compound.s03

/-! # Axis order, prime meridian and area as the choice reads them -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.compound

open LotC

/-- The two horizontal orders are reversed whichever CRS is taken first. -/
theorem horizontal_axes_reversed_symm (a b : Gen.iso19111.model.GeographicCRS ℝ) :
    horizontal_axes_reversed a b = horizontal_axes_reversed b a := by
  unfold horizontal_axes_reversed
  dsimp only
  generalize Option.map (fun axis : Gen.iso19111.model.Axis ℝ => Rs.lower axis.direction')
    (Rs.getO a.coordinate_system'.axes' 0) = x
  generalize Option.map (fun axis : Gen.iso19111.model.Axis ℝ => Rs.lower axis.direction')
    (Rs.getO b.coordinate_system'.axes' 0) = y
  rcases x with _ | x <;> rcases y with _ | y <;> try rfl
  simp only [id_run, id_pure]
  rw [Bool.and_comm (decide (x = "north") || decide (x = "south")),
    Bool.and_comm (decide (x = "east") || decide (x = "west")), Bool.or_comm]

end ProjModel.Gen.iso19111.compound

namespace ProjModel.Gen.iso19111.geodetic_ops

open LotC

/-- With both prime meridians written in the same unit, the rotation is the source longitude less the target one, in
that unit; without a datum on a side there is none. -/
theorem prime_meridian_offset_same_unit (s t : Gen.iso19111.model.Crs ℝ) (f g : Gen.iso19111.model.GeodeticReferenceFrame ℝ)
    (hf : Gen.iso19111.equiv.geodetic_frame s = some f) (hg : Gen.iso19111.equiv.geodetic_frame t = some g)
    (l r : Gen.iso19111.model.Measure ℝ) (hl : f.prime_meridian'.longitude' = l) (hr : g.prime_meridian'.longitude' = r)
    (hn : l.unit'.name' = r.unit'.name') (hc : l.unit'.conversion_to_si = r.unit'.conversion_to_si) :
    prime_meridian_offset s t = some ⟨l.value' - r.value', l.unit'⟩ := by
  have e : ∀ x y : ℝ, Num.eq x y ↔ x = y := fun _ _ => Iff.rfl
  unfold prime_meridian_offset
  simp only [hf, hg, hl, hr, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos ⟨hn, (e _ _).mpr hc⟩]

/-- A side without a geodetic datum gives no rotation. -/
theorem prime_meridian_offset_no_frame (s t : Gen.iso19111.model.Crs ℝ)
    (h : Gen.iso19111.equiv.geodetic_frame s = none ∨ Gen.iso19111.equiv.geodetic_frame t = none) :
    prime_meridian_offset s t = none := by
  unfold prime_meridian_offset
  rcases h with h | h
  · simp [h]
  · cases e : Gen.iso19111.equiv.geodetic_frame s <;> simp [h]

end ProjModel.Gen.iso19111.geodetic_ops

namespace ProjModel.Gen.iso19111.select

open LotC

/-- The area the sort compares: nothing for an operation without a box, and with an area of interest the area of the
part of the box inside it, whatever the extents of the CRSs. -/
theorem pseudo_area_of_spec (ext : Gen.iso19111.factory.SortExtents ℝ) :
    pseudo_area_of none ext = 0.0 ∧
    ∀ op area, ext.area.bind Gen.iso19111.model.ObjectDomain.bounding_box = some area →
      pseudo_area_of (some op) ext =
        (((op.extent_intersection area).map Gen.iso19111.model.BoundingBox.pseudo_area).getD 0.0) := by
  constructor
  · rfl
  · intro op area h
    obtain ⟨d, k, b⟩ := Option.bind_eq_some_iff.1 h
    unfold pseudo_area_of
    simp only [k, b, id_run, id_pure, id_bind, bind, Option.bind_some, Option.isSome_some, Bool.true_or, ite_true]

/-- Only geographic and projected CRSs can lead with latitude or northing, read from the first axis. -/
theorem lat_or_northing_first_spec (c : Gen.iso19111.model.Crs ℝ) (h : lat_or_northing_first c = true) :
    ∃ a : Gen.iso19111.model.Axis ℝ, (a.direction = "north" ∨ a.direction = "south") ∧
      ((∃ g, c = .Geographic g ∧ Rs.getO g.coordinate_system'.axes' 0 = some a) ∨
        (∃ p, c = .Projected p ∧ Rs.getO p.coordinate_system'.axes' 0 = some a)) := by
  unfold lat_or_northing_first at h
  cases c with
  | Geographic g =>
    simp only [id_run, id_pure, id_bind] at h
    cases e : Rs.getO g.coordinate_system'.axes' 0 with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e] at h
      refine ⟨a, ?_, Or.inl ⟨g, rfl, e⟩⟩
      simp only [Option.map_some, Option.getD_some] at h
      split at h <;> simp_all
  | Projected p =>
    simp only [id_run, id_pure, id_bind] at h
    cases e : Rs.getO p.coordinate_system'.axes' 0 with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e] at h
      refine ⟨a, ?_, Or.inr ⟨p, rfl, e⟩⟩
      simp only [Option.map_some, Option.getD_some] at h
      split at h <;> simp_all
  | _ => cases h

end ProjModel.Gen.iso19111.select
