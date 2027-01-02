import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.normalize.s00
import ProjModel.Gen.iso19111.normalize.s01
import ProjModel.Gen.iso19111.normalize.s02
import ProjModel.Gen.iso19111.normalize.s03
import ProjModel.Gen.iso19111.normalize.s04
import ProjModel.Gen.iso19111.normalize.s12

/-! # Normalization for visualization: what the added steps are -/

namespace ProjModel.M8Normalize

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.normalize

/-- When neither end has its axes to swap, the operation is given back as it is. -/
theorem m8_normalize_unchanged (o : CoordinateOperation α) (s t : Crs α) (h : operation_crs_pair o = some (s, t))
    (k : ends_to_switch s t = (false, false)) : normalize_for_visualization o = some o := by
  unfold normalize_for_visualization
  rw [h]
  simp only [Option.bind_eq_bind, Option.bind_some, k]
  rfl

/-- An operation without its two CRS cannot be normalized. -/
theorem m8_normalize_no_crs (o : CoordinateOperation α) (h : operation_crs_pair o = none) :
    normalize_for_visualization o = none := by
  unfold normalize_for_visualization; rw [h]; rfl

/-- The two CRS of a conversion or of a transformation: both, or nothing. -/
theorem m8_operation_crs_pair (c : Conversion α) (t : Transformation α) (a b : Crs α) :
    (operation_crs_pair (.Conversion c) = some (a, b) ↔ c.source = some a ∧ c.target = some b)
      ∧ (operation_crs_pair (.Transformation t) = some (a, b) ↔ t.source = some a ∧ t.target = some b) := by
  have key (x y : Option (Crs α)) : (do let p ← x; let q ← y; some (p, q) : Option (Crs α × Crs α)) = some (a, b)
      ↔ x = some a ∧ y = some b := by
    cases x <;> cases y <;> simp
  constructor
  · have e : operation_crs_pair (.Conversion c) = (do let p ← c.source; let q ← c.target; some (p, q)) := rfl
    rw [e, key]
  · have e : operation_crs_pair (.Transformation t) = (do let p ← t.source; let q ← t.target; some (p, q)) := rfl
    rw [e, key]

/-- The axes to swap are those of the CRS itself, of its first component for a compound CRS; a vertical CRS and a bound CRS
have none. -/
theorem m8_must_switch (g : GeographicCRS α) (p : ProjectedCRS α) (v : VerticalCRS α) (b : BoundCRS α) :
    must_axis_order_be_switched (.Geographic g) = axes_are_switched g.coordinate_system.axes
      ∧ must_axis_order_be_switched (.Geodetic (.Geographic g)) = axes_are_switched g.coordinate_system.axes
      ∧ must_axis_order_be_switched (.Projected p) = axes_are_switched p.coordinate_system.axes
      ∧ must_axis_order_be_switched (.Vertical v) = false ∧ must_axis_order_be_switched (.Bound b) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The added step is the EPSG conversion 15498, without parameters, between the two CRS given, never reversed. -/
theorem m8_reversal_step (s t : Crs α) (r : ConcatenatedStep α) (h : reversal_step s t = some r) :
    r.reverse = false ∧ ∃ c, r.operation = .Conversion c ∧ c.source = some s ∧ c.target = some t ∧ c.parameters = #[]
      ∧ c.identified.name = "axis order change (2D)" ∧ c.inverted = false
      ∧ c.identified.identifiers.map (fun i => (i.code_space, i.code)) = #[("EPSG", "15498")] := by
  unfold reversal_step at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, -, h⟩ := h
  cases h
  exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, (by simp [Identified.with_id, Identified.named, Identifier.new, AXIS_ORDER_CHANGE_2D])⟩

/-- The normalized operation: the steps and the ends given, the name with its suffix, the same accuracy, remarks and domains,
and identifiers that say `DERIVED_FROM`. -/
theorem m8_concatenated_of (o : CoordinateOperation α) (l : Array (ConcatenatedStep α)) (s t : Crs α) :
    (concatenated_of o l s t).steps = l ∧ (concatenated_of o l s t).source = some s ∧ (concatenated_of o l s t).target = some t
      ∧ (concatenated_of o l s t).identified.name = o.name ++ NORMALIZED_SUFFIX (α := α)
      ∧ (concatenated_of o l s t).accuracy = o.accuracy ∧ (concatenated_of o l s t).identified.remarks = remarks_of o
      ∧ (concatenated_of o l s t).identified.domains = o.domains
      ∧ (concatenated_of o l s t).identified.identifiers
          = o.identifiers.map (fun i => Identifier.new (α := α) ("DERIVED_FROM(" ++ i.code_space ++ ")") i.code) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem swap_swap {β : Type} [Inhabited β] (a : Array β) :
    Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx a 0 (Rs.idx a 1)) 1 (Rs.idx a 0)) 0
      (Rs.idx (Rs.setIdx (Rs.setIdx a 0 (Rs.idx a 1)) 1 (Rs.idx a 0)) 1)) 1
      (Rs.idx (Rs.setIdx (Rs.setIdx a 0 (Rs.idx a 1)) 1 (Rs.idx a 0)) 0) = if 2 ≤ a.size then a
        else Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx a 0 (Rs.idx a 1)) 1 (Rs.idx a 0)) 0
      (Rs.idx (Rs.setIdx (Rs.setIdx a 0 (Rs.idx a 1)) 1 (Rs.idx a 0)) 1)) 1
      (Rs.idx (Rs.setIdx (Rs.setIdx a 0 (Rs.idx a 1)) 1 (Rs.idx a 0)) 0) := by
  split
  · rename_i h
    obtain ⟨l⟩ := a
    match l, h with
    | x :: y :: t, _ => simp [Rs.setIdx, Rs.idx]
  · rfl

/-- `reversed_projected`: the first two axes change places; the base CRS and the projection stay; twice, the axes are back. -/
theorem m8_reversed_projected (p : ProjectedCRS α) (h : 2 ≤ p.coordinate_system.axes.size) :
    (reversed_projected p).base = p.base ∧ (reversed_projected p).conversion = p.conversion
      ∧ (reversed_projected p).coordinate_system.axes
          = Rs.setIdx (Rs.setIdx p.coordinate_system.axes 0 (Rs.idx p.coordinate_system.axes 1)) 1 (Rs.idx p.coordinate_system.axes 0)
      ∧ (reversed_projected (reversed_projected p)).coordinate_system.axes = p.coordinate_system.axes := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact (swap_swap p.coordinate_system.axes).trans (ite_eq_left h)

/-- `reversed_derived_projected` does the same to a Cartesian system, and leaves the axes of any other system. -/
theorem m8_reversed_derived_projected (d : DerivedProjectedCRS α) :
    (reversed_derived_projected d).base = d.base
      ∧ (∀ c, d.coordinate_system = .Cartesian c → (reversed_derived_projected d).coordinate_system = .Cartesian (reverse_cartesian c))
      ∧ ((∀ c, d.coordinate_system ≠ .Cartesian c) → (reversed_derived_projected d).coordinate_system = d.coordinate_system) := by
  obtain ⟨i, b, v, s⟩ := d
  cases s with
  | Cartesian c => exact ⟨rfl, fun e h => (by cases h; rfl), fun h => absurd rfl (h c)⟩
  | _ => exact ⟨rfl, fun e h => (by cases h), fun _ => rfl⟩

end ProjModel.M8Normalize
