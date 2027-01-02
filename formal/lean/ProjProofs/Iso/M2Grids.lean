import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.factory.s10
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: the operations kept or left out for their grids, and the names read from texts -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

section any
variable {α : Type} [Num α]

/-- What a filter by grids keeps: the operations in their order, none added, and each with all its grids available. -/
def Kept (c : CoordinateOperationContext α) (ops r : Array (model.CoordinateOperation α)) : Prop :=
  r.toList.Sublist ops.toList ∧ ∀ o ∈ r, ∃ g, model.CoordinateOperation.grids_needed o c.db c.grid_availability = .ok g
    ∧ g.all (fun grid => grid.info.available) = true

theorem kept_loop (c : CoordinateOperationContext α) (ops r : Array (model.CoordinateOperation α))
    (h : (do
      let mut kept : Array (model.CoordinateOperation α) := #[]
      for operation in ops do
        let grids ← model.CoordinateOperation.grids_needed operation c.db c.grid_availability
        if (grids.all (fun (grid : GridDescription) => grid.info.available)) = true then
          kept := kept.push operation
      return kept : Except model.FactoryError _) = .ok r) : Kept c ops r := by
  obtain ⟨s, hs, h⟩ := LotC.bind_eq_ok h
  cases h
  refine LotC.array_inv_e ops #[] r _ (fun k s => s.toList.Sublist (ops.toList.take k) ∧ ∀ o ∈ s, ∃ g,
      model.CoordinateOperation.grids_needed o c.db c.grid_availability = .ok g
        ∧ g.all (fun grid => grid.info.available) = true) (Kept c ops) ⟨by simp, by simp⟩ ?_ ?_ hs
  · rintro s ⟨a, b⟩
    exact ⟨a.trans (List.take_sublist _ _), b⟩
  · rintro i hi s t ⟨a, b⟩ ht
    obtain ⟨g, hg, ht⟩ := LotC.bind_eq_ok ht
    have e : ops.toList.take (i + 1) = ops.toList.take i ++ [ops[i]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
    split at ht
    · rename_i av
      cases ht
      refine ⟨by rw [e, Array.toList_push]; exact a.append (List.Sublist.refl _), ?_⟩
      intro o ho
      rcases Array.mem_push.mp ho with ho | rfl
      · exact b o ho
      · exact ⟨g, hg, av⟩
    · cases ht
      exact ⟨a.trans (by rw [e]; exact List.sublist_append_left _ _), b⟩

/-- `retain_available_grids` keeps the operations in their order, adds none, and keeps none that misses a grid. -/
theorem retain_available_grids_ok (c : CoordinateOperationContext α) (ops r : Array (model.CoordinateOperation α))
    (h : retain_available_grids c ops = .ok r) : Kept c ops r :=
  kept_loop c ops r h

/-- `without_missing_grids` does the same under the policies that discard, and changes nothing under the others. -/
theorem without_missing_grids_ok (c : CoordinateOperationContext α) (ops r : Array (model.CoordinateOperation α))
    (h : without_missing_grids ops c = .ok r) :
    (c.discards_missing_grids = true → Kept c ops r) ∧ (c.discards_missing_grids = false → r = ops) := by
  constructor
  · intro d
    refine kept_loop c ops r ?_
    unfold without_missing_grids at h
    simp only [d, not_true_eq_false, ite_false] at h
    exact h
  · intro d
    unfold without_missing_grids at h
    simp only [d] at h
    cases h; rfl

/-- `remove_synthetic_null_transforms` takes away the last operation at most, and never the only one. -/
theorem remove_synthetic_spec (ops : Array (model.CoordinateOperation α)) (f : Filtered α) :
    (remove_synthetic_null_transforms ops f = ops ∨ remove_synthetic_null_transforms ops f = ops.pop)
      ∧ (ops.size ≤ 1 ∨ f.contains_area_without_grid = false → remove_synthetic_null_transforms ops f = ops) := by
  unfold remove_synthetic_null_transforms
  dsimp only
  constructor
  · split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · intro h
    split_ifs with k
    · exfalso
      rcases h with h | h
      · have := k.1.2; simp only [Int.ofNat_eq_natCast] at this; omega
      · rw [h] at k; exact absurd k.1.1 (by simp)
    · rfl

/-- The name of an object: `unnamed` when there is none. -/
theorem object_name_none : object_name (α := α) none = ("unnamed", false) := by
  have : Rs.stripSuffix "unnamed" (Rs.pStr " (deprecated)") = none := by decide
  simp [object_name, this]

/-- A direction of the list of ISO 19162 is kept as it is, without a meridian. -/
theorem axis_direction_known :
    ∀ d ∈ ["north", "northEast", "east", "southEast", "south", "southWest", "west", "northWest", "up", "down", "geocentricX",
        "geocentricY", "geocentricZ", "clockwise", "counterClockwise", "towards", "awayFrom", "future", "past", "unspecified"],
      axis_direction (α := α) d = .ok (d, none) := by
  intro d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    (simp [axis_direction]; try rfl)

/-- No filter gives no SQL; the two filters on frames and ensembles do not look at the type. -/
theorem name_filter_sql_spec (p t : String) :
    name_filter_sql (α := α) p "" = ""
      ∧ (t ≠ "" → t ≠ "ensemble" → t ≠ "frame" → name_filter_sql (α := α) p t = "AND " ++ p ++ "type = '" ++ t ++ "' ") := by
  refine ⟨rfl, fun a b c => ?_⟩
  unfold name_filter_sql
  split <;> first | contradiction | rfl

theorem swap_two (a : Array (model.Axis α)) (h : a.size = 2) :
    Rs.slice (Rs.setIdx (Rs.setIdx a 0 (Rs.idx a 1)) 1 (Rs.idx a 0)) 0 2 = #[Rs.idx a 1, Rs.idx a 0] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [a, b], _ => rfl

/-- Two axes, east and north in either order, are swapped; with fewer than two axes there is no other order, and the
identification of the CRS stays. -/
theorem other_axis_order (c d : model.GeographicCRS α) (h : geographic_with_other_axis_order c = some d) :
    2 ≤ c.coordinate_system.axes.size ∧ d.identified = c.identified
      ∧ (c.coordinate_system.axes.size = 2 → d.coordinate_system.axes
          = #[Rs.idx c.coordinate_system.axes 1, Rs.idx c.coordinate_system.axes 0]) := by
  unfold geographic_with_other_axis_order at h
  dsimp only at h
  split at h
  · cases h
  rename_i s
  have s' : 2 ≤ c.coordinate_system.axes.size := by
    have : ¬ (Int.ofNat c.coordinate_system.axes.size < 2) := s
    simp only [Int.ofNat_eq_natCast] at this; omega
  split at h
  · cases h; exact ⟨s', rfl, swap_two _⟩
  · cases h; exact ⟨s', rfl, swap_two _⟩
  · cases (show (none : Option (model.GeographicCRS α)) = some d from h)

end any

/-- The pseudo area of a row is zero as soon as the south, the west or the north is not a number. -/
theorem pseudo_area_missing (s w n e : Cell ℝ) (h : (∃ x, s.f64 = .error x) ∨ (∃ x, w.f64 = .error x) ∨ ∃ x, n.f64 = .error x) :
    pseudo_area s w n e = 0 := by
  unfold pseudo_area
  rcases h with ⟨x, h⟩ | ⟨x, h⟩ | ⟨x, h⟩
  · rw [h]; norm_num
  · rw [h]; cases s.f64 <;> norm_num
  · rw [h]; cases s.f64 <;> cases w.f64 <;> norm_num

end ProjModel.Gen.iso19111.factory.M2
