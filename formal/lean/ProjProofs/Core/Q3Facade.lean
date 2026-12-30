import ProjModel.Gen.proj_info.s16
import ProjModel.Gen.proj_iso.s03
import ProjModel.Gen.iso19111.coordinate_metadata.s05
import Mathlib.Tactic

/-! # The facts about a PROJ text and a pair of CRSs that the facade reads -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Q3Facade

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-- `type=crs` is never one of the tokens left, and each token left is a word of the text without its `+`. -/
theorem q3_bare_tokens (t x : String) (h : x ∈ Gen.proj_info.bare_tokens (α := α) t) :
    x ≠ "type=crs" ∧ ∃ w ∈ Rs.words t, x = (Rs.stripPrefix w (Rs.pChar '+')).getD w := by
  unfold Gen.proj_info.bare_tokens at h
  obtain ⟨h1, h2⟩ := Array.mem_filter.1 h
  obtain ⟨w, hw, e⟩ := Array.mem_map.1 h1
  exact ⟨of_decide_eq_true h2, w, hw, e.symm⟩

/-- `no_defs` counts only as a token of its own. -/
theorem q3_has_no_defs (l : Array String) : Gen.proj_info.has_no_defs (α := α) l = true ↔ "no_defs" ∈ l := by
  unfold Gen.proj_info.has_no_defs
  rw [Array.any_eq_true']
  constructor
  · rintro ⟨x, hx, e⟩
    exact of_decide_eq_true e ▸ hx
  · exact fun h => ⟨_, h, by simp⟩

/-- The shape of the Earth is given, and a step kept in its pipeline, exactly when one token has one of these keys. -/
theorem q3_has_shape (l : Array String) :
    (Gen.proj_info.has_shape (α := α) l = true ↔
      ∃ x ∈ l, (Rs.getO (Rs.split x (Rs.pChar '=')) 0).getD x ∈ ["ellps", "datum", "a", "b", "R", "rf"]) ∧
    (Gen.proj_info.keeps_pipeline (α := α) l = true ↔
      ∃ x ∈ l, (Rs.getO (Rs.split x (Rs.pChar '=')) 0).getD x ∈ ["inv", "omit_inv", "omit_fwd"]) := by
  constructor
  · unfold Gen.proj_info.has_shape
    rw [Array.any_eq_true']
    refine exists_congr fun x => and_congr_right fun _ => ?_
    dsimp only
    generalize (Rs.getO (Rs.split x (Rs.pChar '=')) 0).getD x = k
    split <;> simp_all
  · unfold Gen.proj_info.keeps_pipeline
    rw [Array.any_eq_true']
    refine exists_congr fun x => and_congr_right fun _ => ?_
    dsimp only
    generalize (Rs.getO (Rs.split x (Rs.pChar '=')) 0).getD x = k
    split <;> simp_all

/-- An area of use is given only with its four bounds, those of the first usage of the CRS; a text that is no CRS is refused as one of unknown area. -/
theorem q3_crs_area_of_use (t : String) (a : Option (Gen.proj.Area α)) (n : Option String) (h : Gen.proj_info.crs_area_of_use t = .ok (a, n)) :
    ∃ db c, factory.DatabaseContext.create (α := α) = .ok db ∧ json.create_from_user_input t db = .ok c ∧
      ((Rs.getO c.domains 0 = none ∧ a = none ∧ n = none) ∨
        ∃ u, Rs.getO c.domains 0 = some u ∧ n = u.description ∧
          ∀ r, a = some r → ∃ w s e o, u.west_bound_longitude = some w ∧ u.south_bound_latitude = some s ∧ u.east_bound_longitude = some e ∧
            u.north_bound_latitude = some o ∧ r = Gen.proj.Area.new w s e o) := by
  unfold Gen.proj_info.crs_area_of_use at h
  cases h1 : factory.DatabaseContext.create (α := α) with
  | error e => rw [h1] at h; cases h
  | ok db =>
    rw [h1] at h
    simp only [Except.mapError, bind, Except.bind] at h
    cases h2 : json.create_from_user_input t db with
    | error e => rw [h2] at h; cases h
    | ok c =>
      rw [h2] at h
      refine ⟨db, c, rfl, h2, ?_⟩
      dsimp only at h
      cases h3 : Rs.getO c.domains 0 with
      | none => rw [h3] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
      | some u =>
        rw [h3] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨h4, h5⟩ := h
        refine .inr ⟨u, rfl, ?_, ?_⟩
        · rw [← h5]; exact Option.map_id'
        · rintro r rfl
          split at h4
          · next w s e o k =>
            simp only [Prod.mk.injEq] at k
            cases h4
            exact ⟨w, s, e, o, k.1, k.2.1, k.2.2.1, k.2.2.2, rfl⟩
          · cases h4

/-- Only an engineering CRS with a Cartesian system has engineering axes, and a CRS that has some is horizontal. -/
theorem q3_engineering_axes (c : model.Crs α) (a : Array (model.Axis α)) (h : Gen.proj_iso.engineering_axes c = some a) :
    (∃ e s, c = .Engineering e ∧ e.coordinate_system' = .Cartesian s ∧ a = s.axes') ∧ Gen.proj_iso.is_horizontal c = true := by
  refine ⟨?_, ?_⟩
  · unfold Gen.proj_iso.engineering_axes at h
    split at h
    · next e =>
      split at h
      · next s k => cases h; exact ⟨e, s, rfl, k, rfl⟩
      · cases h
    · cases h
  · unfold Gen.proj_iso.is_horizontal
    rw [h]
    simp

/-- The axes are swapped for a map only when the CRS has a horizontal part and the order of that part is to be swapped. -/
theorem q3_swaps_for_visualization (c : model.Crs α) :
    Gen.proj_iso.swaps_for_visualization c = true ↔
      ∃ p, Gen.proj_iso.horizontal_part c = some p ∧ Gen.proj_iso.is_horizontal p = true ∧ normalize.must_axis_order_be_switched p = true := by
  unfold Gen.proj_iso.swaps_for_visualization
  cases h : Gen.proj_iso.horizontal_part c with
  | none => simp
  | some p => by_cases k : Gen.proj_iso.is_horizontal p = true <;> simp [Option.filter, k]

/-- The steps are read one by one only for a concatenated operation that is not one PROJ text. -/
theorem q3_is_step_list (o : model.CoordinateOperation α) :
    Gen.proj_iso.is_step_list o = true ↔ ∃ l, o = .Concatenated l ∧ l.is_proj_based ≠ true := by
  unfold Gen.proj_iso.is_step_list
  cases o with
  | Concatenated l => by_cases k : l.is_proj_based = true <;> simp [k]
  | _ => simp

/-- A CRS that needs an epoch is refused when none is given; the others are kept as they are, without one. -/
theorem q3_without_epoch (c : model.Crs α) (m : coordinate_metadata.CoordinateMetadata α) :
    coordinate_metadata.CoordinateMetadata.create_without_epoch c = .ok m ↔
      c.is_dynamic_with crs_ops.Wgs84Dynamic.Static ≠ true ∧ m = { crs := c, epoch := none } := by
  unfold coordinate_metadata.CoordinateMetadata.create_without_epoch
  by_cases h : c.is_dynamic_with crs_ops.Wgs84Dynamic.Static = true
  · rw [ite_eq_left h]
    exact ⟨fun k => (by cases k), fun k => absurd h k.1⟩
  · rw [ite_eq_right h]
    exact ⟨fun k => ⟨h, by cases k; rfl⟩, fun k => by rw [k.2]; rfl⟩

end ProjModel.Q3Facade
