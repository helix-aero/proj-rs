import ProjProofs.LemmasC
import ProjModel.Gen.proj_iso.s03
import ProjModel.Gen.proj_iso.s04

/-! # `proj_iso`: what a pair of CRS says of itself

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6IsoParts

open Gen.proj_iso

variable {α : Type} [Num α]

/-- A pair is either one operation or a list of candidates: only the first has a name and an operation of its own, only
the second counts its candidates and has a current one. -/
theorem m6_route (s : IsoPipeline α) :
    (IsoPipeline.is_alternatives s = false → IsoPipeline.single_operation s = some s.chosen ∧
      IsoPipeline.operation_name s = some (Gen.iso19111.model.CoordinateOperation.name (α := α) s.chosen) ∧ IsoPipeline.alternative_count s = 0 ∧
      IsoPipeline.current_item s = none ∧ IsoPipeline.description s = Gen.iso19111.model.CoordinateOperation.name (α := α) s.chosen) ∧
    (IsoPipeline.is_alternatives s = true → IsoPipeline.single_operation s = none ∧ IsoPipeline.operation_name s = none) := by
  unfold IsoPipeline.is_alternatives IsoPipeline.single_operation IsoPipeline.operation_name IsoPipeline.alternative_count IsoPipeline.description
    IsoPipeline.current_item
  cases s.route with
  | Single x => exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => nomatch h⟩
  | Alternatives a => exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

/-- A pair with several candidates, none used yet and none to report, has the text of a choice not made, with no error,
in both orders of the axes; and the name of its normalized form is not marked. -/
theorem m6_deferred (s : IsoPipeline α) (h : IsoPipeline.is_alternatives s = true) (h1 : IsoPipeline.current_item s = none) (h2 : s.reported = none) :
    IsoPipeline.description s = DEFERRED_TEXT (α := α) ∧ IsoPipeline.normalized_description s = DEFERRED_TEXT (α := α) ∧
      IsoPipeline.reported_definition s = .ok (DEFERRED_TEXT (α := α)) ∧ IsoPipeline.authority_definition s = .ok (DEFERRED_TEXT (α := α)) := by
  have d : IsoPipeline.description s = DEFERRED_TEXT (α := α) := by
    unfold IsoPipeline.description
    rw [h1, h2]
    unfold IsoPipeline.is_alternatives at h
    cases k : s.route with
    | Single x => rw [k] at h; cases h
    | Alternatives a => rfl
  have t : ∀ o, IsoPipeline.definition_text s o = .ok (DEFERRED_TEXT (α := α)) := by
    intro o; unfold IsoPipeline.definition_text; rw [h1, h2]; rfl
  refine ⟨d, ?_, t _, t _⟩
  unfold IsoPipeline.normalized_description
  dsimp only
  rw [d, ite_eq_right (fun c => c.2 rfl)]

/-- The two swaps of a pair tell if it is changed by a normalization, and the name of a pair that is not changed is kept. -/
theorem m6_axis_swaps (s : IsoPipeline α) :
    IsoPipeline.is_switched s = ((IsoPipeline.axis_swaps s).1 || (IsoPipeline.axis_swaps s).2) ∧
      (IsoPipeline.axis_swaps s = (false, false) → IsoPipeline.normalized_description s = IsoPipeline.description s) := by
  have k : IsoPipeline.is_switched s = ((IsoPipeline.axis_swaps s).1 || (IsoPipeline.axis_swaps s).2) := by
    unfold IsoPipeline.is_switched Gen.proj_iso.is_switched IsoPipeline.axis_swaps
    simp
  refine ⟨k, fun h => ?_⟩
  unfold IsoPipeline.normalized_description
  dsimp only
  rw [ite_eq_right (fun c => by have := c.1; rw [k, h] at this; cases this)]

/-- The order of the two sides does not matter to know if a pair is changed by a normalization. -/
theorem m6_is_switched_comm (a b : Side) : Gen.proj_iso.is_switched (α := α) a b = Gen.proj_iso.is_switched (α := α) b a := by
  unfold Gen.proj_iso.is_switched
  simp [Bool.or_comm]

/-- The answer is in degrees when the side it lands on is geographic, in both directions. -/
theorem m6_degree_output (s : IsoPipeline α) :
    IsoPipeline.degree_output s .Forward = s.target.geographic ∧ IsoPipeline.degree_output s .Inverse = s.source.geographic := ⟨rfl, rfl⟩

/-- A geographic CRS is a horizontal one; its side says it is geographic, and swaps exactly when its axes must be. -/
theorem m6_side_of (c : Gen.iso19111.model.Crs α) :
    (is_geographic c = true → is_horizontal c = true) ∧ (Side.of c).geographic = is_geographic c ∧
      ((Side.of c).lead = .LatOrNorthing ↔ Gen.iso19111.normalize.must_axis_order_be_switched (α := α) c = true) := by
  refine ⟨fun h => ?_, rfl, ?_⟩
  · unfold is_horizontal; rw [h]; rfl
  · unfold Side.of
    dsimp only
    by_cases h : Gen.iso19111.normalize.must_axis_order_be_switched (α := α) c = true
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun k => (nomatch k), fun k => absurd k h⟩

/-- A pair without operation is a point out of the grids; the error of a step is kept. -/
theorem m6_step_error (e : Gen.engine.TransformError) :
    step_error (α := α) (.Step e) = e ∧ step_error (α := α) .NoOperation = .OutsideGrid := ⟨rfl, rfl⟩

end ProjModel.M6IsoParts
