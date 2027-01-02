import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s01
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.alternatives.s04
import ProjModel.Gen.iso19111.alternatives.s16

/-! # The set of alternative operations: its state, its log, its entry points -/

namespace ProjModel.M8Alternatives

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.alternatives

/-- `is_empty` is `len = 0`, and the length is never negative. -/
theorem m8_len (a : Alternatives α) : (a.is_empty = true ↔ a.len = 0) ∧ 0 ≤ a.len := by
  unfold Alternatives.is_empty Alternatives.len
  exact ⟨by simp, Int.natCast_nonneg _⟩

/-- A copy is equal to the original, with the current choice and the last failure. -/
theorem m8_clone (a : Alternatives α) : a.clone = a := rfl

/-- There is a current operation exactly when the stored index is not the reserved value, and it is that index. -/
theorem m8_current_index (a : Alternatives α) (i : ℤ) :
    a.current_index = some i ↔ a.current = i ∧ i ≠ 2 ^ 64 - 1 := by
  have e : a.current_index = if decide (a.current ≠ 2 ^ 64 - 1) = true then some a.current else none := rfl
  rw [e]
  by_cases h : a.current = 2 ^ 64 - 1
  · rw [ite_eq_right (by simp [h])]
    exact ⟨fun g => (by cases g), fun g => absurd (g.1.symm.trans h) g.2⟩
  · rw [ite_eq_left (by simpa using h), Option.some.injEq]
    exact ⟨fun g => ⟨g, fun k => h (g.trans k)⟩, fun g => g.1⟩

/-- A warning at creation goes at the end of the creation log; the operations and the current choice stay. -/
theorem m8_warned_at_creation (a : Alternatives α) (l : LogLine) :
    (a.warned_at_creation l).creation_log = a.creation_log.push l
      ∧ (a.warned_at_creation l).items = a.items ∧ (a.warned_at_creation l).current = a.current
      ∧ (a.warned_at_creation l).last_failure_value = a.last_failure_value ∧ (a.warned_at_creation l).policy' = a.policy' :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The saved state is the current choice and the last failure; a new set has neither. -/
theorem m8_save_state (a : Alternatives α) (i : Array (Item α)) (g : Option (Gen.network.GridContext α)) (p : BestPolicy)
    (s t : SourceAxes α) (f : FirstAxis) :
    a.save_state = ⟨a.current_index, a.last_failure⟩ ∧ (Alternatives.new i g p s t f).save_state = ⟨none, none⟩
      ∧ (Alternatives.new i g p s t f).creation_log = #[]
      ∧ (Alternatives.new i g p s t f).lat_or_northing_first = decide (f = .LatitudeOrNorthing) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The box is looked up in the axes of the side the point comes from: the source going forward, the target coming back. -/
theorem m8_box_point (a : Alternatives α) (c : Gen.engine.Coord α) :
    a.axes .Forward = a.source_axes ∧ a.axes .Inverse = a.target_axes
      ∧ (a.source_axes = .Plain → a.box_point c .Forward = some (c.x, c.y))
      ∧ (a.target_axes = .Plain → a.box_point c .Inverse = some (c.x, c.y)) := by
  refine ⟨rfl, rfl, fun h => ?_, fun h => ?_⟩
  · unfold Alternatives.box_point Alternatives.axes; simp only [h]
  · unfold Alternatives.box_point Alternatives.axes; simp only [h]

/-- With a geocentric side, a point that has no longitude and latitude has no place in the boxes. -/
theorem m8_box_point_geocentric (a : Alternatives α) (o : Gen.engine.Operation α) (c : Gen.engine.Coord α) (e : Gen.engine.TransformError)
    (h : a.source_axes = .Geocentric o) (g : o.forward c = .error e) : a.box_point c .Forward = none := by
  unfold Alternatives.box_point Alternatives.axes
  simp only [h, g]; rfl

/-- `transform_logged`, `forward_logged`, `forward` and `inverse` are the same computation as `transform`: same result,
same error, and the plain ones only drop the log. -/
theorem m8_transform_logged (a : Alternatives α) (c : Gen.engine.Coord α) (w : Gen.proj.Direction) (l : Array LogLine) :
    a.transform_logged c w l = a.transform c w l ∧ a.forward_logged c l = a.transform c .Forward l
      ∧ a.forward c = (a.transform c .Forward #[]).map Prod.fst ∧ a.inverse c = (a.transform c .Inverse #[]).map Prod.fst := by
  have k (w : Gen.proj.Direction) (l : Array LogLine) : a.transform_logged c w l = a.transform c w l := by
    unfold Alternatives.transform_logged
    simp only []
    cases a.transform c w l with
    | error e => rfl
    | ok p => rfl
  have f (l : Array LogLine) : a.forward_logged c l = a.transform c .Forward l := by
    unfold Alternatives.forward_logged
    simp only []
    cases a.transform c .Forward l with
    | error e => rfl
    | ok p => rfl
  refine ⟨k w l, f l, ?_, ?_⟩
  · unfold Alternatives.forward
    rw [f]
    cases a.transform c .Forward #[] with
    | error e => rfl
    | ok p => rfl
  · unfold Alternatives.inverse
    cases a.transform c .Inverse #[] with
    | error e => rfl
    | ok p => rfl

/-- The operation of an item is the one already built when there is one; without a definition there is none. -/
theorem m8_item_pipeline (i : Item α) (g : Option (Gen.network.GridContext α)) :
    (∀ o, i.operation = some o → i.pipeline g = o)
      ∧ (i.operation = none → i.definition = none → i.pipeline g = none) := by
  refine ⟨fun o h => ?_, fun h k => ?_⟩
  · unfold Item.pipeline; rw [h]; rfl
  · unfold Item.pipeline; rw [h, k]; rfl

/-- `apply` follows the direction. The two kinds of log lines carry the text as it is. -/
theorem m8_apply (o : Gen.engine.Operation α) (c : Gen.engine.Coord α) (t : String) :
    alternatives.apply o c .Forward = o.forward c ∧ alternatives.apply o c .Inverse = o.inverse c
      ∧ LogLine.debug (α := α) t = ⟨.Debug, t⟩ ∧ LogLine.error (α := α) t = ⟨.Error, t⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

end ProjModel.M8Alternatives
