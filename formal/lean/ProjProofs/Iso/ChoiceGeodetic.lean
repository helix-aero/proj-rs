import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.geodetic_ops.s04

/-! # `iso19111::geodetic_ops`: a ballpark operation claims no accuracy and says so in its name -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.geodetic_ops

open LotC

variable {α : Type} [Num α]

theorem named_from (name : String) (d : String) :
    (Gen.iso19111.buildop.identified_from (α := α) (Gen.iso19111.buildop.OpProps.new (α := α) |>.name' (α := α) name) d).name
      = name := by
  unfold Gen.iso19111.buildop.identified_from Gen.iso19111.buildop.OpProps.name' Gen.iso19111.buildop.OpProps.new
  simp only [id_run, id_pure, Option.getD_some]
  split <;> first
    | rfl
    | (simp only [Gen.iso19111.model.Identified.with_id, id_run, id_pure, id_bind]; split_ifs <;> rfl)

theorem from_code_spec (name : String) (s t : Gen.iso19111.model.Crs α) (code : ℤ)
    (v : Array (Gen.iso19111.model.ParameterValue α)) (d : Gen.iso19111.model.ObjectDomain α)
    (op : Gen.iso19111.model.Transformation α)
    (h : Gen.iso19111.model.Transformation.create_from_code
      ((Gen.iso19111.buildop.OpProps.new (α := α)).name' (α := α) name) s t code v d = .ok op) :
    op.identified.name = name ∧ op.accuracy = none ∧ op.ballpark = false := by
  unfold Gen.iso19111.model.Transformation.create_from_code at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨a, b⟩, _, h⟩ := bind_eq_ok h
  cases h
  exact ⟨named_from name m.wkt2_name, rfl, rfl⟩

/-- The offset between two geographic CRSs is given an accuracy, 0, only when they are on the same datum; otherwise it
has none, and its name starts with that of a ballpark offset. -/
theorem geographic_offset_spec (s t : Gen.iso19111.model.Crs α) (rule : BallparkRule)
    (op : Gen.iso19111.model.Transformation α) (h : geographic_offset s t rule = .ok op) :
    op.accuracy = (if rule.same_datum (α := α) = true then some (0.0 : α) else none) ∧
      op.identified.name = build_op_name (α := α) (if rule.same_datum (α := α) = true then NULL_GEOGRAPHIC_OFFSET (α := α)
        else BALLPARK_GEOGRAPHIC_OFFSET (α := α)) s t := by
  unfold geographic_offset at h
  dsimp only at h
  generalize (if (decide (geographic_axes (α := α) s = some 3) || decide (geographic_axes (α := α) t = some 3)) = true
    then _ else _ : ℤ × Array (Gen.iso19111.model.ParameterValue α)) = cv at h
  obtain ⟨code, values⟩ := cv
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨n, a, _⟩ := from_code_spec _ _ _ _ _ _ _ ho
  by_cases c : rule.same_datum (α := α) = true
  · simp only [c, if_true] at h n ⊢
    cases h
    exact ⟨rfl, n⟩
  · simp only [c, if_false, Bool.false_eq_true] at h n ⊢
    cases h
    exact ⟨a, n⟩

/-- The same for the translation between geocentric coordinates. -/
theorem geocentric_translation_spec (s t : Gen.iso19111.model.Crs α) (rule : BallparkRule)
    (op : Gen.iso19111.model.Transformation α) (h : geocentric_translation s t rule = .ok op) :
    op.accuracy = (if rule.same_datum (α := α) = true then some (0.0 : α) else none) ∧
      op.identified.name = (if rule.same_datum (α := α) = true then NULL_GEOCENTRIC_TRANSLATION (α := α)
        else BALLPARK_GEOCENTRIC_TRANSLATION (α := α)) ++ " from " ++ s.name ++ " to " ++ t.name := by
  unfold geocentric_translation at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨n, a, _⟩ := from_code_spec _ _ _ _ _ _ _ ho
  by_cases c : rule.same_datum (α := α) = true
  · simp only [c, if_true] at h n ⊢
    cases h
    exact ⟨rfl, n⟩
  · simp only [c, if_false, Bool.false_eq_true] at h n ⊢
    cases h
    exact ⟨a, n⟩

end ProjModel.Gen.iso19111.geodetic_ops
