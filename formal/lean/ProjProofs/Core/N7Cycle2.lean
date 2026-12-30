import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `nkg` and the base of `interrupted`: which definitions are taken -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Gen

open LotC

/-- An NKG code gives a step exactly when it is not empty, the base holds it with all that it needs, and its chain can be built: an operation
that is absent, that needs a grid or that is not supported is an error, never another operation. For any depth of calls. -/
theorem n7_from_code (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (code : String) (step : engine.Step ℝ) :
    engine.nkg.from_code.once rec' code = .ok step ↔
      code ≠ "" ∧ ∃ links, engine.nkg.load (α := ℝ) code = .ok (.Ready links) ∧ (rec' ()).part0.engine_nkg_chain_from links = .ok step := by
  unfold engine.nkg.from_code.once
  simp only [except_throw]
  by_cases c : code = ""
  · subst c
    constructor
    · intro h; cases h
    · intro h; exact absurd rfl h.1
  · rw [if_neg (by simpa using c)]
    cases e : engine.nkg.load (α := ℝ) code with
    | error x => constructor <;> intro h
                 · cases h
                 · obtain ⟨-, l, h, -⟩ := h; cases h
    | ok f =>
      simp only [except_bind_ok]
      cases f with
      | Ready links =>
        constructor
        · intro h; exact ⟨c, links, rfl, h⟩
        · rintro ⟨-, l, h, h'⟩; cases h; exact h'
      | Missing => exact ⟨fun h => (by cases h), fun ⟨_, l, h, _⟩ => (by cases h)⟩
      | Grid => exact ⟨fun h => (by cases h), fun ⟨_, l, h, _⟩ => (by cases h)⟩
      | Unsupported r => exact ⟨fun h => (by cases h), fun ⟨_, l, h, _⟩ => (by cases h)⟩

/-- The base of an interrupted projection is one of four, built without a parameter of its own; any other name is refused. For any depth of
calls. -/
theorem n7_base_step (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (name : String) (frame : engine.Frame ℝ) (step : engine.Step ℝ)
    (h : projections.interrupted.base_step.once rec' name frame = .ok step) :
    (name = "tmerc" ∧ (rec' ()).part2.projections_interrupted_tmerc_step frame = .ok step) ∨
      ∃ bare, engine.Params.parse (α := ℝ) "" = .ok bare ∧
        ((name = "sinu" ∧ projections.sphere2.build name bare frame = .ok (some step)) ∨
          (name = "cass" ∧ projections.cass.build name bare frame = .ok (some step)) ∨
          (name = "poly" ∧ projections.more.build name bare frame = .ok (some step))) := by
  unfold projections.interrupted.base_step.once at h
  obtain ⟨bare, h1, h⟩ := bind_eq_ok h
  have fin : ∀ x : Option (engine.Step ℝ), Rs.okOr x (engine.CreateError.IllegalValue "base") = .ok step → x = some step := by
    intro x hx; cases x <;> cases hx; rfl
  simp only at h
  split at h
  · obtain ⟨b, h2, h⟩ := bind_eq_ok h
    exact Or.inr ⟨bare, h1, Or.inl ⟨rfl, by rw [h2, fin b h]⟩⟩
  · obtain ⟨b, h2, h⟩ := bind_eq_ok h
    exact Or.inr ⟨bare, h1, Or.inr (Or.inl ⟨rfl, by rw [h2, fin b h]⟩)⟩
  · obtain ⟨b, h2, h⟩ := bind_eq_ok h
    exact Or.inr ⟨bare, h1, Or.inr (Or.inr ⟨rfl, by rw [h2, fin b h]⟩)⟩
  · exact Or.inl ⟨rfl, h⟩
  · cases h

/-- On an ellipsoid the `tmerc` that is interrupted is the exact one, centred on the equator and on the meridian zero, with the scale of the
frame. For any depth of calls. -/
theorem n7_tmerc_step (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (frame : engine.Frame ℝ) (step : engine.Step ℝ)
    (he : ellipsoid.Ellipsoid.es' frame.earth ≠ 0) (h : projections.interrupted.tmerc_step.once rec' frame = .ok step) :
    ∃ t, tmerc.Tmerc.try_new frame.earth 0 0 frame.k0 0 0 = .ok t ∧
      step = projections.interrupted.ExactTmerc.toStep ⟨t, ellipsoid.Ellipsoid.a' frame.earth, ellipsoid.Ellipsoid.es' frame.earth⟩ := by
  unfold projections.interrupted.tmerc_step.once at h
  rw [if_neg (by rw [num_eq]; norm_num; exact he)] at h
  obtain ⟨t, h1, h⟩ := bind_eq_ok h
  cases h
  refine ⟨t, ?_, rfl⟩
  have z : (0.0 : ℝ) = 0 := by norm_num
  revert h1
  rw [← z]
  cases tmerc.Tmerc.try_new frame.earth (0.0 : ℝ) 0.0 frame.k0 0.0 0.0 with
  | error e => intro h; cases h
  | ok a => intro h; cases h; rfl

end ProjModel.Gen
