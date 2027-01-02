import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.deformation.s13

/-! # `deformation`: what `build` accepts -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.deformation

open LotC ProjModel.Gen.engine

/-- A built deformation had `+grids` or both `+xy_grids` and `+z_grids`, no `+t_obs`, and exactly one of `+dt`
and `+t_epoch`, which are the ones it uses. -/
theorem build_ok (p : Params) (frame : Frame ℝ) (step : Step ℝ) (ok : build p frame = .ok step) :
    (Params.flag (α := ℝ) p "grids" = true ∨
        (Params.flag (α := ℝ) p "xy_grids" = true ∧ Params.flag (α := ℝ) p "z_grids" = true)) ∧
      Params.flag (α := ℝ) p "t_obs" = false ∧
      ∃ grids dt t_epoch, Params.number (α := ℝ) p "dt" = .ok dt ∧ Params.number (α := ℝ) p "t_epoch" = .ok t_epoch ∧
        dt.isSome = !t_epoch.isSome ∧ step = Deformation.toStep ⟨grids, dt, t_epoch, frame.earth⟩ := by
  unfold build at ok
  dsimp (config := { zeta := true, zetaDelta := true }) only at ok
  simp only [except_throw, except_bind_error] at ok
  repeat' first
    | (obtain ⟨_, _, ok⟩ := bind_eq_ok ok)
    | split at ok
    | (cases ok; done)
  all_goals
    simp only [except_pure, Except.ok.injEq] at ok
    subst ok
    refine ⟨by tauto, by simp_all, _, _, _, ‹_›, ‹_›, ?_, rfl⟩
    have none_both : ∀ a b : Option ℝ, ¬(a.isNone = true ∧ b.isNone = true) →
        ¬(a.isSome = true ∧ b.isSome = true) → a.isSome = !b.isSome := by
      intro a b; cases a <;> cases b <;> simp
    exact none_both _ _ ‹_› ‹_›

end ProjModel.Gen.projections.models.deformation
