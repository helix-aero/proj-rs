import ProjProofs.LemmasA
import ProjModel.Gen.projections.webmerc_batch.s02
import ProjModel.Gen.projections.webmerc_batch.s03

/-! # `webmerc_batch`: one point at a time, the batch step is the scalar step -/

namespace ProjModel.Gen.projections.webmerc_batch

open Real ProjModel.LotA

theorem WebMercStep.toStep_forward (self : WebMercStep ℝ) (c : Gen.engine.Coord ℝ) :
    self.toStep.forward c = self.scalar.forward c ∧ self.toStep.inverse c = self.scalar.inverse c := ⟨rfl, rfl⟩

theorem wrap_over (frame : Gen.engine.Frame ℝ) (scalar : Gen.engine.Step ℝ) (h : frame.over = true) :
    wrap frame scalar = .ok scalar := by
  unfold wrap; rw [ite_eq_left h]; rfl

/-- Whatever `wrap` answers projects a point as the scalar step does. -/
theorem wrap_forward (frame : Gen.engine.Frame ℝ) (scalar s : Gen.engine.Step ℝ) (h : wrap frame scalar = .ok s)
    (c : Gen.engine.Coord ℝ) : s.forward c = scalar.forward c ∧ s.inverse c = scalar.inverse c := by
  unfold wrap at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · match hm : Gen.merc.Mercator.try_sphere (Gen.ellipsoid.Ellipsoid.a' frame.earth) (0.0 : ℝ) 1.0 0.0 0.0 with
    | .error e => rw [hm] at h; cases h
    | .ok m => rw [hm] at h; cases h; exact ⟨rfl, rfl⟩

end ProjModel.Gen.projections.webmerc_batch
