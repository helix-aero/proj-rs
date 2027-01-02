import ProjProofs.Core.DatumNkg

/-! # `nkg`: each parameter of a Helmert record is converted with the unit of its own group -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.nkg

open LotC ProjModel.Gen.engine

/-- `r` is `value` moved from the unit `source` to the unit `target`. -/
def DefmConverted (value : ℝ) (source : Option ℝ) (target r : ℝ) : Prop :=
  (value = 0 ∧ r = 0) ∨ (value ≠ 0 ∧ ∃ s, source = some s ∧ target ≠ 0 ∧ r = value * s / target)

private theorem step {γ : Type} {value target : ℝ} {source : Option ℝ} {k : ℝ → Except String γ} {out : γ}
    (h : (scale_to value source target >>= k) = .ok out) :
    ∃ r, DefmConverted value source target r ∧ k r = .ok out := by
  cases e : scale_to value source target with
  | error m => rw [e] at h; exact absurd h (by simp [bind, Except.bind])
  | ok r =>
    rw [e] at h
    exact ⟨r, (scale_to_ok value target r source).mp e, h⟩

/-- Whenever a record is read: translations go from the translation unit to metres, rotations from the rotation unit to
arc-seconds, the scale from its unit to ppm, the rates likewise with their own units per year, the epoch to years,
and the convention is kept. -/
theorem defm_scaled_shift_units (p : ShiftParts ℝ) (s : Shift ℝ) (h : scaled_shift p = .ok s) :
    DefmConverted p.tx p.translation_unit p.targets.metre s.tx ∧
    DefmConverted p.ty p.translation_unit p.targets.metre s.ty ∧
    DefmConverted p.tz p.translation_unit p.targets.metre s.tz ∧
    DefmConverted p.rx p.rotation_unit p.targets.arcsec s.rx ∧
    DefmConverted p.ry p.rotation_unit p.targets.arcsec s.ry ∧
    DefmConverted p.rz p.rotation_unit p.targets.arcsec s.rz ∧
    DefmConverted p.scale p.scale_unit p.targets.ppm s.scale ∧
    DefmConverted p.dx p.rate_translation_unit p.targets.metre_per_year s.dx ∧
    DefmConverted p.dy p.rate_translation_unit p.targets.metre_per_year s.dy ∧
    DefmConverted p.dz p.rate_translation_unit p.targets.metre_per_year s.dz ∧
    DefmConverted p.drx p.rate_rotation_unit p.targets.arcsec_per_year s.drx ∧
    DefmConverted p.dry p.rate_rotation_unit p.targets.arcsec_per_year s.dry ∧
    DefmConverted p.drz p.rate_rotation_unit p.targets.arcsec_per_year s.drz ∧
    DefmConverted p.ds p.rate_scale_unit p.targets.ppm_per_year s.ds ∧
    DefmConverted p.epoch p.epoch_unit p.targets.year s.epoch ∧ s.convention = p.convention := by
  unfold scaled_shift at h
  obtain ⟨tx, a1, h⟩ := step h
  obtain ⟨ty, a2, h⟩ := step h
  obtain ⟨tz, a3, h⟩ := step h
  obtain ⟨rx, a4, h⟩ := step h
  obtain ⟨ry, a5, h⟩ := step h
  obtain ⟨rz, a6, h⟩ := step h
  obtain ⟨sc, a7, h⟩ := step h
  obtain ⟨dx, a8, h⟩ := step h
  obtain ⟨dy, a9, h⟩ := step h
  obtain ⟨dz, a10, h⟩ := step h
  obtain ⟨drx, a11, h⟩ := step h
  obtain ⟨dry, a12, h⟩ := step h
  obtain ⟨drz, a13, h⟩ := step h
  obtain ⟨ds, a14, h⟩ := step h
  obtain ⟨ep, a15, h⟩ := step h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩

end ProjModel.Gen.engine.nkg
