import ProjProofs.LemmasC
import ProjModel.Gen.helmert

/-! # `helmert`: the seven parameter shift -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.helmert

open LotC

/-- What `apply_inverse` gives back of `apply`: the point and the second order term `|r|² p - (r·p) r`. The
rotation is the first order one, so its transpose is not its inverse. -/
theorem Helmert.inverse_apply (h : Helmert ℝ) (x y z : ℝ) (hs : h.scale ≠ 0) :
    h.apply_inverse (h.apply x y z).1 (h.apply x y z).2.1 (h.apply x y z).2.2 =
      (x + ((h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * x - (h.rx * x + h.ry * y + h.rz * z) * h.rx),
       y + ((h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * y - (h.rx * x + h.ry * y + h.rz * z) * h.ry),
       z + ((h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * z - (h.rx * x + h.ry * y + h.rz * z) * h.rz)) := by
  simp only [apply_inverse, apply, num_add, num_sub, num_mul, num_div, num_neg, add_sub_cancel_right,
    mul_div_cancel_left₀ _ hs, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The error of `apply_inverse ∘ apply` is at most `|r|²` times the length of the point: for one second of
arc on each axis, `7.1e-11` of it, `0.45 mm` on the Earth. -/
theorem Helmert.round_trip_error (h : Helmert ℝ) (x y z : ℝ) (hs : h.scale ≠ 0) :
    let q := h.apply x y z
    let p := h.apply_inverse q.1 q.2.1 q.2.2
    (p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2 ≤
      (h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  intro q p
  have : p = _ := h.inverse_apply x y z hs
  rw [this]
  simp only [add_sub_cancel_left]
  have key : (h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) -
      (((h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * x - (h.rx * x + h.ry * y + h.rz * z) * h.rx) ^ 2 +
       ((h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * y - (h.rx * x + h.ry * y + h.rz * z) * h.ry) ^ 2 +
       ((h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * z - (h.rx * x + h.ry * y + h.rz * z) * h.rz) ^ 2) =
      (h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * (h.rx * x + h.ry * y + h.rz * z) ^ 2 := by ring
  have : 0 ≤ (h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) * (h.rx * x + h.ry * y + h.rz * z) ^ 2 := by positivity
  linarith

/-- With no rotation the two are exact inverses. -/
theorem Helmert.round_trip_translation (h : Helmert ℝ) (x y z : ℝ) (hs : h.scale ≠ 0)
    (hx : h.rx = 0) (hy : h.ry = 0) (hz : h.rz = 0) :
    h.apply_inverse (h.apply x y z).1 (h.apply x y z).2.1 (h.apply x y z).2.2 = (x, y, z) := by
  rw [h.inverse_apply x y z hs, hx, hy, hz]; simp

/-- `try_new` accepts every set of real parameters; the scale it builds is zero for `-1000000` ppm only,
and the convention is the sign of the rotations. -/
theorem Helmert.try_new_ok (p : HelmertParams ℝ) :
    ∃ h, Helmert.try_new p = .ok h ∧ (h.scale = 0 ↔ p.scale_ppm = -1000000) ∧
      h.tx = p.translation_x ∧ h.ty = p.translation_y ∧ h.tz = p.translation_z ∧
      h.rx = (match p.convention with | .PositionVector => 1 | .CoordinateFrame => -1) * p.rotation_x_arcsec * (Real.pi / 648000) ∧
      h.ry = (match p.convention with | .PositionVector => 1 | .CoordinateFrame => -1) * p.rotation_y_arcsec * (Real.pi / 648000) ∧
      h.rz = (match p.convention with | .PositionVector => 1 | .CoordinateFrame => -1) * p.rotation_z_arcsec * (Real.pi / 648000) := by
  unfold Helmert.try_new
  simp only [num_isFinite, num_pi, num_add, num_mul, num_div, num_ofScientific, bind, Except.bind, pure,
    Except.pure]
  refine ⟨_, by simp; rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only
    constructor
    · intro h; norm_num at h; linarith
    · intro h; rw [h]; norm_num
  all_goals cases p.convention <;> simp only <;> norm_num

/-- Position vector and coordinate frame are one transformation with opposite angles. -/
theorem Helmert.conventions (p : HelmertParams ℝ) (hc : p.convention = .PositionVector) :
    Helmert.try_new p = Helmert.try_new { p with
      convention := .CoordinateFrame, rotation_x_arcsec := -p.rotation_x_arcsec,
      rotation_y_arcsec := -p.rotation_y_arcsec, rotation_z_arcsec := -p.rotation_z_arcsec } := by
  unfold Helmert.try_new
  simp only [hc, num_isFinite, num_pi, num_add, num_mul, num_div, num_ofScientific, num_neg]
  norm_num

end ProjModel.Gen.helmert
