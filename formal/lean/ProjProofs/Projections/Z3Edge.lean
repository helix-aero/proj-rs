import ProjProofs.Projections.Z3Steps
import ProjProofs.Core.EngineFrame

/-! # The height that `vertoffset` loses at the meridian opposite to `+lon_0` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- The turn of slope of `z3_vertoffset` is lost for real: at 180 degrees west, with `+lon_0=0 +lon_wrap=180`, the point comes back named
180 degrees east and its height off by the slope in longitude over one turn. -/
theorem z3_vertoffset_lost (self : Gen.projections.affine.VertOffset ℝ) (hr : self.frame.prepare = .Run) (ho : self.frame.over = false)
    (hg : self.frame.geoc = false) (h0 : self.frame.lam0 = 0) (h1 : self.frame.from_greenwich = 0) (hw : self.frame.lon_wrap = some π)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1) (z t : ℝ) :
    ∃ q, self.forward ⟨-π, 0, z, t⟩ = .ok q ∧ self.inverse q = .ok ⟨π, 0, z - self.slope_lon * self.nu0 * (2 * π), t⟩ := by
  have hp := pi_pos
  have a1 : angle.adjlon (-π) = -π := by
    rw [angle.adjlon_eq, if_pos]; rw [abs_neg, abs_of_pos hp]; norm_num
  have a2 : angle.adjlon π = π := by
    rw [angle.adjlon_eq, if_pos]; rw [abs_of_pos hp]; norm_num
  have a3 : angle.adjlon (-π - π) = 0 := by
    have := angle.adjlon_add_turns 0 (-1) (by rw [abs_zero]; have := pi_gt_three; norm_num; linarith)
    rw [show (0 : ℝ) + 2 * π * ((-1 : ℤ) : ℝ) = -π - π by push_cast; ring] at this
    exact this
  have p := prepare_forward_ok self.frame (-π) 0 hr hg (by rw [abs_neg, abs_of_pos hp]) (by rw [abs_zero]; positivity)
  rw [ho, h0, h1] at p
  simp only [Bool.false_eq_true, if_false, sub_zero, a1] at p
  have w : wrap_longitude (some π) (-π) = π := by
    have : wrap_longitude (some π) (-π) = π + angle.adjlon (-π - π) := by simp [wrap_longitude]
    rw [this, a3, add_zero]
  refine ⟨⟨π, 0, self.frame.vfr_meter * (z + self.offset 0 (-π) + self.frame.z0), t⟩, ?_, ?_⟩
  · unfold Gen.projections.affine.VertOffset.forward
    simp only [p, h0, hw, num_mul, num_add, add_zero, w, bind, Except.bind, pure, Except.pure]
  · have off : z + self.offset 0 (-π) - self.offset 0 π = z - self.slope_lon * self.nu0 * (2 * π) := by
      unfold Gen.projections.affine.VertOffset.offset
      simp only [hw, Option.isSome_some, if_true, a1, a2, num_add, num_mul, num_sub, num_cos, cos_zero, mul_one]
      ring
    have fin : Gen.projections.affine.finish_angular self.frame π 0 = (π, 0) := by
      show finish_angular self.frame π 0 = (π, 0)
      unfold finish_angular
      simp only [h0, h1, ho, hg, Bool.false_eq_true, not_false_eq_true, if_true, if_false, id_run, id_pure, num_add, add_zero, a2]
    unfold Gen.projections.affine.VertOffset.inverse
    simp only [h0, ho, Bool.false_eq_true, not_false_eq_true, if_true, sub_zero, num_mul, num_add, num_sub, a2, fin, ← mul_assoc, hv, one_mul,
      add_sub_cancel_right]
    rw [off]; simp only [mul_assoc]; rfl

end ProjModel
