import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjProofs.Projections.Spheroid
import ProjModel.Gen.projections.spheroid.s02

/-! # `geoc` as a step: the whole point comes back, not only the latitude -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.spheroid

open LotC Real

theorem Geoc.round_trip (self : Geoc ℝ) (c q : Gen.engine.Coord ℝ) (hr : self.frame.prepare = .Run)
    (hg : self.frame.geoc = false) (hv : self.frame.vto_meter * self.frame.vfr_meter = 1)
    (hw : self.frame.lon_wrap = none) (he : 0 < self.frame.earth.one_es) (h1 : |c.x| < π - 1.0e-12) (h2 : |c.y| ≤ π / 2 - 1.0e-9)
    (h3 : |arctan (self.frame.earth.one_es * tan c.y)| ≤ π / 2 - 1.0e-9)
    (ok : self.forward c = .ok q) : self.inverse q = .ok c := by
  obtain ⟨x, y, z, t⟩ := c
  dsimp only at h1 h2 h3
  have h1' : |x| < π := by norm_num at h1; linarith
  have h2' : |y| ≤ π / 2 := le_trans h2 (by norm_num)
  have hgate : Gen.engine.latitude_gate y = .ok y := by
    unfold Gen.engine.latitude_gate
    simp only [num_abs, fracPi2_real, num_le]
    rw [if_pos h2']; rfl
  have hp : Gen.engine.prepare_forward self.frame x y =
      .ok (if self.frame.over then x - self.frame.from_greenwich - self.frame.lam0
        else angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0), y) := by
    unfold Gen.engine.prepare_forward
    simp only [hgate, num_isFinite, not_true, or_self, if_false, num_abs, num_pi, num_gt, not_lt.mpr h1'.le, hg, hr,
      reduceCtorEq, num_sub, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
    cases self.frame.over <;> simp
  have hback : (if self.frame.over = true then
        (if self.frame.over then x - self.frame.from_greenwich - self.frame.lam0
          else angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0)) + self.frame.from_greenwich + self.frame.lam0
      else angle.adjlon ((if self.frame.over then x - self.frame.from_greenwich - self.frame.lam0
          else angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0)) + self.frame.from_greenwich +
          self.frame.lam0)) = x := by
    cases self.frame.over
    · simp only [Bool.false_eq_true, if_false]
      obtain ⟨k, hk⟩ := angle.adjlon_congr (x - self.frame.from_greenwich - self.frame.lam0)
      rw [hk, show x - self.frame.from_greenwich - self.frame.lam0 - 2 * π * k + self.frame.from_greenwich +
        self.frame.lam0 = x + 2 * π * (-k : ℤ) by push_cast; ring, angle.adjlon_add_turns x _ h1]
    · simp; ring
  have hlat := latitude_round_trip y self.frame.earth.one_es he h2 h3
  have w (l : ℝ) : engine.wrap_longitude self.frame.lon_wrap l = l := by rw [hw]; rfl
  unfold Geoc.forward at ok
  simp only [w, num_isNan, Bool.false_eq_true, or_self, if_false, hp, bind, Except.bind, pure, Except.pure, num_mul,
    num_add] at ok
  cases ok
  unfold Geoc.inverse
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, hg, num_add, num_mul, num_sub, id_run, id_pure, hlat,
    bind, Except.bind, pure, Except.pure]
  have hz : self.frame.vto_meter * (self.frame.vfr_meter * (z + self.frame.z0)) - self.frame.z0 = z := by
    rw [← mul_assoc, hv, one_mul, add_sub_cancel_right]
  rw [hz]
  cases hov : self.frame.over
  · rw [hov] at hback
    simp only [Bool.false_eq_true, if_false] at hback
    simp only [Bool.false_eq_true, if_false, not_false_eq_true, if_true, hback]
  · rw [hov] at hback
    simp only [if_true] at hback
    simp only [not_true, if_false, if_true, hback]

end ProjModel.Gen.projections.spheroid
