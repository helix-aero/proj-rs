import ProjProofs.Projections.Globe
import ProjModel.Gen.projections.sphere2.s02
import ProjProofs.Core.RoundTripBounds
import ProjProofs.Projections.Z4Kernel

/-! # `sinu` on an ellipsoid, there and back, for every longitude -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

open Real LemmasB LotC

/-- Length of the parallel at `phi` on an ellipsoid of eccentricity squared `es`, for one radian and a radius of 1. -/
noncomputable def z4_parallel (es phi : ℝ) : ℝ := cos phi / √(1 - es * sin phi * sin phi)

/-- `+proj=sinu` on an ellipsoid, for every longitude up to 10 rad: the latitude comes back within `3500 n^7`, height and time exactly; the
longitude from the central meridian is the one received times the ratio of the parallels at the two latitudes, `k` whole turns apart. -/
theorem z4_sinu_ellipsoid (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "sinu" params f = .ok (some st))
    (hs : f.earth.es ≠ 0) (hn : |f.earth.n'| ≤ 1 / 100) (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ)
    (hy : |c.y| ≤ π / 2) (hq : |e.y| < π / 2) (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) :
    |e.y - c.y| ≤ 3500 * |f.earth.n'| ^ 7 ∧ e.z = c.z ∧ e.t = c.t ∧
      ∃ (k : ℤ), (e.x - f.from_greenwich - f.lam0 + 2 * π * k) * z4_parallel f.earth.es e.y = z3_lam f c.x * z4_parallel f.earth.es c.y := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have he : ¬ Num.eq f.earth.es' (0.0 : ℝ) := by simp only [num_eq, z0]; exact hs
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨K, hK⟩ : ∃ K : sphere2.GnSinu ℝ, K = { kind := .Ellipsoid f.earth.es' (Gen.projmath.Meridian.new f.earth.n') } := ⟨_, rfl⟩
  have es : st = Gen.engine.classic_step f (sphere2.GnSinu.toKernel K) := by
    unfold sphere2.build at hb
    simp only [sphere2.step, he, ite_false, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [hK]; exact hb.symm
  subst es
  have drawn := z4_drawn f ha hu hr hg _ c d hy ok
  have entered := z3_entered hr hg hy ok
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hz : f.vto_meter * d.z - f.z0 = c.z ∧ d.t = c.t := by
    have ok2 : Gen.engine.Classic.forward ⟨f, sphere2.GnSinu.toKernel K, none⟩ c = .ok d := ok
    unfold Gen.engine.Classic.forward at ok2
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, entered, drawn, bind, Except.bind, pure, Except.pure] at ok2
    simp only [Except.ok.injEq] at ok2
    have z1 : d.z = f.vfr_meter * (c.z + f.z0) := by rw [← ok2]
    have z2 : d.t = c.t := by rw [← ok2]
    exact ⟨by rw [z1, ← mul_assoc, hv', one_mul, add_sub_cancel_right], z2⟩
  set X : ℝ := (f.to_meter * d.x - f.x0) * f.earth.ra with hX
  set Y : ℝ := (f.to_meter * d.y - f.y0) * f.earth.ra with hY
  have fwd : X = z3_lam f c.x * z4_parallel f.earth.es c.y ∧
      Y = Gen.projmath.Meridian.forward (Gen.projmath.Meridian.new f.earth.n') c.y := by
    have h : sphere2.GnSinu.forward K (z3_lam f c.x) c.y = .ok (X, Y) := drawn
    unfold sphere2.GnSinu.forward at h
    rw [hK] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, num_sin, num_cos, num_sqrt, num_mul, num_sub, num_div, lit1] at h
    refine ⟨?_, h.2.symm⟩
    rw [← h.1]
    unfold z4_parallel
    show _ * _ / √(1 - f.earth.es * sin c.y * sin c.y) = _
    ring
  have inv2 : Gen.engine.Classic.inverse ⟨f, sphere2.GnSinu.toKernel K, none⟩ d = .ok e := inv
  unfold Gen.engine.Classic.inverse at inv2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.ra', ← hX, ← hY,
    hg, num_add, bind, Except.bind, pure, Except.pure, hz.1, hz.2] at inv2
  cases hI : (sphere2.GnSinu.toKernel K).inverse X Y with
  | error err => rw [hI] at inv2; cases inv2
  | ok p =>
    obtain ⟨l, q⟩ := p
    rw [hI] at inv2
    obtain ⟨k, ex, ey, ez, et⟩ : ∃ k : ℤ, e.x = l + f.from_greenwich + f.lam0 - 2 * π * k ∧ e.y = q ∧ e.z = c.z ∧ e.t = c.t := by
      cases ho : f.over
      · obtain ⟨k, hk⟩ := angle.adjlon_congr (l + f.from_greenwich + f.lam0)
        simp only [ho, Bool.false_eq_true, not_false_eq_true, ite_true, Except.ok.injEq] at inv2
        rw [← inv2]; exact ⟨k, hk, rfl, rfl, rfl⟩
      · simp only [ho, not_true_eq_false, ite_false, Except.ok.injEq] at inv2
        rw [← inv2]; exact ⟨0, by push_cast; ring, rfl, rfl, rfl⟩
    rw [ey] at hq ⊢
    have h : sphere2.GnSinu.inverse K X Y = .ok (l, q) := hI
    have both : q = Gen.projmath.Meridian.inverse (Gen.projmath.Meridian.new f.earth.n') Y ∧
        l = X * √(1 - f.earth.es * sin q * sin q) / cos q := by
      unfold sphere2.GnSinu.inverse at h
      rw [hK] at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · obtain ⟨h1, h2, -⟩ := globe.on_globe_sound h
        rw [globe.cap_inside (by rw [h2]; exact hq)] at h2
        refine ⟨h2.symm, ?_⟩
        rw [← h1, ← h2]
        simp only [num_sin, num_cos, num_sqrt, num_mul, num_sub, num_div, lit1]
        rfl
      · rename_i big
        split at h
        · obtain ⟨-, h2, -⟩ := globe.on_globe_sound h
          rw [globe.cap_inside (by rw [h2]; exact hq)] at h2
          refine absurd ?_ big
          rw [h2, num_abs, fracPi2_real]; exact hq
        · cases h
    refine ⟨?_, ez, et, k, ?_⟩
    · rw [both.1, fwd.2]; exact Gen.projmath.Meridian.round_trip hn c.y
    · have cq : cos q ≠ 0 := (cos_pos_of_mem_Ioo ⟨(abs_lt.mp hq).1, (abs_lt.mp hq).2⟩).ne'
      have e0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
      have e1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
      have w : 0 < 1 - f.earth.es * sin q * sin q := by nlinarith [sin_sq_le_one q, sq_nonneg (sin q)]
      have sw : √(1 - f.earth.es * sin q * sin q) ≠ 0 := (sqrt_pos.mpr w).ne'
      rw [ex, ← fwd.1, show l + f.from_greenwich + f.lam0 - 2 * π * k - f.from_greenwich - f.lam0 + 2 * π * k = l by ring, both.2]
      unfold z4_parallel
      generalize √(1 - f.earth.es * sin q * sin q) = r at sw ⊢
      field_simp

end ProjModel.Gen.projections
