import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjModel.Gen.engine.s00

/-! # The common frame of `engine.rs`: central meridian, prime meridian, wrapping -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine

open LotC

/-- The latitudes `prepare_forward` lets in: `[-π/2, π/2]`, unchanged. -/
theorem latitude_gate_ok (lat : ℝ) (h : |lat| ≤ Real.pi / 2) : latitude_gate lat = .ok lat := by
  unfold latitude_gate
  simp only [num_abs, fracPi2_real, num_le]
  rw [if_pos h]; rfl

/-- A latitude above the pole is refused, or put on the pole when it is above by `1e-12` at most. -/
theorem latitude_gate_north (lat : ℝ) (h : Real.pi / 2 < lat) :
    latitude_gate lat = if 1.0e-12 < lat - Real.pi / 2 then .error .InvalidCoord else .ok (Real.pi / 2) := by
  have hp := Real.pi_pos
  unfold latitude_gate
  simp only [num_abs, fracPi2_real, num_le, num_gt, num_sub, EPS_LAT, zero_lit]
  rw [if_neg (by rw [abs_of_pos (by linarith)]; linarith), if_pos (by linarith)]
  split_ifs <;> rfl

/-- Below the south pole the point is always refused, however near: the test reads `lat - π/2 < -1e-12` where the
symmetric one would read `lat + π/2 < -1e-12`. PROJ 9.9.1 has the same line (`fwd.cpp`). -/
theorem latitude_gate_south (lat : ℝ) (h : lat < -(Real.pi / 2)) : latitude_gate lat = .error .InvalidCoord := by
  have hp := Real.pi_gt_three
  unfold latitude_gate
  simp only [num_abs, fracPi2_real, num_le, num_gt, num_lt, num_neg, num_sub, EPS_LAT, zero_lit]
  rw [if_neg (by rw [abs_of_neg (by linarith)]; linarith), if_neg (by linarith), if_pos (by norm_num; linarith)]
  rfl

/-- What `prepare_forward` gives when the point is in range and the latitudes are geographic, for a step that prepares its
points (`Skip` is the frame of a step that takes them as they are). -/
theorem prepare_forward_ok (f : Frame ℝ) (lon lat : ℝ) (hr : f.prepare = .Run) (hg : f.geoc = false) (h1 : |lon| ≤ Real.pi) (h2 : |lat| ≤ Real.pi / 2) :
    prepare_forward f lon lat = .ok (if f.over then lon - f.from_greenwich - f.lam0
      else angle.adjlon (lon - f.from_greenwich - f.lam0), lat) := by
  unfold prepare_forward
  simp only [latitude_gate_ok lat h2, num_isFinite, not_true, or_self, if_false, num_abs, num_pi, num_gt, not_lt.mpr h1, hg, hr, reduceCtorEq,
    num_sub, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
  cases f.over <;> simp

/-- Leaving the frame undoes entering it: the longitude comes back, whatever the central and prime meridians. -/
theorem finish_prepare (f : Frame ℝ) (lon lat lam phi : ℝ) (hr : f.prepare = .Run) (hg : f.geoc = false) (h1 : |lon| < Real.pi - 1.0e-12)
    (h2 : |lat| ≤ Real.pi / 2) (ok : prepare_forward f lon lat = .ok (lam, phi)) : finish_angular f lam phi = (lon, lat) := by
  have h1' : |lon| < Real.pi := by norm_num at h1; linarith
  rw [prepare_forward_ok f lon lat hr hg h1'.le h2] at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl⟩ := ok
  unfold finish_angular
  simp only [hg, Bool.false_eq_true, if_false, num_add, id_run, id_pure]
  cases f.over
  · simp only [Bool.false_eq_true, if_false, not_false_eq_true, if_true]
    obtain ⟨k, hk⟩ := angle.adjlon_congr (lon - f.from_greenwich - f.lam0)
    rw [hk, show lon - f.from_greenwich - f.lam0 - 2 * Real.pi * k + f.from_greenwich + f.lam0 =
      lon + 2 * Real.pi * (-k : ℤ) by push_cast; ring, angle.adjlon_add_turns lon _ h1]
  · simp; ring

/-- `wrap_longitude` moves by whole turns, and puts the longitude within `π` of `+lon_wrap`. -/
theorem wrap_longitude_spec (c lam : ℝ) :
    (∃ k : ℤ, wrap_longitude (some c) lam = lam - 2 * Real.pi * k) ∧ |wrap_longitude (some c) lam - c| < Real.pi + 1.0e-12 := by
  have e : wrap_longitude (some c) lam = c + angle.adjlon (lam - c) := by
    simp [wrap_longitude]
  constructor
  · obtain ⟨k, hk⟩ := angle.adjlon_congr (lam - c)
    exact ⟨k, by rw [e, hk]; ring⟩
  · rw [e, add_sub_cancel_left]; exact angle.adjlon_range _

/-- Geographic to geocentric latitude and back, except in the last `1e-9` before the poles where both are the
identity. -/
theorem geocentric_round_trip (phi one_es : ℝ) (h0 : 0 < one_es) (h1 : one_es ≤ 1) (h : |phi| < Real.pi / 2 - 1.0e-9) :
    geocentric_to_geographic (geographic_to_geocentric phi one_es) one_es = phi := by
  have hb := abs_lt.mp h
  norm_num at hb
  have hphi : Real.arctan (Real.tan phi) = phi := Real.arctan_tan (by linarith) (by linarith)
  by_cases h2 : one_es = 1
  · simp [geocentric_to_geographic, geographic_to_geocentric, h2, one_lit]
  have e1 : geographic_to_geocentric phi one_es = Real.arctan (one_es * Real.tan phi) := by
    simp only [geographic_to_geocentric, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, one_lit, h2, or_false, num_atan, num_mul, num_tan]
    rw [if_neg]
    push Not; norm_num; constructor <;> linarith
  -- The geocentric latitude is nearer to the equator.
  have near : |Real.arctan (one_es * Real.tan phi)| ≤ |phi| := by
    rcases le_total 0 phi with hs | hs
    · have t0 : 0 ≤ Real.tan phi := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hs (by linarith)
      have a0 : 0 ≤ Real.arctan (one_es * Real.tan phi) := Real.arctan_nonneg.mpr (by positivity)
      rw [abs_of_nonneg a0, abs_of_nonneg hs]
      conv_rhs => rw [← hphi]
      exact Real.arctan_mono (by nlinarith)
    · have t0 : Real.tan phi ≤ 0 := Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le hs (by linarith)
      have a0 : Real.arctan (one_es * Real.tan phi) ≤ 0 := by
        rw [← Real.arctan_zero]; exact Real.arctan_mono (by nlinarith)
      rw [abs_of_nonpos a0, abs_of_nonpos hs, neg_le_neg_iff]
      conv_lhs => rw [← hphi]
      exact Real.arctan_mono (by nlinarith)
  have hb2 := abs_lt.mp (lt_of_le_of_lt near h)
  norm_num at hb2
  rw [e1]
  simp only [geocentric_to_geographic, fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, one_lit, h2, or_false, num_atan, num_tan, num_div]
  rw [if_neg (by push Not; norm_num; constructor <;> linarith), Real.tan_arctan, mul_div_cancel_left₀ _ h0.ne', hphi]

end ProjModel.Gen.engine
