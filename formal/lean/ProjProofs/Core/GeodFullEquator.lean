import ProjProofs.Core.GeodSeries
import ProjProofs.Core.GeodSphere
import ProjModel.Gen.geod

/-! # `geod`: the inverse problem between two points of the equator -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic.FullF1

open LotC ProjModel.Gen.geodesic

theorem tiny_le_one : (tiny : ℝ) ≤ 1 := by
  unfold tiny
  simp only [num_sqrt]
  rw [Real.sqrt_le_one]
  set_option exponentiation.threshold 400 in norm_num [num_ofScientific]

theorem outmask_eq : Rs.bitAnd (GEOD_DISTANCE (α := ℝ)) (OUT_ALL (α := ℝ)) = 1024 := by
  show Rs.bitAnd (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) 32640 = 1024
  decide

theorem no_scale : Rs.bitAnd 1024 (GEOD_GEODESICSCALE (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0
  decide

theorem no_area : Rs.bitAnd 1024 (GEOD_AREA (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4)) = 0
  decide

theorem no_redl : Rs.bitAnd 1024 (GEOD_REDUCEDLENGTH (α := ℝ)) = 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2)) = 0
  decide

theorem has_dist : Rs.bitAnd 1024 (GEOD_DISTANCE (α := ℝ)) ≠ 0 := by
  show Rs.bitAnd 1024 (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) ≠ 0
  decide

set_option maxHeartbeats 1600000 in
/-- The inverse solution between two points of the equator whose longitudes differ by `d`, `0 < |d| < 180`,
on a sphere or an oblate ellipsoid, or a prolate one while `|d| ≤ 180 (1 - f)`. -/
theorem inverse_solution_equator (g : Geodesic ℝ) (lon1 lon2 d : ℝ) (hd : (ang_diff lon1 lon2).1 = d)
    (h0 : d ≠ 0) (h1 : |d| < 180) (hf : g.f ≤ 0 ∨ g.f * 180 ≤ 180 - |d|) :
    let r := g.inverse_solution 0 lon1 0 lon2 (GEOD_DISTANCE (α := ℝ))
    let s : ℝ := if d < 0 then -1 else 1
    r.s12 = g.a * (|d| * (Real.pi / 180)) ∧ r.salp1 = s ∧ r.calp1 = 0 ∧ r.salp2 = s ∧ r.calp2 = 0 := by
  intro r s
  have ad : ang_diff lon1 lon2 = (d, 0) := Prod.ext hd (ang_diff_spec lon1 lon2).2.2
  have sign : (if d < 0 then (-1 : ℝ) else 1) = s := rfl
  have isNeg (x : ℝ) : Num.isSignNegative x = decide (x < 0) := rfl
  have ab : d * s = |d| := by
    simp only [s]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have zs : (0 : ℝ) * s = 0 := zero_mul s
  have hp := Real.pi_pos
  have slam : Real.sin ((|d| + 0) * (Real.pi / 180)) ≠ 0 := by
    have a : 0 < |d| := abs_pos.mpr h0
    have b : (|d| + 0) * (Real.pi / 180) < Real.pi := by
      rw [add_zero]; nlinarith
    exact (Real.sin_pos_of_pos_of_lt_pi (by rw [add_zero]; positivity) b).ne'
  have lf : lat_fix (0 : ℝ) = 0 := lat_fix_abs 0 (by norm_num)
  have s0 : sincosdx (0 : ℝ) = (0, 1) := by rw [sincosdx_eq]; simp
  have nn : norm2 (0 : ℝ) 1 = (0, 1) := by simp [norm2]
  have mx : max (tiny : ℝ) 1 = 1 := max_eq_right tiny_le_one
  have dg : (DEGREE : ℝ) = Real.pi / 180 := by simp [DEGREE, HD]; norm_num
  have q90 : (QD : ℝ) = 90 := by simp [QD]; norm_num
  have h180 : (HD : ℝ) = 180 := by simp [HD]; norm_num
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have c1 : ¬ (1 : ℝ) < -0 := by norm_num
  have c2 : |(0 : ℝ)| = -0 := by simp
  have c3 : ¬ (0 : ℝ) = -90 := by norm_num
  have cf : g.f ≤ 0 ∨ 180 - |d| - 0 ≥ g.f * 180 := by
    rcases hf with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have c4 : ¬ |(0 : ℝ)| < |(0 : ℝ)| := lt_irrefl _
  have c5 : ¬ (1 : ℝ) < 0 := by norm_num
  have c6 : ¬ (0 : ℝ) < 0 := lt_irrefl _
  have main : r.s12 = g.a * (|d| * (Real.pi / 180)) ∧ r.salp1 = 1 * (1 * s) ∧ r.calp1 = 0 * (1 * (-1)) ∧
      r.salp2 = 1 * (1 * s) ∧ r.calp2 = 0 * (1 * (-1)) := by
    have er : r = g.inverse_solution 0 lon1 0 lon2 (GEOD_DISTANCE (α := ℝ)) := rfl
    unfold Geodesic.inverse_solution at er
    simp only [id_run, id_pure, id_bind, outmask_eq, no_scale, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte] at er
    simp only [ad, isNeg, decide_eq_true_eq, l1, sign, num_mul, ab, zs, sincosde_eq, lf, ang_round_eq, num_abs, num_lt,
      num_isNan, c4, or_self, l1, c5, c6, decide_false, Bool.false_eq_true, ↓reduceIte] at er
    simp only [isNeg, decide_eq_true_eq, num_lt, num_le, ge_iff_le, c5, c6, num_neg, num_mul, zero_mul, mul_zero, s0, nn, num_max, mx, num_eq, c1, c2, q90, c3, zero_lit, slam,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_and, and_true, h180,
      num_sub, cf, no_area, no_redl, has_dist, ne_eq, not_true_eq_false] at er
    rw [er]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [num_add, num_mul, zero_add, zero_mul, dg]
  obtain ⟨m1, m2, m3, m4, m5⟩ := main
  refine ⟨m1, by rw [m2]; ring, by rw [m3]; ring, by rw [m4]; ring, by rw [m5]; ring⟩

/-- **`geod` inverse along the equator**, on any sphere or ellipsoid: the distance is `a |Δλ|` and both azimuths
are due east or due west. -/
theorem geod_inverse_equator (a f lon1 lon2 d : ℝ) (hd : (ang_diff lon1 lon2).1 = d) (h0 : d ≠ 0) (h1 : |d| < 180)
    (hf : f ≤ 0 ∨ f * 180 ≤ 180 - |d|) :
    let r := (ProjModel.Gen.geod.Geod.new a f).inverse 0 lon1 0 lon2
    let z : ℝ := if d < 0 then -90 else 90
    r.distance = a * (|d| * (Real.pi / 180)) ∧ r.azimuth1 = z ∧ r.azimuth2 = z := by
  intro r z
  obtain ⟨ha, hf', -⟩ := geodesic_new_fields a f
  have h := inverse_solution_equator (Geodesic.new a f) lon1 lon2 d hd h0 h1 (by rw [hf']; exact hf)
  obtain ⟨h2, h3, h4, h5, h6⟩ := h
  rw [ha] at h2
  have az : atan2dx (if d < 0 then (-1 : ℝ) else 1) 0 = z := by
    have hp := Real.pi_pos
    simp only [z]
    split_ifs with c
    · have e : (⟨0, -1⟩ : ℂ) = -Complex.I := by apply Complex.ext <;> simp
      rw [atan2dx_eq _ _ (Or.inr (by norm_num)), e, Complex.arg_neg_I]
      field_simp
      ring
    · have e : (⟨0, 1⟩ : ℂ) = Complex.I := by apply Complex.ext <;> simp
      rw [atan2dx_eq _ _ (Or.inr (by norm_num)), e, Complex.arg_I]
      field_simp
      ring
  refine ⟨h2, ?_, ?_⟩
  · show atan2dx _ _ = z
    exact (congrArg₂ atan2dx h3 h4).trans az
  · show atan2dx _ _ = z
    exact (congrArg₂ atan2dx h5 h6).trans az

end ProjModel.Gen.geodesic.FullF1
