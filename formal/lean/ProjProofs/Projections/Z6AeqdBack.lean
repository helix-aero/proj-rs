import ProjProofs.Core.GeodSeries
import ProjProofs.Core.AreaAngles
import ProjProofs.Projections.Z6Aeqd
import ProjProofs.Projections.Z6GeodInverseN

/-! # `aeqd` on an ellipsoid, oblique and equatorial, there and back -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

open Real LemmasB LotC ProjModel.Z6Geod

theorem z6_geodesic_unit {f : ℝ} (hf : |f| ≤ 1 / 100) :
    X3Geodesic.Made (Gen.geodesic.Geodesic.unit f) 1 f ∧ (Gen.geodesic.Geodesic.unit f).a = 1 ∧ (Gen.geodesic.Geodesic.unit f).n = f / (2 - f) ∧
      (Gen.geodesic.Geodesic.unit f).etol2 ≤ 7e-8 := by
  have e : Gen.geodesic.Geodesic.unit f = Gen.geodesic.Geodesic.new (1 : ℝ) f := by unfold Gen.geodesic.Geodesic.unit; norm_num
  rw [e]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10, -⟩ := Gen.geodesic.geodesic_new_fields 1 f
  refine ⟨⟨h2, h3, h7, h5, ?_, ?_⟩, h1, h6, ?_⟩
  · rw [h9]; rfl
  · rw [h10]; rfl
  · have r6 : Array.replicate (Int.toNat (Gen.geodesic.N_SERIES (α := ℝ))) (0.0 : ℝ) = #[0, 0, 0, 0, 0, 0] := by
        rw [show (0.0 : ℝ) = 0 by norm_num]; rfl
    have r15 : Array.replicate (Int.toNat (Gen.geodesic.NC3X (α := ℝ))) (0.0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
      rw [show (0.0 : ℝ) = 0 by norm_num]; rfl
    have r21 : Array.replicate (Int.toNat (Gen.geodesic.NC4X (α := ℝ))) (0.0 : ℝ) =
        #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rw [show (0.0 : ℝ) = 0 by norm_num]; rfl
    obtain ⟨g, hg⟩ : ∃ g, g = Gen.geodesic.Geodesic.new (1 : ℝ) f := ⟨_, rfl⟩
    rw [← hg]
    unfold Gen.geodesic.Geodesic.new at hg
    simp only [id_run, id_pure, id_bind, r6, r15, r21] at hg
    rw [Gen.geodesic.a3_coefficients_eq _ 0 0 0 0 0 0 rfl, Gen.geodesic.c3_coefficients_eq _ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 rfl,
      Gen.geodesic.c4_coefficients_eq _ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 rfl] at hg
    rw [hg]
    simp only [num_max, num_min, num_abs, num_sqrt, num_mul, num_sub, num_div, Gen.geodesic.tol2, Gen.geodesic.TOL0]
    obtain ⟨f0, f1⟩ := abs_le.mp hf
    have low : (995 / 1000 : ℝ) ≤ min (1.0 : ℝ) (1.0 - f / 2.0) := le_min (by norm_num) (by norm_num; linarith)
    have low' : (1 / 1000 : ℝ) ≤ max (0.001 : ℝ) |f| := le_trans (by norm_num) (le_max_left _ _)
    have prod := mul_le_mul low' low (by norm_num) (le_trans (by norm_num) low')
    have den : (223 / 10000 : ℝ) ≤ √(max (0.001 : ℝ) |f| * min (1.0 : ℝ) (1.0 - f / 2.0) / 2.0) := by
      refine le_sqrt_of_sq_le ?_
      have two : (2.0 : ℝ) = 2 := by norm_num
      rw [two]; linarith
    have num : √((2 : ℝ) ^ (-52 : ℤ)) ≤ 1.5e-8 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have e1 : (Num.epsilon : ℝ) = (2 : ℝ) ^ (-52 : ℤ) := rfl
    rw [e1, div_le_iff₀ (lt_of_lt_of_le (by norm_num) den)]
    have tenth : (0.1 : ℝ) = 1 / 10 := by norm_num
    rw [tenth]
    linarith

theorem z6_azimuth_range (y x : ℝ) : -180 < Gen.geodesic.atan2dx y x ∧ Gen.geodesic.atan2dx y x ≤ 180 := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · exact Gen.geodesic.areaK4_atan2_range y x h
  · rw [not_or, not_not, not_not] at h
    rw [h.1, h.2]
    have z : Gen.geodesic.atan2dx (0 : ℝ) 0 = 0 := by
      have n : (Num.isSignNegative (0 : ℝ)) = false := decide_eq_false (lt_irrefl _)
      have a : Complex.arg ⟨0, 0⟩ = 0 := Complex.arg_zero
      simp [Gen.geodesic.atan2dx, Id.run, n, a]
    rw [z]; norm_num

/-- The literal of PROJ for a degree, next to the degree. -/
theorem z6_degree : ∃ ρ : ℝ, 1 - 1.4e-17 ≤ ρ ∧ ρ ≤ 1 - 1.3e-17 ∧ ∀ x : ℝ, Gen.geodesic.degrees x * (π / 180) = x * ρ ∧ Gen.geodesic.radians x * ρ =
    x * (π / 180) := by
  have a1 := pi_gt_d20
  have a2 := pi_lt_d20
  refine ⟨π / 180 / 0.017453292519943296, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by norm_num)]; norm_num at a1 ⊢; linarith
  · rw [div_le_iff₀ (by norm_num)]; norm_num at a2 ⊢; linarith
  · show x / (0.017453292519943296 : ℝ) * (π / 180) = _
    ring
  · show x * (0.017453292519943296 : ℝ) * _ = _
    field_simp

theorem z6_degrees_latitude {f y ρ : ℝ} (hf : |f| ≤ 1 / 100) (hy : |y| ≤ π / 2) (ρ1 : 1 - 1.4e-17 ≤ ρ) (ρ2 : ρ ≤ 1 - 1.3e-17)
    (hd : Gen.geodesic.degrees y * (π / 180) = y * ρ) :
    |Gen.geodesic.degrees y| ≤ 90 ∧ (Gen.geodesic.tiny : ℝ) ≤ X3Geodesic.cosReduced (1 - f) (Gen.geodesic.degrees y) ∧
      cos y ≤ cos (Gen.geodesic.degrees y * (π / 180)) := by
  have pp := pi_gt_three
  have ρ0 : 0 < ρ := by norm_num at ρ1; linarith
  have y0 := abs_nonneg y
  have small : |y * ρ| ≤ π / 2 * ρ := by rw [abs_mul, abs_of_pos ρ0]; exact mul_le_mul_of_nonneg_right hy ρ0.le
  have le1 : |y * ρ| ≤ |y| := by rw [abs_mul, abs_of_pos ρ0]; exact mul_le_of_le_one_right y0 (by norm_num at ρ2; linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h : |Gen.geodesic.degrees y| * (π / 180) ≤ 90 * (π / 180) := by
      rw [← abs_of_pos (show 0 < π / 180 by positivity), ← abs_mul, hd, abs_of_pos (show 0 < π / 180 by positivity)]
      linarith [le1]
    exact le_of_mul_le_mul_right h (by positivity)
  · unfold X3Geodesic.cosReduced
    rw [hd]
    have c0 : 1e-17 ≤ cos (y * ρ) := by
      rw [← cos_abs, ← sin_pi_div_two_sub]
      obtain ⟨w, hw⟩ : ∃ w, w = |y * ρ| := ⟨_, rfl⟩
      have w0 : 0 ≤ w := by rw [hw]; exact abs_nonneg _
      rw [← hw] at small le1 ⊢
      have a : 0 ≤ π / 2 - w := by linarith
      have b := mul_le_sin a (by linarith)
      refine le_trans ?_ b
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
      have c := mul_le_mul_of_nonneg_left ρ2 (show 0 ≤ π by positivity)
      norm_num at c ⊢; linarith
    have f0 := abs_le.mp hf
    have den : √(cos (y * ρ) ^ 2 + ((1 - f) * sin (y * ρ)) ^ 2) ≤ 2 := by
      refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h1 : (1 - f) ^ 2 ≤ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (sin (y * ρ)))
      rw [mul_pow]
      linarith [sin_sq_add_cos_sq (y * ρ), sq_nonneg (cos (y * ρ))]
    have den0 : 0 < √(cos (y * ρ) ^ 2 + ((1 - f) * sin (y * ρ)) ^ 2) := sqrt_pos.mpr (by
      have : 0 < cos (y * ρ) := lt_of_lt_of_le (by norm_num) c0
      positivity)
    have t0 : (Gen.geodesic.tiny : ℝ) ≤ 1e-100 := by
      unfold Gen.geodesic.tiny
      exact sqrt_le_iff.mpr ⟨by norm_num, by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]⟩
    refine t0.trans ?_
    rw [le_div_iff₀ den0]
    linarith
  · rw [hd, ← cos_abs y, ← cos_abs (y * ρ)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) le1

/-- What the inverse of the map gives to `direct`: the azimuth of `inverse`, but for the azimuth south, whose 180 degrees are just over `π` in the
degree of PROJ and come back just over `-180`. -/
theorem z6_azimuth_back {az ρ s X Y T : ℝ} (r1 : -180 < az) (r2 : az ≤ 180) (ρ1 : 1 - 1.4e-17 ≤ ρ) (ρ2 : ρ ≤ 1 - 1.3e-17)
    (hρ : Gen.geodesic.radians az * ρ = az * (π / 180)) (hT : Gen.geodesic.degrees T * (π / 180) = T * ρ) (s0 : 0 < s)
    (hX : X = s * sin (Gen.geodesic.radians az)) (hY : Y = s * cos (Gen.geodesic.radians az)) (arg : T = Complex.arg ⟨Y, X⟩) :
    Gen.geodesic.degrees T = az ∨ (Y < 0 ∧ |X| < 1e-16 * |Y|) ∧ |sin (Gen.geodesic.degrees T * (π / 180))| ≤ 1e-16 ∧
      0 < cos (az * (π / 180)) * cos (Gen.geodesic.degrees T * (π / 180)) := by
  have pp := pi_gt_three
  have p2 := pi_lt_d2
  have ρ0 : 0 < ρ := by norm_num at ρ1; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = Gen.geodesic.radians az := ⟨_, rfl⟩
  rw [← hR] at hρ hX hY
  by_cases c : -π < R ∧ R ≤ π
  · left
    have : T = R := by rw [arg]; exact arg_of s0 hY hX c.1 c.2
    rw [this, hR, PaAeqd.deg_rad]
  right
  have Rb : |R| ≤ π + 5e-17 := by
    have h1 : |R| * ρ ≤ π := by
      rw [← abs_of_pos ρ0, ← abs_mul, hρ, abs_mul, abs_of_pos (show 0 < π / 180 by positivity)]
      have : |az| ≤ 180 := abs_le.mpr ⟨r1.le, r2⟩
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ π / 180 by positivity)
      linarith
    by_contra z
    have h2 := mul_lt_mul_of_pos_right (not_le.mp z) ρ0
    have h3 := mul_le_mul_of_nonneg_left ρ1 (show 0 ≤ π + 5e-17 by positivity)
    norm_num at h1 h2 h3 p2
    linarith
  have Ra : π ≤ |R| := by
    by_contra z
    have := abs_lt.mp (not_le.mp z)
    exact c ⟨this.1, this.2.le⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |R| - π := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ ∧ δ ≤ 5e-17 := ⟨by linarith, by linarith⟩
  have sR : |sin R| ≤ 5e-17 := by
    have : |sin R| = |sin δ| := by
      rw [hδ, sin_sub_pi, abs_neg]
      rcases abs_choice R with w | w <;> rw [w]
      rw [sin_neg, abs_neg]
    rw [this]
    exact abs_sin_le_abs.trans (by rw [abs_of_nonneg δ0.1]; exact δ0.2)
  have cR : cos R ≤ -(99 / 100) := by
    have : cos R = -cos δ := by rw [hδ, cos_sub_pi, neg_neg, cos_abs]
    rw [this]
    have := one_sub_sq_div_two_le_cos (x := δ)
    have : δ ^ 2 ≤ (5e-17) ^ 2 := by gcongr <;> linarith [δ0.1, δ0.2]
    norm_num at this
    linarith
  have Y0 : Y < 0 := by rw [hY]; exact mul_neg_of_pos_of_neg s0 (by linarith)
  have pol : cos T = cos R ∧ sin T = sin R := by
    have q : √(Y ^ 2 + X ^ 2) = s := by
      rw [hX, hY, show (s * cos R) ^ 2 + (s * sin R) ^ 2 = s ^ 2 by linear_combination s ^ 2 * sin_sq_add_cos_sq R, sqrt_sq s0.le]
    obtain ⟨a1, a2⟩ := X3Geodesic.x3_t_atan X Y (Or.inl Y0.ne)
    rw [num_atan2, ← arg, q] at a1 a2
    rw [a1, a2, hX, hY]
    exact ⟨by field_simp, by field_simp⟩
  have Tb : |T| ≤ π := by rw [arg]; exact Complex.abs_arg_le_pi _
  have hair (v : ℝ) (h : |v| ≤ 32 / 10) : |v * ρ - v| ≤ 4.5e-17 := by
    have : v * ρ - v = -(v * (1 - ρ)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 1 - ρ by norm_num at ρ2; linarith)]
    calc _ ≤ 32 / 10 * 1.4e-17 := mul_le_mul h (by linarith) (by norm_num at ρ2; linarith) (by norm_num)
      _ ≤ _ := by norm_num
  have hT1 := hair T (by linarith)
  have hR1 := hair R (by norm_num at Rb; linarith)
  refine ⟨⟨Y0, ?_⟩, ?_, ?_⟩
  · rw [hX, hY, abs_mul, abs_mul, abs_of_pos s0, abs_of_neg (show cos R < 0 by linarith)]
    have h1 := mul_le_mul_of_nonneg_left sR s0.le
    have h2 := mul_le_mul_of_nonneg_left cR s0.le
    norm_num at h1 ⊢; linarith
  · rw [hT]
    have h1 := abs_sub_abs_le_abs_sub (sin (T * ρ)) (sin T)
    have h2 := (abs_sin_sub_sin_le (T * ρ) T).trans hT1
    rw [pol.2] at h1 h2
    norm_num at h2 sR ⊢; linarith
  · rw [hT, ← hρ]
    have h1 := (abs_le.mp ((abs_cos_sub_cos_le (T * ρ) T).trans hT1)).2
    have h2 := (abs_le.mp ((abs_cos_sub_cos_le (R * ρ) R).trans hR1)).2
    rw [pol.1] at h1
    norm_num at h1 h2
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

open Gen.geodesic (degrees ang_diff) in
set_option maxHeartbeats 2000000 in
/-- **`+proj=aeqd` on an ellipsoid, centre off the poles, there and back.** For a step built without `+guam`, `|lat_0|` at least `1e-10` rad from
90°, a flattening from 0 to 1/100 and every accepted longitude, whatever `+lon_wrap` and `+over`: a place drawn at least `1e-10` half-axes from the
centre comes back, height and time exactly, latitude within `521 n^7 + 5e-14 f + 2.2e-16` rad, and longitude, by whole turns, within `r + (255 n^7 +
2e-13 f + 3e-16) / cos(latitude)` rad. `r` is `1.8e-15` unless the solver of the inverse geodesic gave up on its residual (bracket closed or 83
rounds); then `r` is that residual. Conditions on the place: not within about `1e-14` rad of a pole (`wide`), not at the longitude `180 *
0.017453292519943296` from the centre, which is just over `π` (`anti`), if the centre and the place are on the equator, not beyond `π (1 - f)`
(`equator`), if the solver takes the line for a short one, not more than `3.1` rad of longitude away (`short`), and, if the longitude is not that of
the centre, not drawn within `1e-16` rad of the axis due south (`south`). -/
theorem z6_aeqd_back (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (flat : f.earth.f ≤ 1 / 100) (hg : f.geoc = false)
    (ob : 1e-10 ≤ |(|f.phi0| - π / 2)|) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hl : Z4Half f c.x)
    (far : 1.0e-10 ≤ √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (wide : 32000 * f.earth.n' ^ 7 + 4e-12 * f.earth.f + 2.1e-14 ≤ cos c.y) (anti : |z3_lam f c.x| ≠ Gen.geodesic.radians 180)
    (equator : f.phi0 = 0 → c.y = 0 → f.earth.f * π ≤ π - |z3_lam f c.x|)
    (short : ShortLine (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 →
        |z3_lam f c.x| ≤ 3.1)
    (south : z3_lam f c.x = 0 ∨ 0 ≤ (f.to_meter * d.y - f.y0) * f.earth.ra ∨
      1e-16 * |(f.to_meter * d.y - f.y0) * f.earth.ra| ≤ |(f.to_meter * d.x - f.x0) * f.earth.ra|)
    (ok : st.forward c = .ok d) :
    ∃ (x' y' r : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := y' } ∧
      |y' - c.y| ≤ 521 * f.earth.n' ^ 7 + 5e-14 * f.earth.f + 2.2e-16 ∧
      (r = 1.8e-15 ∨ GaveUp (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 ∧
        r = (1 + 2e-16) * |missed (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) 0 (degrees c.y) (degrees (z3_lam f c.x))|) ∧
      |x' - (c.x + 2 * π * k)| ≤ r + (255 * f.earth.n' ^ 7 + 2e-13 * f.earth.f + 3e-16) / cos c.y ∧ (f.over = false → |x'| < π + 1.0e-12) := by
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, gu, ph, -, -, hG⟩ := z6_aeqd_build params f st hgu hb hes hp
  have g := hG ob
  have pp := pi_gt_three
  have p2 := pi_lt_d2
  have ra : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have dr := z4_drawn f ra hu hr hg _ c d hy ok
  have nn : f.earth.n' = f.earth.f / (2 - f.earth.f) := v.n
  have f0 := v.f0
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = f.earth.f := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Gen.geodesic.Geodesic.unit fl := ⟨_, rfl⟩
  have gE : o.geodesic = some E := by rw [hE, hfl]; exact g
  rw [nn] at wide ⊢
  rw [← hfl] at flat wide equator short f0 ⊢
  rw [← hE] at short ⊢
  have hf1 : |fl| ≤ 1 / 100 := by rw [abs_of_nonneg f0]; exact flat
  have abn : |fl / (2 - fl)| = fl / (2 - fl) := abs_of_nonneg (div_nonneg f0 (by linarith))
  obtain ⟨hM, ga, gn, et⟩ := z6_geodesic_unit hf1
  rw [← hE] at hM ga gn et
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = z3_lam f c.x := ⟨_, rfl⟩
  have lamb : |lam| ≤ π + 1e-12 := by
    rw [hlam]
    by_cases ho : f.over = true
    · have h := hl ho
      have e : z3_lam f c.x = c.x - f.from_greenwich - f.lam0 := by simp [z3_lam, ho]
      rw [e]; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    · have e : z3_lam f c.x = Gen.angle.adjlon ((if π < |c.x| then Gen.angle.adjlon c.x else c.x) - f.from_greenwich - f.lam0) := by simp [z3_lam, ho]
      rw [e]
      have := (Gen.angle.adjlon_range ((if π < |c.x| then Gen.angle.adjlon c.x else c.x) - f.from_greenwich - f.lam0)).le
      norm_num at this ⊢; exact this
  obtain ⟨X, hX⟩ : ∃ X, X = (f.to_meter * d.x - f.x0) * f.earth.ra := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (f.to_meter * d.y - f.y0) * f.earth.ra := ⟨_, rfl⟩
  rw [← hX, ← hY] at dr far south
  rw [← hlam] at dr anti equator short south ⊢
  have E10 : (aeqd.EPS10 : ℝ) = 1e-10 := by unfold aeqd.EPS10; norm_num
  have hF : aeqd.Aeqd.forward_geodesic o E lam c.y = .ok (X, Y) := by
    have : aeqd.Aeqd.forward o lam c.y = .ok (X, Y) := dr
    unfold aeqd.Aeqd.forward at this
    simp only [gE, bind, Except.bind, pure, Except.pure] at this
    exact this
  have away : ¬ (|lam| < aeqd.EPS10 ∧ |c.y - o.phi0| < aeqd.EPS10) := by
    intro h
    unfold aeqd.Aeqd.forward_geodesic at hF
    num_at hF
    rw [if_pos h] at hF
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hF
    rw [← hF.1, ← hF.2] at far
    norm_num at far
  obtain ⟨s, az, there⟩ : ∃ s az, E.inverse (degrees o.phi0) 0 (degrees c.y) (degrees lam) = (s, az) := ⟨_, _, rfl⟩
  obtain ⟨x1, y1, ok1, h1, h2, h3⟩ := aeqd.Aeqd.pa_forward_geodesic o E lam c.y s az away there
  rw [hF] at ok1
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok1
  obtain ⟨rfl, rfl⟩ := ok1
  rw [h1, sqrt_sq_eq_abs] at far
  obtain ⟨ρ, ρ1, ρ2, hρ⟩ := z6_degree
  have ρ0 : 0 < ρ := by norm_num at ρ1; linarith
  have ρ3 : ρ ≤ 1 := by norm_num at ρ2; linarith
  rw [ph] at there away
  obtain ⟨a1, a2, -⟩ := z6_degrees_latitude hf1 hp ρ1 ρ2 (hρ f.phi0).1
  obtain ⟨b1, b2, b3⟩ := z6_degrees_latitude hf1 hy ρ1 ρ2 (hρ c.y).1
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = (ang_diff 0 (degrees lam)).1 := ⟨_, rfl⟩
  rw [← hdd] at short ⊢
  obtain ⟨d180, ⟨j, hj⟩, -⟩ := Gen.geodesic.ang_diff_spec 0 (degrees lam)
  rw [← hdd, sub_zero] at hj
  rw [← hdd] at d180
  have deg : (0 : ℝ) < π / 180 := by positivity
  have lonb (B : ℝ) (h : |lam| ≤ B * (π / 180)) : |degrees lam| ≤ B := by
    have e : |degrees lam| * (π / 180) = |lam| * ρ := by
      have := congrArg abs (hρ lam).1
      rwa [abs_mul, abs_mul, abs_of_pos deg, abs_of_pos ρ0] at this
    refine le_of_mul_le_mul_right (le_trans ?_ h) deg
    rw [e]
    exact mul_le_of_le_one_right (abs_nonneg _) ρ3
  have same (B : ℝ) (B1 : B < 180) (h : |lam| ≤ B * (π / 180)) : dd = degrees lam ∧ |dd| ≤ B := by
    have q := lonb B h
    have : j = 0 := by
      have h1 : |(360 * j : ℝ)| < 360 := by
        rw [show (360 * j : ℝ) = degrees lam - dd by linarith]
        exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360)] at h1
      have h2 : |(j : ℝ)| < 1 := by linarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast h2)
    rw [this] at hj
    have e : dd = degrees lam := by rw [hj]; push_cast; ring
    exact ⟨e, by rw [e]; exact q⟩
  have l181 : |degrees lam| ≤ 181 := lonb 181 (by norm_num at lamb; linarith)
  have d1 : |dd| < 180 := by
    refine lt_of_le_of_ne d180 fun h => anti ?_
    have j1 : |(j : ℝ)| < 2 := by
      have h1 : |(360 * j : ℝ)| ≤ 181 + 180 := by
        rw [show (360 * j : ℝ) = degrees lam - dd by linarith]
        exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360)] at h1
      linarith
    have j2 : |j| < 2 := by exact_mod_cast j1
    have q : |degrees lam| = 180 := by
      have e : degrees lam = dd + 360 * j := by linarith
      have l := abs_le.mp l181
      rw [abs_lt] at j2
      have cases : j = -1 ∨ j = 0 ∨ j = 1 := by omega
      rcases cases with w | w | w <;> rw [w] at e <;> push_cast at e <;> rcases abs_choice dd with u | u <;> rw [u] at h <;>
        first
          | (exfalso; linarith [l.1, l.2])
          | (rw [e, show dd = 180 by linarith]; norm_num)
          | (rw [e, show dd = -180 by linarith]; norm_num)
    rw [← q, ← PaAeqd.rad_deg |lam|]
    congr 1
    have w : (0 : ℝ) < Gen.geodesic.DEG_TO_RAD := by show (0 : ℝ) < 0.017453292519943296; norm_num
    show |lam| / Gen.geodesic.DEG_TO_RAD = |lam / Gen.geodesic.DEG_TO_RAD|
    rw [abs_div, abs_of_pos w]
  have zero (x : ℝ) (h : degrees x = 0) : x = 0 := by rw [← PaAeqd.rad_deg x, h]; exact zero_mul _
  have eq : degrees f.phi0 = 0 → degrees c.y = 0 → dd ≠ 0 ∧ (fl ≤ 0 ∨ fl * 180 ≤ 180 - |dd|) := by
    intro z1 z2
    have h := equator (zero _ z1) (zero _ z2)
    by_cases fz : fl = 0
    · exact absurd (by rw [v.es_f, ← hfl, fz]; ring) hes
    have fp : 0 < fl := lt_of_le_of_ne f0 (Ne.symm fz)
    obtain ⟨e, b⟩ := same (180 - fl * 180) (by linarith) (by linarith)
    refine ⟨fun z => away ?_, Or.inr (by linarith)⟩
    rw [zero lam (by rw [← e]; exact z), zero _ z1, zero _ z2, E10]
    norm_num
  have sh : ShortLine E (degrees f.phi0) (degrees c.y) dd → |dd| ≤ 178 := fun h => by
    have q := short h
    have pd := pi_gt_d2
    exact (same 178 (by norm_num) (by norm_num at q pd; linarith)).2
  have wide' : 32000 * |fl / (2 - fl)| ^ 7 + 4e-12 * |fl| + 2.1e-14 ≤ cos (degrees c.y * (π / 180)) := by
    rw [abn, abs_of_nonneg f0]; exact wide.trans b3
  have key := fun az' la lo turn again => z6_direct_undoes_inverse E 1 fl hM ga gn et one_pos hf1 (degrees f.phi0) 0 (degrees c.y) (degrees lam) dd
    a1 b1 a2 b2 hdd.symm d1 eq sh wide' s az az' la lo there turn again
  have s0 : 0 < s := by
    have h := (key az _ _ (Or.inl rfl) rfl).1
    rw [abs_of_nonneg h] at far
    norm_num at far; linarith
  rw [abs_of_pos s0] at far
  obtain ⟨T, hT⟩ : ∃ T, T = Complex.arg ⟨Y, X⟩ := ⟨_, rfl⟩
  have range : -180 < az ∧ az ≤ 180 := by
    have e : az = (E.inverse (degrees f.phi0) 0 (degrees c.y) (degrees lam)).2 := by rw [there]
    rw [e]; exact z6_azimuth_range _ _
  have turn : degrees T = az ∨ dd = 0 ∧ |sin (degrees T * (π / 180))| ≤ 1e-16 ∧ 0 < cos (az * (π / 180)) * cos (degrees T * (π / 180)) := by
    rcases z6_azimuth_back range.1 range.2 ρ1 ρ2 (hρ az).2 (hρ T).1 s0 h2 h3 hT with h | ⟨⟨w1, w2⟩, w3, w4⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, w3, w4⟩
      have z := south.resolve_right (not_or.mpr ⟨not_le.mpr w1, not_le.mpr w2⟩)
      obtain ⟨e, -⟩ := same 1 (by norm_num) (by rw [z, abs_zero]; positivity)
      rw [e, z]; exact zero_div _
  obtain ⟨la, lo, again⟩ : ∃ la lo, E.direct (degrees f.phi0) 0 (degrees T) s = (la, lo) := ⟨_, _, rfl⟩
  obtain ⟨-, k1, r, k2, k3, k4⟩ := key _ la lo turn again
  have lo180 : |lo| ≤ 180 := by
    have h := z6_direct_range E (degrees f.phi0) 0 (degrees T) s (by rw [hM.flat]; norm_num at hf1 ⊢; exact hf1)
    rw [again] at h; exact h
  have back : aeqd.Aeqd.inverse_geodesic o E X Y = .ok (Gen.geodesic.radians lo, Gen.geodesic.radians la) := by
    have rad : √(X ^ 2 + Y ^ 2) = s := by rw [h1, sqrt_sq s0.le]
    have hs : aeqd.EPS10 ≤ s := by rw [E10]; norm_num at far ⊢; exact far
    unfold aeqd.Aeqd.inverse_geodesic
    num_goal
    rw [rad, ite_eq_right (not_lt.mpr hs), ← hT, ph]
    have z : (0.0 : ℝ) = 0 := by norm_num
    simp only [z, again]
  obtain ⟨x', k, e1, e2, -, e4⟩ := z6_back f ra hu hv hr hg _ c d hy ok (Gen.geodesic.radians lo) (Gen.geodesic.radians la) fun x y h => by
    rw [← hlam, dr] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    show aeqd.Aeqd.inverse o X Y = _
    unfold aeqd.Aeqd.inverse
    simp only [gE, back, bind, Except.bind, pure, Except.pure]
  rw [← hlam] at e2
  rw [abn, abs_of_nonneg f0] at k1 k4
  have n7 : 0 ≤ (fl / (2 - fl)) ^ 7 := pow_nonneg (div_nonneg f0 (by linarith)) 7
  have cp : 0 < cos c.y := lt_of_lt_of_le (by positivity) wide
  have undo (v w B : ℝ) (h : v * ρ = w) (hB : |w| ≤ B) : |v| ≤ (1 + 1.5e-17) * B := by
    have B0 := (abs_nonneg w).trans hB
    have h1 : |v| * ρ ≤ B := by rw [← abs_of_pos ρ0, ← abs_mul, h]; exact hB
    have h2 : 1 ≤ (1 + 1.5e-17) * ρ := by norm_num at ρ1 ⊢; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg v)
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 1.5e-17 by norm_num)
    linarith
  refine ⟨x', Gen.geodesic.radians la, if r = 8 * 2 ^ (-52 : ℤ) then 1.8e-15 else (1 + 2e-16) * r, k + k2, e1, ?_, ?_, ?_, e4⟩
  · refine (undo _ _ _ ?_ k1).trans (by norm_num; linarith)
    rw [sub_mul, (hρ la).2, ← (hρ c.y).1]; ring
  · by_cases w : r = 8 * 2 ^ (-52 : ℤ)
    · rw [if_pos w]; exact Or.inl rfl
    · rw [if_neg w]
      obtain ⟨u1, u2⟩ := k3.resolve_left w
      exact Or.inr ⟨u1, by rw [u2]⟩
  · obtain ⟨Z, hZ⟩ : ∃ Z, Z = (lo - degrees lam - 360 * k2) * (π / 180) := ⟨_, rfl⟩
    rw [← hZ] at k4
    have r0 : 0 ≤ r := by rcases k3 with h | ⟨-, h⟩ <;> rw [h] <;> positivity
    obtain ⟨B, hB⟩ : ∃ B, B = (254 * (fl / (2 - fl)) ^ 7 + 1e-13 * fl + 2e-16) / cos c.y := ⟨_, rfl⟩
    have k5 : |Z| ≤ r + B := by
      refine k4.trans (add_le_add le_rfl ?_)
      rw [hB]; exact div_le_div_of_nonneg_left (by positivity) cp b3
    have turns : |(k2 : ℝ)| ≤ 101 / 100 + |Z| := by
      have h1 : (360 * k2 : ℝ) = lo - degrees lam - Z * (180 / π) := by rw [hZ]; field_simp; ring
      have h2 : |(360 * k2 : ℝ)| ≤ 180 + 181 + |Z| * 60 := by
        rw [h1]
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add lo180 l181)) ?_)
        rw [abs_mul, abs_of_pos (show 0 < 180 / π by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [div_le_iff₀ pi_pos]; linarith
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360)] at h2
      linarith [abs_nonneg Z]
    have e : (x' - (c.x + 2 * π * ((k + k2 : ℤ) : ℝ))) * ρ = Z + 2 * π * (1 - ρ) * k2 := by
      have e3 : x' - (c.x + 2 * π * ((k + k2 : ℤ) : ℝ)) = Gen.geodesic.radians lo - lam - 2 * π * k2 := by push_cast; linarith
      rw [e3, hZ]
      linear_combination (hρ lo).2 + (hρ lam).1
    have sm : |2 * π * (1 - ρ) * (k2 : ℝ)| ≤ 8.82e-17 * (101 / 100 + |Z|) := by
      have h1 : 0 ≤ 1 - ρ := by linarith
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * π * (1 - ρ) by positivity)]
      refine mul_le_mul ?_ turns (abs_nonneg _) (by norm_num)
      calc _ ≤ 2 * 3.15 * 1.4e-17 := mul_le_mul (by linarith) (by linarith) h1 (by norm_num)
        _ ≤ _ := by norm_num
    have bound := undo _ _ _ e ((abs_add_le _ _).trans (add_le_add k5 (sm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl k5) (by norm_num)))))
    have B1 : (1 + 1.5e-17) * ((1 + 8.82e-17) * B + 8.82e-17 * (101 / 100)) ≤ (255 * (fl / (2 - fl)) ^ 7 + 2e-13 * fl + 3e-16) / cos c.y := by
      have e5 : (8.82e-17 : ℝ) * (101 / 100) ≤ 8.95e-17 / cos c.y := by
        rw [le_div_iff₀ cp]
        have := cos_le_one c.y
        norm_num at this ⊢; linarith
      have e6 : (1 + 1.5e-17) * ((1 + 8.82e-17) * B + 8.95e-17 / cos c.y) =
          ((1 + 1.5e-17) * ((1 + 8.82e-17) * (254 * (fl / (2 - fl)) ^ 7 + 1e-13 * fl + 2e-16) + 8.95e-17)) / cos c.y := by rw [hB]; ring
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl e5) (by norm_num)).trans (e6.le.trans (div_le_div_of_nonneg_right ?_ cp.le))
      norm_num; linarith
    have R1 : (1 + 1.5e-17) * (1 + 8.82e-17) * r ≤ if r = 8 * 2 ^ (-52 : ℤ) then 1.8e-15 else (1 + 2e-16) * r := by
      split_ifs with w
      · rw [w]; norm_num
      · exact mul_le_mul_of_nonneg_right (by norm_num) r0
    refine bound.trans ?_
    linarith

end ProjModel.Gen.projections
