import ProjProofs.Core.GeodSeries
import ProjProofs.Core.AreaAngles
import ProjProofs.Projections.Z6Aeqd
import ProjProofs.Projections.Z6GeodInverseX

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

/-- The degree of PROJ is the degree. -/
theorem z6_degree (x : ℝ) : Gen.geodesic.degrees x * (π / 180) = x ∧ Gen.geodesic.radians x = x * (π / 180) :=
  ⟨by have := PaAeqd.rad_deg x; rwa [Gen.geodesic.radians_near_pi] at this, Gen.geodesic.radians_near_pi x⟩

theorem z6_degrees_latitude {f y : ℝ} (hf : |f| ≤ 1 / 100) (hy : |y| ≤ π / 2) (c0 : 2e-154 ≤ cos y) :
    |Gen.geodesic.degrees y| ≤ 90 ∧ (Gen.geodesic.tiny : ℝ) ≤ X3Geodesic.cosReduced (1 - f) (Gen.geodesic.degrees y) := by
  have pp := pi_pos
  have hd := (z6_degree y).1
  constructor
  · have h : |Gen.geodesic.degrees y| * (π / 180) ≤ 90 * (π / 180) := by
      rw [← abs_of_pos (show 0 < π / 180 by positivity), ← abs_mul, hd, abs_of_pos (show 0 < π / 180 by positivity)]
      linarith
    exact le_of_mul_le_mul_right h (by positivity)
  · unfold X3Geodesic.cosReduced
    rw [hd]
    have f0 := abs_le.mp hf
    have den : √(cos y ^ 2 + ((1 - f) * sin y) ^ 2) ≤ 101 / 100 := by
      refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h1 : (1 - f) ^ 2 ≤ (101 / 100) ^ 2 := by gcongr <;> linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (sin y))
      rw [mul_pow]
      norm_num at h2 ⊢
      linarith [sin_sq_add_cos_sq y, sq_nonneg (cos y)]
    have cp : 0 < cos y := lt_of_lt_of_le (by norm_num) c0
    have den0 : 0 < √(cos y ^ 2 + ((1 - f) * sin y) ^ 2) := sqrt_pos.mpr (by positivity)
    have t0 : (Gen.geodesic.tiny : ℝ) ≤ 1.5e-154 := by
      unfold Gen.geodesic.tiny
      exact sqrt_le_iff.mpr ⟨by norm_num, by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]⟩
    rw [le_div_iff₀ den0]
    have := mul_le_mul t0 den den0.le (by norm_num)
    norm_num at this c0 ⊢; linarith

/-- What the inverse of the map gives to `direct` is the azimuth of `inverse`. -/
theorem z6_azimuth_back {az s X Y : ℝ} (r1 : -180 < az) (r2 : az ≤ 180) (s0 : 0 < s) (hX : X = s * sin (Gen.geodesic.radians az))
    (hY : Y = s * cos (Gen.geodesic.radians az)) : Gen.geodesic.degrees (Complex.arg ⟨Y, X⟩) = az := by
  have e : Gen.geodesic.radians az = az * (π / 180) := (z6_degree az).2
  have dg : (0 : ℝ) < π / 180 := by positivity
  have q1 := mul_lt_mul_of_pos_right r1 dg
  have q2 := mul_le_mul_of_nonneg_right r2 dg.le
  have : Complex.arg ⟨Y, X⟩ = Gen.geodesic.radians az := arg_of s0 hY hX (by rw [e]; linarith) (by rw [e]; linarith)
  rw [this, PaAeqd.deg_rad]

/-- What `direct` answers over the answer of `inverse`, in radians, from a centre off the poles to a place off the poles or at one. -/
theorem z6_place_back {fl φ0 y lam dd N s az : ℝ} {E : Gen.geodesic.Geodesic ℝ} (hE : E = Gen.geodesic.Geodesic.unit fl) (f0 : 0 ≤ fl)
    (flat : fl ≤ 1 / 100) (hN : N = (fl / (2 - fl)) ^ 7) (hp : |φ0| ≤ π / 2) (off0 : 1e-11 ≤ cos φ0) (hy : |y| ≤ π / 2)
    (off : |y| = π / 2 ∨ 2e-154 ≤ cos y) (hdd : dd = (Gen.geodesic.ang_diff 0 (Gen.geodesic.degrees lam)).1)
    (short : ShortLine E (Gen.geodesic.degrees φ0) (Gen.geodesic.degrees y) dd → |dd| ≤ 180 * (1 - 1e-16) ∨ |dd| = 180)
    (there : E.inverse (Gen.geodesic.degrees φ0) 0 (Gen.geodesic.degrees y) (Gen.geodesic.degrees lam) = (s, az)) (la lo : ℝ)
    (again : E.direct (Gen.geodesic.degrees φ0) 0 az s = (la, lo)) :
    0 ≤ s ∧
      |(la - Gen.geodesic.degrees y) * (π / 180)| ≤ 795 * N + 4e-14 * fl + 1e-89 ∧
      (32000 * N + 4e-12 * fl + 1e-87 ≤ cos y → |(la - Gen.geodesic.degrees y) * (π / 180)| ≤ 395 * N + 4e-14 * fl + 1e-89) ∧
      ∃ (r : ℝ) (k : ℤ), 0 ≤ r ∧ (r ≤ 8 * 2 ^ (-52 : ℤ) ∨ GaveUp E (Gen.geodesic.degrees φ0) (Gen.geodesic.degrees y) dd ∧
          r = |missed E (Gen.geodesic.degrees φ0) 0 (Gen.geodesic.degrees y) (Gen.geodesic.degrees lam)|) ∧
        (∀ S, S = max |sin φ0| |sin y| → 1.1e-12 ≤ S → r ≤ 7.5e-8 / √S) ∧
        (32000 * N + 4e-12 * fl + 1e-87 ≤ cos y → |(lo - Gen.geodesic.degrees lam - 360 * k) * (π / 180)| ≤ r +
            (254 * N + 1e-13 * fl + 1e-90) / cos y) ∧
        |(lo - Gen.geodesic.degrees lam - 360 * k) * (π / 180)| * cos y ≤ r * cos y + (101000 * N + 1.3e-11 * fl + 4e-87) := by
  have pp := pi_gt_three
  have hf1 : |fl| ≤ 1 / 100 := by rw [abs_of_nonneg f0]; exact flat
  have abn : |fl / (2 - fl)| = fl / (2 - fl) := abs_of_nonneg (div_nonneg f0 (by linarith))
  obtain ⟨hM, ga, gn, et⟩ := z6_geodesic_unit hf1
  rw [← hE] at hM ga gn et
  have N0 : 0 ≤ N := by rw [hN]; exact pow_nonneg (div_nonneg f0 (by linarith)) 7
  obtain ⟨a1, a2⟩ := z6_degrees_latitude hf1 hp (le_trans (by norm_num) off0)
  have D1 := (z6_degree φ0).1
  have D2 := (z6_degree y).1
  have dg : (0 : ℝ) < π / 180 := by positivity
  rcases off with pole | off
  · have b1 : |Gen.geodesic.degrees y| = 90 := by
      refine mul_right_cancel₀ dg.ne' ?_
      rw [← abs_of_pos dg, ← abs_mul, abs_of_pos dg, D2, pole]; ring
    have c0 : cos y = 0 := by rw [← cos_abs, pole, cos_pi_div_two]
    have a3 : |Gen.geodesic.degrees φ0| < 90 := by
      refine lt_of_le_of_ne a1 fun h => ?_
      have : |φ0| = π / 2 := by rw [← D1, abs_mul, h, abs_of_pos dg]; ring
      rw [← cos_abs, this, cos_pi_div_two] at off0; norm_num at off0
    have a4 : 1e-20 ≤ X3Geodesic.cosReduced (1 - fl) (Gen.geodesic.degrees φ0) := by
      unfold X3Geodesic.cosReduced
      rw [D1]
      have cp : 0 < cos φ0 := lt_of_lt_of_le (by norm_num) off0
      rw [le_div_iff₀ (sqrt_pos.mpr (by positivity))]
      have den : √(cos φ0 ^ 2 + ((1 - fl) * sin φ0) ^ 2) ≤ 1 := by
        refine sqrt_le_one.mpr ?_
        have h1 : (1 - fl) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (sin φ0))
        rw [mul_pow]; linarith [sin_sq_add_cos_sq φ0]
      have := mul_le_mul_of_nonneg_left den (show (0 : ℝ) ≤ 1e-20 by norm_num)
      norm_num at off0 this ⊢; linarith
    obtain ⟨m1, m2⟩ := z6_pole_there_and_back E 1 fl hM gn one_pos hf1 (Gen.geodesic.degrees φ0) 0 (Gen.geodesic.degrees y)
        (Gen.geodesic.degrees lam) a3 b1 a4 s az la lo there again
    rw [abn, ← hN] at m2
    rw [c0]
    have no : ¬ 32000 * N + 4e-12 * fl + 1e-87 ≤ 0 := by rw [not_le]; positivity
    refine ⟨m1, m2.trans (by linarith), fun h => absurd h no, 0, 0, le_rfl, Or.inl (by positivity), fun S _ _ => by positivity,
      fun h => absurd h no, ?_⟩
    rw [mul_zero, mul_zero, zero_add]; positivity
  · obtain ⟨b1, b2⟩ := z6_degrees_latitude hf1 hy off
    have key := z6_inverse_then_direct E 1 fl hM ga gn et one_pos hf1 (Gen.geodesic.degrees φ0) 0 (Gen.geodesic.degrees y)
        (Gen.geodesic.degrees lam) dd
      a1 b1 a2 b2 hdd.symm (fun _ => Or.inl f0) short s az la lo there again
    simpa only [D1, D2, abn, abs_of_nonneg f0, ← hN] using key

open Gen.geodesic (degrees ang_diff) in
set_option maxHeartbeats 2000000 in
/-- **`+proj=aeqd` on an ellipsoid, centre off the poles, there and back, near the poles too.** For a step built without `+guam`, `|lat_0|` at least
`1e-10` rad from 90°, a flattening `f` from 0 to 1/100 and every accepted longitude, whatever `+lon_wrap` and `+over`: a place drawn at least
`1e-10` half-axes from the centre comes back, height and time exactly, the latitude within `795 n^7 + 4e-14 f + 1e-89` rad (395 in the place of 795
off the poles by more than the limit below), and the longitude, by whole turns, so that the gap times the cosine of the latitude is at most `r cos +
101000 n^7 + 1.3e-11 f + 4e-87` rad; off the poles by more than `32000 n^7 + 4e-12 f + 1e-87`, the gap itself is at most `r + (254 n^7 + 1e-13 f +
1e-90) / cos`. `r` is at most `8 * 2^-52`, that is `1.8e-15`, unless the solver of the inverse geodesic gave up on its residual (bracket closed or
83 rounds); then `r` is that residual, and it is at most `7.5e-8 / √S` when `S`, the larger of
the sines of the two latitudes, is at least `1.1e-12`. Conditions on the place: it is at a pole, or not within `2e-154` rad of it (`off`), and if
the solver takes the line for a short one, its longitude from the centre is not between `180 (1 - 1e-16)` and 180 degrees (`short`). Every longitude
is covered, the opposite meridian and the equator beyond `π (1 - f)` included. -/
theorem z6_aeqd_there_and_back (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (flat : f.earth.f ≤ 1 / 100) (hg : f.geoc = false)
    (ob : 1e-10 ≤ |(|f.phi0| - π / 2)|) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hl : Z4Half f c.x) (hes : f.earth.es ≠ 0)
    (far : 1.0e-10 ≤ √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (off : |c.y| = π / 2 ∨ 2e-154 ≤ cos c.y)
    (short : ShortLine (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 →
        |(ang_diff 0 (degrees (z3_lam f c.x))).1| ≤ 180 * (1 - 1e-16) ∨ |(ang_diff 0 (degrees (z3_lam f c.x))).1| = 180)
    (ok : st.forward c = .ok d) :
    ∃ (x' y' r : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := y' } ∧
      |y' - c.y| ≤ 795 * f.earth.n' ^ 7 + 4e-14 * f.earth.f + 1e-89 ∧
      (32000 * f.earth.n' ^ 7 + 4e-12 * f.earth.f + 1e-87 ≤ cos c.y → |y' - c.y| ≤ 395 * f.earth.n' ^ 7 + 4e-14 * f.earth.f + 1e-89) ∧
      0 ≤ r ∧
      (r ≤ 8 * 2 ^ (-52 : ℤ) ∨ GaveUp (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 ∧
        r = |missed (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) 0 (degrees c.y) (degrees (z3_lam f c.x))|) ∧
      (∀ S, S = max |sin f.phi0| |sin c.y| → 1.1e-12 ≤ S → r ≤ 7.5e-8 / √S) ∧
      (32000 * f.earth.n' ^ 7 + 4e-12 * f.earth.f + 1e-87 ≤ cos c.y →
        |x' - (c.x + 2 * π * k)| ≤ r + (254 * f.earth.n' ^ 7 + 1e-13 * f.earth.f + 1e-90) / cos c.y) ∧
      |x' - (c.x + 2 * π * k)| * cos c.y ≤ r * cos c.y + (101000 * f.earth.n' ^ 7 + 1.3e-11 * f.earth.f + 4e-87) ∧
      (f.over = false → |x'| < π + 1.0e-12) := by
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, gu, ph, -, -, hG⟩ := z6_aeqd_build params f st hgu hb hes hp
  have g := hG ob
  have pp := pi_gt_three
  have ra : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have dr := z4_drawn f ra hu hr hg _ c d hy ok
  have nn : f.earth.n' = f.earth.f / (2 - f.earth.f) := v.n
  have f0 := v.f0
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = f.earth.f := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Gen.geodesic.Geodesic.unit fl := ⟨_, rfl⟩
  have gE : o.geodesic = some E := by rw [hE, hfl]; exact g
  rw [nn]
  rw [← hfl] at flat short f0 ⊢
  rw [← hE] at short ⊢
  have hf1 : |fl| ≤ 1 / 100 := by rw [abs_of_nonneg f0]; exact flat
  have abn : |fl / (2 - fl)| = fl / (2 - fl) := abs_of_nonneg (div_nonneg f0 (by linarith))
  obtain ⟨hM, ga, gn, et⟩ := z6_geodesic_unit hf1
  rw [← hE] at hM ga gn et
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = z3_lam f c.x := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (f.to_meter * d.x - f.x0) * f.earth.ra := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (f.to_meter * d.y - f.y0) * f.earth.ra := ⟨_, rfl⟩
  rw [← hX, ← hY] at dr far
  rw [← hlam] at dr short ⊢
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
  rw [ph] at there away
  have off0 : 1e-11 ≤ cos f.phi0 := by
    have q : 1e-10 ≤ π / 2 - |f.phi0| := by rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at ob
    rw [← cos_abs, ← sin_pi_div_two_sub]
    have b := mul_le_sin (show 0 ≤ π / 2 - |f.phi0| by norm_num at q; linarith) (by linarith [abs_nonneg f.phi0])
    refine le_trans ?_ b
    have h2 : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_four]
    have := mul_le_mul h2 q (by norm_num) (by positivity)
    refine le_trans ?_ this
    norm_num
  obtain ⟨a1, a2⟩ := z6_degrees_latitude hf1 hp (le_trans (by norm_num) off0)
  have D1 := (z6_degree f.phi0).1
  have D2 := (z6_degree c.y).1
  have D3 := (z6_degree lam).1
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = (ang_diff 0 (degrees lam)).1 := ⟨_, rfl⟩
  rw [← hdd] at short ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = (fl / (2 - fl)) ^ 7 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact pow_nonneg (div_nonneg f0 (by linarith)) 7
  have dg : (0 : ℝ) < π / 180 := by positivity
  have key := z6_place_back hE f0 flat hN hp off0 hy off hdd short there
  rw [← hN]
  have s0 : 0 < s := by
    have h := (key _ _ rfl).1
    rw [abs_of_nonneg h] at far
    norm_num at far; linarith
  rw [abs_of_pos s0] at far
  have range : -180 < az ∧ az ≤ 180 := by
    have e : az = (E.inverse (degrees f.phi0) 0 (degrees c.y) (degrees lam)).2 := by rw [there]
    rw [e]; exact z6_azimuth_range _ _
  have turn := z6_azimuth_back range.1 range.2 s0 h2 h3
  obtain ⟨la, lo, again⟩ : ∃ la lo, E.direct (degrees f.phi0) 0 az s = (la, lo) := ⟨_, _, rfl⟩
  obtain ⟨-, k1, k1', r, k2, r0, k3, k4, k5, k6⟩ := key la lo again
  have back : aeqd.Aeqd.inverse_geodesic o E X Y = .ok (Gen.geodesic.radians lo, Gen.geodesic.radians la) := by
    have rad : √(X ^ 2 + Y ^ 2) = s := by rw [h1, sqrt_sq s0.le]
    have hs : aeqd.EPS10 ≤ s := by rw [E10]; norm_num at far ⊢; exact far
    unfold aeqd.Aeqd.inverse_geodesic
    num_goal
    rw [rad, ite_eq_right (not_lt.mpr hs), turn, ph]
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
  have gap : x' - (c.x + 2 * π * ((k + k2 : ℤ) : ℝ)) = (lo - degrees lam - 360 * k2) * (π / 180) := by
    rw [(z6_degree lo).2] at e2
    push_cast
    linear_combination e2 + D3
  refine ⟨x', Gen.geodesic.radians la, r, k + k2, e1, ?_, ?_, r0, k3, k4, ?_, ?_, e4⟩
  · rw [(z6_degree la).2, show la * (π / 180) - c.y = (la - degrees c.y) * (π / 180) by linear_combination D2]; exact k1
  · rw [(z6_degree la).2, show la * (π / 180) - c.y = (la - degrees c.y) * (π / 180) by linear_combination D2]; exact k1'
  · intro w; rw [gap]; exact k5 w
  · rw [gap]; exact k6

open Gen.geodesic (degrees ang_diff) in
/-- **`+proj=aeqd` on an ellipsoid, centre off the poles, there and back.** For a step built without `+guam`, `|lat_0|` at least `1e-10` rad from
90°, a flattening from 0 to 1/100 and every accepted longitude, whatever `+lon_wrap` and `+over`: a place drawn at least `1e-10` half-axes from the
centre comes back, height and time exactly, latitude within `395 n^7 + 4e-14 f + 1e-89` rad, and longitude, by whole turns, within `r + (254 n^7 +
1e-13 f + 1e-90) / cos(latitude)` rad. `r` is at most `1.8e-15` unless the solver of the inverse geodesic gave up on its residual (bracket closed or
83 rounds); then `r` is that residual, at most `7.5e-8 / √S` when `S`, the larger of the sines
of the two latitudes, is at least `1.1e-12`. Conditions on the place: not within `32000 n^7 + 4e-12 f + 1e-87` rad of a pole, which is `1.4e-14` on
the Earth (`wide`), and if the solver takes the line for a short one, its longitude from the centre is not between `180 (1 - 1e-16)` and 180 degrees
(`short`). -/
theorem z6_aeqd_back (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (flat : f.earth.f ≤ 1 / 100) (hg : f.geoc = false)
    (ob : 1e-10 ≤ |(|f.phi0| - π / 2)|) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hl : Z4Half f c.x)
    (far : 1.0e-10 ≤ √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (wide : 32000 * f.earth.n' ^ 7 + 4e-12 * f.earth.f + 1e-87 ≤ cos c.y)
    (short : ShortLine (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 →
        |(ang_diff 0 (degrees (z3_lam f c.x))).1| ≤ 180 * (1 - 1e-16) ∨ |(ang_diff 0 (degrees (z3_lam f c.x))).1| = 180)
    (ok : st.forward c = .ok d) :
    ∃ (x' y' r : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := y' } ∧
      |y' - c.y| ≤ 395 * f.earth.n' ^ 7 + 4e-14 * f.earth.f + 1e-89 ∧
      0 ≤ r ∧
      (r ≤ 8 * 2 ^ (-52 : ℤ) ∨ GaveUp (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 ∧
        r = |missed (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) 0 (degrees c.y) (degrees (z3_lam f c.x))|) ∧
      (∀ S, S = max |sin f.phi0| |sin c.y| → 1.1e-12 ≤ S → r ≤ 7.5e-8 / √S) ∧
      |x' - (c.x + 2 * π * k)| ≤ r + (254 * f.earth.n' ^ 7 + 1e-13 * f.earth.f + 1e-90) / cos c.y ∧ (f.over = false → |x'| < π + 1.0e-12) := by
  obtain ⟨v, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  have f0 := v.f0
  have nn : f.earth.n' = f.earth.f / (2 - f.earth.f) := v.n
  have n0 : 0 ≤ f.earth.n' := by rw [nn]; exact div_nonneg f0 (by linarith)
  have n7 : 0 ≤ f.earth.n' ^ 7 := pow_nonneg n0 7
  have off : 2e-154 ≤ cos c.y := le_trans (by norm_num; linarith) wide
  obtain ⟨x', y', r, k, h1, -, h2, h3, h4, h5, h6, -, h7⟩ :=
    z6_aeqd_there_and_back params f st hf hgu hb flat hg ob c d hy hl hes far (Or.inr off) short ok
  exact ⟨x', y', r, k, h1, h2 wide, h3, h4, h5, h6 wide, h7⟩

/-- **Beside the centre, `+proj=aeqd` on an ellipsoid answers the centre.** With the same step, a place drawn under `1e-10` half-axes from the
centre comes back at the latitude of the centre and, by whole turns, at its longitude: the gap is the distance to the centre itself. If the place is
within `1e-10` rad of the centre in latitude and in longitude, it is drawn so. -/
theorem z6_aeqd_back_centre (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (hg : f.geoc = false)
    (ob : 1e-10 ≤ |(|f.phi0| - π / 2)|) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (near : √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2) < 1.0e-10 ∨
      |z3_lam f c.x| < 1e-10 ∧ |c.y - f.phi0| < 1e-10)
    (ok : st.forward c = .ok d) :
    ∃ (x' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := f.phi0 } ∧ x' = c.x - z3_lam f c.x + 2 * π * k := by
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, gu, ph, -, -, hG⟩ := z6_aeqd_build params f st hgu hb hes hp
  have g := hG ob
  have ra : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have dr := z4_drawn f ra hu hr hg _ c d hy ok
  obtain ⟨E, hE⟩ : ∃ E, E = Gen.geodesic.Geodesic.unit f.earth.f := ⟨_, rfl⟩
  have gE : o.geodesic = some E := by rw [hE]; exact g
  obtain ⟨X, hX⟩ : ∃ X, X = (f.to_meter * d.x - f.x0) * f.earth.ra := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (f.to_meter * d.y - f.y0) * f.earth.ra := ⟨_, rfl⟩
  rw [← hX, ← hY] at dr near
  have E10 : (aeqd.EPS10 : ℝ) = 1e-10 := by unfold aeqd.EPS10; norm_num
  have small : √(X ^ 2 + Y ^ 2) < 1e-10 := by
    rcases near with h | h
    · norm_num at h ⊢; exact h
    · have hF : aeqd.Aeqd.forward_geodesic o E (z3_lam f c.x) c.y = .ok (X, Y) := by
        have : aeqd.Aeqd.forward o (z3_lam f c.x) c.y = .ok (X, Y) := dr
        unfold aeqd.Aeqd.forward at this
        simp only [gE, bind, Except.bind, pure, Except.pure] at this
        exact this
      unfold aeqd.Aeqd.forward_geodesic at hF
      num_at hF
      rw [if_pos (by rw [E10, ph]; exact h)] at hF
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hF
      rw [← hF.1, ← hF.2]; norm_num
  have back : aeqd.Aeqd.inverse_geodesic o E X Y = .ok (0, f.phi0) := by
    unfold aeqd.Aeqd.inverse_geodesic
    num_goal
    rw [if_pos (by rw [E10]; exact small), ph]
  obtain ⟨x', k, e1, e2, -, -⟩ := z6_back f ra hu hv hr hg _ c d hy ok 0 f.phi0 fun x y h => by
    rw [dr] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    show aeqd.Aeqd.inverse o X Y = _
    unfold aeqd.Aeqd.inverse
    simp only [gE, back, bind, Except.bind, pure, Except.pure]
  exact ⟨x', k, e1, by linarith⟩

open Gen.geodesic (degrees ang_diff) in
set_option maxHeartbeats 1000000 in
/-- **The place that `+proj=aeqd` puts at the centre is near it.** With the same step and `|lat_0|` at least `2e-8` rad from 90°, a place drawn
under `1e-10` half-axes from the centre comes back at the centre, whose latitude is within `2e-10` rad of its own, and whose longitude is, by whole
turns, so that the gap times the cosine of the latitude is at most `r cos + 2e-10` rad. `r` is at most `8 * 2^-52`, unless the solver of the inverse
geodesic gave up on its residual; then `r` is that residual, at most `7.5e-8 / √S` when `S`, the larger of the sines of the two latitudes, is at
least `1.1e-12`. -/
theorem z6_aeqd_back_near (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (flat : f.earth.f ≤ 1 / 100) (hg : f.geoc = false)
    (ob : 2e-8 ≤ |(|f.phi0| - π / 2)|) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (near : √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2) < 1.0e-10)
    (off : |c.y| = π / 2 ∨ 2e-154 ≤ cos c.y)
    (short : ShortLine (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 →
        |(ang_diff 0 (degrees (z3_lam f c.x))).1| ≤ 180 * (1 - 1e-16) ∨ |(ang_diff 0 (degrees (z3_lam f c.x))).1| = 180)
    (ok : st.forward c = .ok d) :
    ∃ (x' r : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := f.phi0 } ∧ |f.phi0 - c.y| ≤ 2e-10 ∧ 0 ≤ r ∧
      (r ≤ 8 * 2 ^ (-52 : ℤ) ∨ GaveUp (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) (degrees c.y) (ang_diff 0 (degrees (z3_lam f c.x))).1 ∧
        r = |missed (Gen.geodesic.Geodesic.unit f.earth.f) (degrees f.phi0) 0 (degrees c.y) (degrees (z3_lam f c.x))|) ∧
      (∀ S, S = max |sin f.phi0| |sin c.y| → 1.1e-12 ≤ S → r ≤ 7.5e-8 / √S) ∧
      |x' - (c.x + 2 * π * k)| * cos c.y ≤ r * cos c.y + 2e-10 := by
  have ob1 : 1e-10 ≤ |(|f.phi0| - π / 2)| := le_trans (by norm_num) ob
  obtain ⟨x', k0, back, hx⟩ := z6_aeqd_back_centre params f st hf hgu hb hes hg ob1 c d hy (Or.inl near) ok
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, gu, ph, -, -, hG⟩ := z6_aeqd_build params f st hgu hb hes hp
  have g := hG ob1
  have pp := pi_gt_three
  have pl := pi_lt_four
  have ra : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have dr := z4_drawn f ra hu hr hg _ c d hy ok
  have f0 := v.f0
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = f.earth.f := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Gen.geodesic.Geodesic.unit fl := ⟨_, rfl⟩
  have gE : o.geodesic = some E := by rw [hE, hfl]; exact g
  rw [← hfl] at flat short f0 ⊢
  rw [← hE] at short ⊢
  have hf1 : |fl| ≤ 1 / 100 := by rw [abs_of_nonneg f0]; exact flat
  have abn : |fl / (2 - fl)| = fl / (2 - fl) := abs_of_nonneg (div_nonneg f0 (by linarith))
  obtain ⟨hM, -, -, -⟩ := z6_geodesic_unit hf1
  rw [← hE] at hM
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = z3_lam f c.x := ⟨_, rfl⟩
  rw [← hlam] at short hx ⊢
  have E10 : (aeqd.EPS10 : ℝ) = 1e-10 := by unfold aeqd.EPS10; norm_num
  have c1 : cos c.y ≤ 1 := cos_le_one _
  have cn : 0 ≤ cos c.y := cos_nonneg_of_mem_Icc (abs_le.mp hy)
  have gap (k : ℤ) : x' - (c.x + 2 * π * ((k0 + k : ℤ) : ℝ)) = -(lam + 2 * π * k) := by rw [hx]; push_cast; ring
  have r0 : (0 : ℝ) ≤ 8 * 2 ^ (-52 : ℤ) := by positivity
  by_cases box : |lam| < aeqd.EPS10 ∧ |c.y - o.phi0| < aeqd.EPS10
  · rw [ph, E10] at box
    refine ⟨x', 0, k0 + 0, back, ?_, le_rfl, Or.inl r0, fun S _ _ => by positivity, ?_⟩
    · rw [abs_sub_comm]; exact box.2.le.trans (by norm_num)
    · rw [gap 0, abs_neg, Int.cast_zero, mul_zero, add_zero, zero_mul, zero_add]
      exact (mul_le_of_le_one_right (abs_nonneg _) c1).trans (box.1.le.trans (by norm_num))
  obtain ⟨X, hX⟩ : ∃ X, X = (f.to_meter * d.x - f.x0) * f.earth.ra := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (f.to_meter * d.y - f.y0) * f.earth.ra := ⟨_, rfl⟩
  rw [← hX, ← hY] at dr near
  rw [← hlam] at dr
  have hF : aeqd.Aeqd.forward_geodesic o E lam c.y = .ok (X, Y) := by
    have : aeqd.Aeqd.forward o lam c.y = .ok (X, Y) := dr
    unfold aeqd.Aeqd.forward at this
    simp only [gE, bind, Except.bind, pure, Except.pure] at this
    exact this
  obtain ⟨s, az, there⟩ : ∃ s az, E.inverse (degrees o.phi0) 0 (degrees c.y) (degrees lam) = (s, az) := ⟨_, _, rfl⟩
  obtain ⟨x1, y1, ok1, h1, -, -⟩ := aeqd.Aeqd.pa_forward_geodesic o E lam c.y s az box there
  rw [hF] at ok1
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok1
  obtain ⟨rfl, rfl⟩ := ok1
  rw [h1, sqrt_sq_eq_abs] at near
  rw [ph] at there
  have off0 : 1.2e-8 ≤ cos f.phi0 := by
    have q : 2e-8 ≤ π / 2 - |f.phi0| := by rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at ob
    rw [← cos_abs, ← sin_pi_div_two_sub]
    have b := mul_le_sin (show 0 ≤ π / 2 - |f.phi0| by norm_num at q; linarith) (by linarith [abs_nonneg f.phi0])
    refine le_trans ?_ b
    have h2 : 6 / 10 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_d2]
    have := mul_le_mul h2 q (by norm_num) (by positivity)
    refine le_trans ?_ this
    norm_num
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = (ang_diff 0 (degrees lam)).1 := ⟨_, rfl⟩
  rw [← hdd] at short ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = (fl / (2 - fl)) ^ 7 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact pow_nonneg (div_nonneg f0 (by linarith)) 7
  have N1 : N ≤ 1e-16 := by
    have q : fl / (2 - fl) ≤ 1 / 199 := by rw [div_le_iff₀ (by linarith)]; linarith
    have : N ≤ (1 / 199) ^ 7 := by rw [hN]; exact pow_le_pow_left₀ (div_nonneg f0 (by linarith)) q 7
    norm_num at this ⊢; linarith
  obtain ⟨la, lo, again⟩ : ∃ la lo, E.direct (degrees f.phi0) 0 az s = (la, lo) := ⟨_, _, rfl⟩
  obtain ⟨s0, k1, -, r, k2, r1, k3, k4, -, k6⟩ :=
    z6_place_back hE f0 flat hN hp (le_trans (by norm_num) off0) hy off hdd short there la lo again
  rw [abs_of_nonneg s0] at near
  obtain ⟨a1, a2⟩ := z6_degrees_latitude hf1 hp (le_trans (by norm_num) off0)
  have g0 : 0 < 1 - fl := by linarith
  have len : |s / (1 - fl)| ≤ 1.0102e-10 := by
    rw [abs_of_nonneg (div_nonneg s0 g0.le), div_le_iff₀ g0]
    norm_num at near ⊢; linarith
  have D1 := (z6_degree f.phi0).1
  have D2 := (z6_degree c.y).1
  have D3 := (z6_degree lam).1
  obtain ⟨m1, k7, m2⟩ := z6_direct_moves E 1 fl hM one_pos hf1 (degrees f.phi0) 0 az (s / (1 - fl)) 1.0102e-10 a1 a2 len (by
    rw [D1, abn, ← hN]; refine le_trans ?_ off0; norm_num at N1 ⊢; linarith)
  rw [one_mul, mul_div_cancel₀ _ g0.ne', again, abn, ← hN] at m1 m2
  rw [D1] at m2
  simp only at m1 m2
  rw [zero_mul, zero_add] at m2
  have near1 : |f.phi0 - c.y| ≤ 1.8e-10 := by
    rw [show f.phi0 - c.y = (la - degrees c.y) * (π / 180) - (la - degrees f.phi0) * (π / 180) by linear_combination D2 - D1]
    refine (abs_sub _ _).trans ((add_le_add k1 m1).trans ?_)
    norm_num at N1 flat ⊢; linarith
  refine ⟨x', r, k0 + (k2 - k7), back, near1.trans (by norm_num), r1, k3, k4, ?_⟩
  have cc : cos c.y ≤ 102 / 100 * cos f.phi0 := by
    have near2 : |c.y - f.phi0| ≤ 1.8e-10 := by rw [abs_sub_comm]; exact near1
    have := (abs_le.mp ((abs_cos_sub_cos_le c.y f.phi0).trans near2)).2
    norm_num at this off0; linarith
  have c0 : 0 < cos f.phi0 := lt_of_lt_of_le (by norm_num) off0
  have m3 : |lo * (π / 180) - 2 * π * k7| * cos c.y ≤ 1.3e-10 := by
    have q : 0 ≤ 250 * N + 12 / 10 * 1.0102e-10 := by positivity
    calc _ ≤ (250 * N + 12 / 10 * 1.0102e-10) / cos f.phi0 * (102 / 100 * cos f.phi0) := mul_le_mul m2 cc cn (by positivity)
      _ = (250 * N + 12 / 10 * 1.0102e-10) * (102 / 100) := by field_simp
      _ ≤ _ := by norm_num at N1 ⊢; linarith
  rw [gap, show -(lam + 2 * π * ((k2 - k7 : ℤ) : ℝ)) = (lo - degrees lam - 360 * k2) * (π / 180) - (lo * (π / 180) - 2 * π * k7) by
    push_cast; linear_combination D3]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) cn).trans ?_
  rw [add_mul]
  refine (add_le_add k6 m3).trans ?_
  norm_num at N1 flat ⊢; linarith

end ProjModel.Gen.projections
