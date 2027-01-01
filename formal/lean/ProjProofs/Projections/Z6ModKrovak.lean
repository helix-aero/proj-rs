import ProjProofs.Projections.FinalAKrovak
import ProjProofs.Projections.X2Krovak
import ProjProofs.Projections.X2Tmerc
import ProjProofs.Projections.Stere
import ProjProofs.Core.TmercMeridian
import ProjProofs.Projections.Z6Kernel

/-! # `mod_krovak`: how far two centimetres in the plane move the longitude and the latitude -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.krovak

open Real LemmasB

/-! ## Distances on a cone and on a sphere, by `cosh x - cos y` -/

theorem z6_cosh_low (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h1 : |x / 2| ≤ sinh |x / 2| := self_le_sinh_iff.mpr (abs_nonneg _)
  have h2 : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
    rw [← sq_abs (x / 2), ← sq_abs (sinh (x / 2)), abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 := cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h3
  have h4 := cosh_sq (x / 2)
  rw [h3, h4]
  nlinarith

/-- A small `cosh x - cos y` bounds `x` and `y`. -/
theorem z6_gap_low {x y q : ℝ} (hy : |y| ≤ π) (h : cosh x - cos y ≤ q) (hq : q ≤ 1e-6) :
    x ^ 2 + y ^ 2 ≤ 2.001 * q := by
  have hx := z6_cosh_low x
  have h1 := cos_le_one y
  have h2 := cos_le_one_sub_mul_cos_sq hy
  have hpi := pi_pos
  have h3 : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2]
  have h4 : 2 / 10 * y ^ 2 ≤ 2 / π ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) h3) (sq_nonneg y)
  have h5 : y ^ 2 ≤ 5e-6 := by nlinarith [sq_nonneg x]
  have h6 : |y| ≤ 1 := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_one.mpr (by linarith)
  have h7 := (abs_le.mp (cos_bound h6)).2
  have h8 : |y| ^ 4 ≤ 5e-6 * y ^ 2 := by
    rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]; nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg x, sq_nonneg y]

theorem z6_gap_high {x y : ℝ} (h : x ^ 2 ≤ 1e-3) : cosh x - cos y ≤ 1.001 / 2 * (x ^ 2 + y ^ 2) := by
  have h1 := cosh_le_exp_half_sq x
  have h2 := one_sub_sq_div_two_le_cos (x := y)
  have x0 := sq_nonneg x
  have h3 := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := x ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  nlinarith [sq_nonneg y]

/-- Angles and logarithms divided by the constant `n` of the cone. -/
theorem z6_gap_cone {x y n q : ℝ} (hn : 0.979 ≤ n) (hy : |y| ≤ π) (h : cosh x - cos y ≤ q) (hq : q ≤ 1e-6) :
    cosh (x / n) - cos (y / n) ≤ 1.046 * q := by
  have l := z6_gap_low hy h hq
  have n2 : 0.958 ≤ n ^ 2 := by nlinarith
  have hx : x ^ 2 / n ^ 2 ≤ 1e-3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg y]
  refine (z6_gap_high (by rw [div_pow]; exact hx)).trans ?_
  rw [div_pow, div_pow, ← add_div, mul_div_assoc', div_le_iff₀ (by linarith)]
  have n3 : 0.958441 ≤ n ^ 2 := by nlinarith
  have q0 : 0 ≤ q := by nlinarith [sq_nonneg x, sq_nonneg y]
  nlinarith

theorem z6_plane {r r' e e' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (r * cos e - r' * cos e') ^ 2 + (r * sin e - r' * sin e') ^ 2 = 2 * (r * r') * (cosh (log r - log r') - cos (e - e')) := by
  rw [cosh_eq, neg_sub, exp_sub, exp_sub, exp_log hr, exp_log hr', cos_sub]
  field_simp
  linear_combination r ^ 2 * sin_sq_add_cos_sq e + r' ^ 2 * sin_sq_add_cos_sq e'

/-- The latitude of isometric latitude `b`. -/
noncomputable def gd (b : ℝ) : ℝ := 2 * arctan (exp b) - π / 2

theorem z6_gd (b : ℝ) : sin (gd b) = tanh b ∧ cos (gd b) = 1 / cosh b := X2Krovak.x2_gd_sin b

theorem z6_sphere (a b t : ℝ) :
    1 - (sin (gd a) * sin (gd b) + cos (gd a) * cos (gd b) * cos t) = cos (gd a) * cos (gd b) * (cosh (a - b) - cos t) := by
  rw [(z6_gd a).1, (z6_gd a).2, (z6_gd b).1, (z6_gd b).2, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, cosh_sub]
  have := cosh_pos a
  have := cosh_pos b
  field_simp
  ring

/-- A rotation of the sphere keeps the scalar product of two points. -/
theorem z6_turned {p q s d u v s' d' u' v' : ℝ} (hp : p ^ 2 + q ^ 2 = 1)
    (a1 : sin u = q * sin s - p * cos s * cos d) (a2 : cos u * cos v = q * cos s * cos d + p * sin s) (a3 : cos u * sin v = cos s * sin d)
    (b1 : sin u' = q * sin s' - p * cos s' * cos d') (b2 : cos u' * cos v' = q * cos s' * cos d' + p * sin s')
    (b3 : cos u' * sin v' = cos s' * sin d') :
    sin u * sin u' + cos u * cos u' * cos (v - v') = sin s * sin s' + cos s * cos s' * cos (d - d') := by
  rw [cos_sub, cos_sub, show cos u * cos u' * (cos v * cos v' + sin v * sin v') =
    (cos u * cos v) * (cos u' * cos v') + (cos u * sin v) * (cos u' * sin v') by ring, a1, a2, a3, b1, b2, b3]
  linear_combination (sin s * sin s' + cos s * cos d * (cos s' * cos d')) * hp

/-! ## The inverse in the plane of the cone -/

noncomputable def Krovak.sAt (o : Krovak ℝ) (X Y : ℝ) : ℝ :=
  2 * (arctan ((o.rho0 / √(X ^ 2 + Y ^ 2)) ^ (1 / o.n) * o.tan_s0) - π / 4)
noncomputable def Krovak.dAt (o : Krovak ℝ) (X Y : ℝ) : ℝ := Complex.arg ⟨X, Y⟩ / o.n
noncomputable def Krovak.uAt (o : Krovak ℝ) (X Y : ℝ) : ℝ :=
  arcsin (o.cos_ad * sin (o.sAt X Y) - o.sin_ad * cos (o.sAt X Y) * cos (o.dAt X Y))
noncomputable def Krovak.vAt (o : Krovak ℝ) (X Y : ℝ) : ℝ :=
  asin_side (cos (o.sAt X Y) * sin (o.dAt X Y) / cos (o.uAt X Y))
    (o.cos_ad * cos (o.sAt X Y) * cos (o.dAt X Y) + o.sin_ad * sin (o.sAt X Y))
noncomputable def Krovak.chiAt (o : Krovak ℝ) (X Y : ℝ) : ℝ :=
  2 * arctan (o.k_pow * tan (o.uAt X Y / 2 + π / 4) ^ (1 / o.alpha)) - π / 2

/-- The plain inverse, by the coordinates on the cone. -/
theorem Krovak.z6_inverse (o : Krovak ℝ) (hb : o.Built) (x y X Y : ℝ) (h : 0 < X ^ 2 + Y ^ 2)
    (hX : X = if o.easting_northing = true then -y - 2 * o.y0 / BESSEL_A else y)
    (hY : Y = if o.easting_northing = true then -x - 2 * o.x0 / BESSEL_A else x) :
    Krovak.inverse o x y = .ok (-o.vAt X Y / o.alpha, Gen.projmath.auxlat_convert (o.chiAt X Y) o.cgb) := by
  obtain ⟨hal, hk, hkp, hia, hn, hsn, hin, hr0, ht0, hrn, had, he0, he1, hn1, hmo⟩ := hb
  have hs : √(X ^ 2 + Y ^ 2) ≠ 0 := (sqrt_pos.mpr h).ne'
  unfold Krovak.inverse
  simp only [hmo]
  num_goal
  by_cases hen : o.easting_northing = true
  · simp only [hen, ite_true] at hX hY ⊢
    simp only [← hX, ← hY, hin, hia, hsn, ite_eq_right hs]
    rfl
  · simp only [hen, ite_false, Bool.false_eq_true] at hX hY ⊢
    simp only [← hX, ← hY, hin, hia, hsn, ite_eq_right hs]
    rfl

/-- What ties the plane point to the sphere, in the quarter `0 < X, 0 < Y`: `a` and `b` are the isometric latitudes about the pole of the cone
and about the pole of the Earth. -/
theorem Krovak.z6_point (o : Krovak ℝ) (hb : o.Built) (hn : 0.979 ≤ o.n) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ r e b : ℝ, 0 < r ∧ r ^ 2 = X ^ 2 + Y ^ 2 ∧ X = r * cos e ∧ Y = r * sin e ∧ 0 < e ∧ e < π / 2 ∧ o.dAt X Y = e / o.n ∧
      o.sAt X Y = gd (log o.tan_s0 + (log o.rho0 - log r) / o.n) ∧ o.uAt X Y = gd b ∧
      o.chiAt X Y = gd (b / o.alpha + log o.k_pow) ∧ 0 < o.vAt X Y ∧ o.vAt X Y < π ∧
      sin (o.uAt X Y) = o.cos_ad * sin (o.sAt X Y) - o.sin_ad * cos (o.sAt X Y) * cos (o.dAt X Y) ∧
      cos (o.uAt X Y) * cos (o.vAt X Y) = o.cos_ad * cos (o.sAt X Y) * cos (o.dAt X Y) + o.sin_ad * sin (o.sAt X Y) ∧
      cos (o.uAt X Y) * sin (o.vAt X Y) = cos (o.sAt X Y) * sin (o.dAt X Y) := by
  obtain ⟨hal, hk, hkp, hia, hn0, hsn, hin, hr0, ht0, hrn, had, he0, he1, hn1, hmo⟩ := hb
  have h : 0 < X ^ 2 + Y ^ 2 := by positivity
  have r0 : 0 < √(X ^ 2 + Y ^ 2) := sqrt_pos.mpr h
  have rn : ‖(⟨X, Y⟩ : ℂ)‖ = √(X ^ 2 + Y ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  have e1 : X = √(X ^ 2 + Y ^ 2) * cos (Complex.arg ⟨X, Y⟩) := by rw [← rn]; exact (Complex.norm_mul_cos_arg (⟨X, Y⟩ : ℂ)).symm
  have e2 : Y = √(X ^ 2 + Y ^ 2) * sin (Complex.arg ⟨X, Y⟩) := by rw [← rn]; exact (Complex.norm_mul_sin_arg (⟨X, Y⟩ : ℂ)).symm
  have a1 : Complex.arg ⟨X, Y⟩ < π / 2 := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hX))).2
  have a0 : 0 < Complex.arg ⟨X, Y⟩ := by
    have l : 0 ≤ Complex.arg ⟨X, Y⟩ := Complex.arg_nonneg_iff.mpr hY.le
    refine lt_of_le_of_ne l fun z => ?_
    rw [← z, sin_zero, mul_zero] at e2; exact hY.ne' e2
  have hd : o.dAt X Y = Complex.arg ⟨X, Y⟩ / o.n := rfl
  have d0 : 0 < o.dAt X Y := by rw [hd]; positivity
  have d1 : o.dAt X Y < π := by
    rw [hd, div_lt_iff₀ hn0]; nlinarith [pi_pos]
  have sd : 0 < sin (o.dAt X Y) := sin_pos_of_pos_of_lt_pi d0 d1
  have hs : o.sAt X Y = gd (log o.tan_s0 + (log o.rho0 - log √(X ^ 2 + Y ^ 2)) / o.n) := by
    have : (o.rho0 / √(X ^ 2 + Y ^ 2)) ^ (1 / o.n) * o.tan_s0 = exp (log o.tan_s0 + (log o.rho0 - log √(X ^ 2 + Y ^ 2)) / o.n) := by
      rw [exp_add, exp_log ht0, rpow_def_of_pos (by positivity), log_div hr0.ne' r0.ne', mul_one_div]; ring
    unfold Krovak.sAt gd
    rw [this]; ring
  have cs : 0 < cos (o.sAt X Y) := by rw [hs, (z6_gd _).2]; have := cosh_pos (log o.tan_s0 + (log o.rho0 - log √(X ^ 2 + Y ^ 2)) / o.n); positivity
  have py := sin_sq_add_cos_sq (o.sAt X Y)
  have pd := sin_sq_add_cos_sq (o.dAt X Y)
  generalize hS : o.sAt X Y = s at *
  generalize hD : o.dAt X Y = d at *
  have hu : o.uAt X Y = arcsin (o.cos_ad * sin s - o.sin_ad * cos s * cos d) := by unfold Krovak.uAt; rw [hS, hD]
  have hsum : (o.cos_ad * sin s - o.sin_ad * cos s * cos d) ^ 2 + (cos s * sin d) ^ 2 +
      (o.cos_ad * cos s * cos d + o.sin_ad * sin s) ^ 2 = 1 := by
    linear_combination (sin s ^ 2 + cos s ^ 2 * cos d ^ 2) * had + cos s ^ 2 * pd + py
  have sdp : 0 < cos s * sin d := mul_pos cs sd
  have hlt : |o.cos_ad * sin s - o.sin_ad * cos s * cos d| < 1 := by
    refine abs_lt_of_sq_lt_sq ?_ one_pos.le
    nlinarith [sq_nonneg (o.cos_ad * cos s * cos d + o.sin_ad * sin s)]
  have hlt' := abs_lt.mp hlt
  have su : sin (o.uAt X Y) = o.cos_ad * sin s - o.sin_ad * cos s * cos d := by rw [hu, sin_arcsin hlt'.1.le hlt'.2.le]
  have ub : |o.uAt X Y| < π / 2 := by
    rw [hu, abs_lt]; exact ⟨neg_pi_div_two_lt_arcsin.mpr hlt'.1, arcsin_lt_pi_div_two.mpr hlt'.2⟩
  have cu : 0 < cos (o.uAt X Y) := cos_pos' ub
  have pu := sin_sq_add_cos_sq (o.uAt X Y)
  have hv : o.vAt X Y = asin_side (cos s * sin d / cos (o.uAt X Y)) (o.cos_ad * cos s * cos d + o.sin_ad * sin s) := by
    unfold Krovak.vAt; rw [hS, hD]
  obtain ⟨v1, v2, v3, v4⟩ := side_spec (t := cos s * sin d / cos (o.uAt X Y)) (c := o.cos_ad * cos s * cos d + o.sin_ad * sin s) cu (by
    rw [mul_div_cancel₀ _ cu.ne']; rw [su] at pu; linarith)
  rw [← hv] at v1 v2 v3 v4
  have v5 : cos (o.uAt X Y) * sin (o.vAt X Y) = cos s * sin d := by rw [v2]; field_simp
  have sv : 0 < sin (o.vAt X Y) := by rw [v2]; positivity
  have v6 : 0 < o.vAt X Y := by
    by_contra hc
    have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hc) v3.le
    linarith
  have v7 : o.vAt X Y < π := by
    refine lt_of_le_of_ne v4 fun z => ?_
    rw [z, sin_pi] at sv; exact lt_irrefl _ sv
  obtain ⟨tp, tb⟩ := tan_half ub
  have kp : 0 < o.k_pow := by rw [hkp]; positivity
  refine ⟨√(X ^ 2 + Y ^ 2), Complex.arg ⟨X, Y⟩, log (tan (o.uAt X Y / 2 + π / 4)), r0, sq_sqrt h.le, e1, e2, a0, a1, hd, hs, ?_, ?_, v6, v7,
    su, v1, v5⟩
  · unfold gd; rw [exp_log tp]; exact tb.symm
  · unfold Krovak.chiAt gd
    rw [exp_add, exp_log kp, rpow_def_of_pos tp, mul_one_div, mul_comm o.k_pow]

theorem Krovak.z6_small (o : Krovak ℝ) (n0 : 0 < o.n) (n1 : o.n ≤ 1) (cone : 2 * exp (-(log o.tan_s0 + log o.rho0 / o.n)) ≤ 1.045)
    {t z : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (hz : z = gd (log o.tan_s0 + (log o.rho0 - log t) / o.n)) : 0 < cos z ∧ cos z ≤ 1.045 * t := by
  rw [hz, (z6_gd _).2]
  have cp := cosh_pos (log o.tan_s0 + (log o.rho0 - log t) / o.n)
  refine ⟨by positivity, ?_⟩
  have l0 : log t ≤ 0 := log_nonpos t0.le t1
  have l1 : log t / o.n ≤ log t := by rw [div_le_iff₀ n0]; linarith only [mul_le_mul_of_nonpos_left n1 l0]
  have l2 : exp (log t / o.n) ≤ t := (exp_le_exp.mpr l1).trans_eq (exp_log t0)
  have l3 : exp (log o.tan_s0 + (log o.rho0 - log t) / o.n) ≤ 2 * cosh (log o.tan_s0 + (log o.rho0 - log t) / o.n) := by
    rw [cosh_eq]; have := exp_pos (-(log o.tan_s0 + (log o.rho0 - log t) / o.n)); linarith
  have l4 : exp (-(log o.tan_s0 + (log o.rho0 - log t) / o.n)) = exp (-(log o.tan_s0 + log o.rho0 / o.n)) * exp (log t / o.n) := by
    rw [← exp_add]; congr 1; ring
  calc 1 / cosh (log o.tan_s0 + (log o.rho0 - log t) / o.n) ≤ 2 * exp (-(log o.tan_s0 + (log o.rho0 - log t) / o.n)) := by
        rw [exp_neg, div_le_iff₀ cp, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)]; linarith
    _ = 2 * exp (-(log o.tan_s0 + log o.rho0 / o.n)) * exp (log t / o.n) := by rw [l4]; ring
    _ ≤ 1.045 * t := mul_le_mul cone l2 (exp_pos _).le (by norm_num)

set_option maxHeartbeats 2000000 in
/-- **Two centimetres in the plane, on the sphere.** Two points of the quarter `0.09 ≤ X`, `0 < Y` of the plane of the cone, in the unit circle,
at most `3.1362e-9` apart on each axis (2 cm over the semi-major axis of Bessel): when the first one is at a latitude of cosine at least `0.52` on
the conformal sphere, both the longitudes on that sphere and the conformal latitudes differ by at most `9.2e-9` rad. -/
theorem Krovak.z6_moved (o : Krovak ℝ) (hb : o.Built) (hn : 0.979 ≤ o.n) (hal : 1 ≤ o.alpha)
    (cone : 2 * exp (-(log o.tan_s0 + log o.rho0 / o.n)) ≤ 1.045) {X Y X' Y' : ℝ} (hX : 0.09 ≤ X) (hX' : 0.09 ≤ X') (hY : 0 < Y)
    (hY' : 0 < Y') (h1 : X ^ 2 + Y ^ 2 ≤ 1) (h1' : X' ^ 2 + Y' ^ 2 ≤ 1) (dx : |X - X'| ≤ 3.1362e-9) (dy : |Y - Y'| ≤ 3.1362e-9)
    (hu : 0.52 ≤ cos (o.uAt X Y)) :
    |o.vAt X Y - o.vAt X' Y'| ≤ 9.2e-9 ∧ |o.chiAt X Y - o.chiAt X' Y'| ≤ 9.2e-9 := by
  have had := hb.ad
  have n0 := hb.n
  have n1 := hb.n1
  obtain ⟨r, e, b, r0, rr, xe, ye, e0, e1, hd, hs, hub, hc, v0, v1, a1, a2, a3⟩ := o.z6_point hb hn X Y (by linarith) hY
  obtain ⟨r', e', b', r0', rr', xe', ye', e0', e1', hd', hs', hub', hc', v0', v1', b1, b2, b3⟩ := o.z6_point hb hn X' Y' (by linarith) hY'
  have hpi := pi_pos
  have r09 : 0.09 ≤ r := by
    have a := pow_le_pow_left₀ (by norm_num) hX 2
    exact le_of_sq_le_sq (by linarith only [a, rr, sq_nonneg Y]) r0.le
  have r09' : 0.09 ≤ r' := by
    have a := pow_le_pow_left₀ (by norm_num) hX' 2
    exact le_of_sq_le_sq (by linarith only [a, rr', sq_nonneg Y']) r0'.le
  have rl : r ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
  have rl' : r' ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
  have pr : 0 < r * r' := by positivity
  have pl := z6_plane (e := e) (e' := e') r0 r0'
  rw [← xe, ← ye, ← xe', ← ye'] at pl
  have hh : (X - X') ^ 2 + (Y - Y') ^ 2 ≤ 1.96716e-17 := by
    have q1 : (X - X') ^ 2 ≤ 3.1362e-9 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) dx 2
    have q2 : (Y - Y') ^ 2 ≤ 3.1362e-9 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) dy 2
    norm_num at q1 q2 ⊢; linarith
  obtain ⟨G, hG⟩ : ∃ G, G = cosh (log r - log r') - cos (e - e') := ⟨_, rfl⟩
  rw [← hG] at pl
  have pr2 : 0.0081 ≤ r * r' := le_trans (by norm_num) (mul_le_mul r09 r09' (by norm_num) r0.le)
  have G0 : 0 ≤ G := by
    have : 0 ≤ 2 * (r * r') * G := by rw [← pl]; positivity
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have G1 : G ≤ 1e-6 := by
    have a := mul_le_mul_of_nonneg_right pr2 G0
    norm_num at a hh ⊢; linarith only [a, pl, hh]
  have ee : |e - e'| ≤ π := by rw [abs_le]; constructor <;> linarith
  have gc := z6_gap_cone hn ee hG.symm.le G1
  have ea : cosh (log o.tan_s0 + (log o.rho0 - log r) / o.n - (log o.tan_s0 + (log o.rho0 - log r') / o.n)) =
      cosh ((log r - log r') / o.n) := by
    rw [← cosh_neg]; congr 1; ring
  have sp := z6_sphere (log o.tan_s0 + (log o.rho0 - log r) / o.n) (log o.tan_s0 + (log o.rho0 - log r') / o.n) (o.dAt X Y - o.dAt X' Y')
  rw [ea, ← hs, ← hs'] at sp
  obtain ⟨s0, s1⟩ := o.z6_small n0 n1 cone r0 rl hs
  obtain ⟨s0', s1'⟩ := o.z6_small n0 n1 cone r0' rl' hs'
  have dot := z6_turned (by linarith) a1 a2 a3 b1 b2 b3
  have total : 1 - (sin (o.uAt X Y) * sin (o.uAt X' Y') + cos (o.uAt X Y) * cos (o.uAt X' Y') * cos (o.vAt X Y - o.vAt X' Y')) ≤ 1.1236e-17 := by
    rw [dot, sp]
    calc _ ≤ 1.045 * r * (1.045 * r') * (1.046 * G) := by
          refine mul_le_mul (mul_le_mul s1 s1' s0'.le (by positivity)) ?_ ?_ (by positivity)
          · rw [hd, hd', ← sub_div]; exact gc
          · linarith [one_le_cosh ((log r - log r') / o.n), cos_le_one (o.dAt X Y - o.dAt X' Y')]
      _ = 1.045 * 1.045 * 1.046 / 2 * (2 * (r * r') * G) := by ring
      _ ≤ _ := by rw [← pl]; norm_num at hh ⊢; linarith
  have cu' : 0 < cos (o.uAt X' Y') := by rw [hub', (z6_gd _).2]; have := cosh_pos b'; positivity
  have vv : |o.vAt X Y - o.vAt X' Y'| ≤ π := by rw [abs_le]; constructor <;> linarith
  have p1 := sin_sq_add_cos_sq (o.uAt X Y)
  have p2 := sin_sq_add_cos_sq (o.uAt X' Y')
  have cv := cos_le_one (o.vAt X Y - o.vAt X' Y')
  have cu2 : 0.5199 ≤ cos (o.uAt X' Y') := by
    have d1 : (sin (o.uAt X Y) - sin (o.uAt X' Y')) ^ 2 ≤ 1e-16 := by
      have a : 0 ≤ cos (o.uAt X Y) * cos (o.uAt X' Y') * (1 - cos (o.vAt X Y - o.vAt X' Y')) :=
        mul_nonneg (by positivity) (by linarith)
      have b := sq_nonneg (cos (o.uAt X Y) - cos (o.uAt X' Y'))
      have c : (sin (o.uAt X Y) - sin (o.uAt X' Y')) ^ 2 + (cos (o.uAt X Y) - cos (o.uAt X' Y')) ^ 2 +
          2 * (cos (o.uAt X Y) * cos (o.uAt X' Y') * (1 - cos (o.vAt X Y - o.vAt X' Y'))) =
          2 * (1 - (sin (o.uAt X Y) * sin (o.uAt X' Y') + cos (o.uAt X Y) * cos (o.uAt X' Y') * cos (o.vAt X Y - o.vAt X' Y'))) := by
        linear_combination p1 + p2
      have t : 2 * (1 - (sin (o.uAt X Y) * sin (o.uAt X' Y') + cos (o.uAt X Y) * cos (o.uAt X' Y') * cos (o.vAt X Y - o.vAt X' Y'))) ≤ 1e-16 :=
        (mul_le_mul_of_nonneg_left total (by norm_num)).trans (by norm_num)
      rw [← c] at t
      exact le_trans (by linarith only [a, b]) t
    have d2 : |sin (o.uAt X Y) - sin (o.uAt X' Y')| ≤ 1e-8 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num); norm_num at d1 ⊢; linarith
    have d3 := abs_le.mp d2
    have d4 := abs_le.mp (abs_sin_le_one (o.uAt X Y))
    have d5 := abs_le.mp (abs_sin_le_one (o.uAt X' Y'))
    have d6 : |(sin (o.uAt X Y) - sin (o.uAt X' Y')) * (sin (o.uAt X Y) + sin (o.uAt X' Y'))| ≤ 1e-8 * 2 := by
      rw [abs_mul]; exact mul_le_mul d2 (abs_le.mpr ⟨by linarith only [d4.1, d5.1], by linarith only [d4.2, d5.2]⟩) (abs_nonneg _) (by norm_num)
    have d7 := abs_le.mp d6
    have d8 := pow_le_pow_left₀ (by norm_num) hu 2
    refine le_of_sq_le_sq ?_ cu'.le
    norm_num at d7 d8 ⊢
    linarith only [d7.1, d8, p1, p2]
  have se := z6_sphere b b' (o.vAt X Y - o.vAt X' Y')
  rw [← hub, ← hub'] at se
  rw [se] at total
  have gap : cosh (b - b') - cos (o.vAt X Y - o.vAt X' Y') ≤ 4.1562e-17 := by
    have g0 : 0 ≤ cosh (b - b') - cos (o.vAt X Y - o.vAt X' Y') := by linarith [one_le_cosh (b - b')]
    have : 0.52 * 0.5199 ≤ cos (o.uAt X Y) * cos (o.uAt X' Y') := mul_le_mul hu cu2 (by norm_num) (by linarith)
    have := (mul_le_mul_of_nonneg_right this g0).trans total
    norm_num at this ⊢; linarith
  have fin := z6_gap_low vv gap (by norm_num)
  have f1 : |o.vAt X Y - o.vAt X' Y'| ≤ 9.2e-9 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num); norm_num at fin ⊢; linarith only [fin, sq_nonneg (b - b')]
  have f2 : |b - b'| ≤ 9.2e-9 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num); norm_num at fin ⊢; linarith only [fin, sq_nonneg (o.vAt X Y - o.vAt X' Y')]
  refine ⟨f1, ?_⟩
  rw [hc, hc']
  have l := stere.gd_lipschitz (b / o.alpha + log o.k_pow) (b' / o.alpha + log o.k_pow)
  unfold gd
  rw [show 2 * arctan (exp (b / o.alpha + log o.k_pow)) - π / 2 - (2 * arctan (exp (b' / o.alpha + log o.k_pow)) - π / 2) =
    2 * arctan (exp (b / o.alpha + log o.k_pow)) - 2 * arctan (exp (b' / o.alpha + log o.k_pow)) by ring]
  refine l.trans ?_
  rw [show b / o.alpha + log o.k_pow - (b' / o.alpha + log o.k_pow) = (b - b') / o.alpha by ring, abs_div,
    abs_of_pos (show 0 < o.alpha by linarith), div_le_iff₀ (by linarith)]
  exact f2.trans (le_mul_of_one_le_right (by norm_num) hal)

/-! ## The series of Gauss against the exact conformal latitude -/

theorem z6_gd_artanh {t : ℝ} (h : |t| < π / 2) : gd (artanh (sin t)) = t := by
  have e : exp (artanh (sin t)) = tan (t / 2 + π / 4) := by
    rw [show t / 2 + π / 4 = π / 4 - -t / 2 by ring, Gen.projmath.tan_quarter (by rwa [abs_neg]), sin_neg, X2Krovak.x2_artanh_neg, neg_neg]
  unfold gd
  rw [e]; exact (tan_half h).2

theorem z6_gd_inj {a b : ℝ} (h : gd a = gd b) : a = b := by
  unfold gd at h
  exact exp_injective (arctan_injective (by linarith))

theorem z6_chi {e phi : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |phi| < π / 2) : chi e phi = exp (Gen.projmath.iso e phi) := by
  have hE := abs_lt.mp (Gen.projmath.e_sin_lt h0 h1 phi)
  have hr : 0 < (1 + e * sin phi) / (1 - e * sin phi) := div_pos (by linarith) (by linarith)
  unfold chi
  rw [show phi / 2 + π / 4 = π / 4 - -phi / 2 by ring, Gen.projmath.tan_quarter (by rwa [abs_neg]), sin_neg, X2Krovak.x2_artanh_neg, neg_neg,
    ← inv_div, inv_rpow hr.le, show e / 2 = 1 / 2 * e by ring, stere.pow_shift h0 h1, ← exp_neg, ← exp_add]
  rfl

open X2Tmerc in
/-- **The latitude that the series of Gauss gives to the exact conformal latitude** is within `32600 |n|⁷` rad of the true one, up to 1 rad of
latitude, for a third flattening up to `1/500`. -/
theorem z6_gauss {n e phi : ℝ} (hn : |n| ≤ 1 / 500) (h0 : 0 ≤ e) (h1 : e < 1) (he : e ^ 2 = 4 * n / (1 + n) ^ 2) (h : |phi| ≤ 1) :
    |Gen.projmath.auxlat_convert (gd (Gen.projmath.iso e phi)) ((Gen.projmath.auxlat_coeffs n .Conformal .Geographic).getD default) - phi| ≤
      32600 * |n| ^ 7 := by
  have hn' : |n| ≤ 1 / 100 := hn.trans (by norm_num)
  have nb := abs_le.mp hn
  have hpi := pi_gt_three
  obtain ⟨f, hf⟩ : ∃ f, f = (Gen.projmath.auxlat_coeffs n .Geographic .Conformal).getD default := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (Gen.projmath.auxlat_coeffs n .Conformal .Geographic).getD default := ⟨_, rfl⟩
  have gf : Gen.projmath.Gentle f := hf ▸ Gen.projmath.gentle_phi_to_chi hn'
  have gg : Gen.projmath.Gentle g := hg ▸ Gen.projmath.gentle_chi_to_phi hn'
  have n7 : 0 ≤ |n| ^ 7 := by positivity
  have z0 : Gen.projmath.auxlat_convert 0 f = 0 := Gen.projmath.auxlat_equator f gf.fuel
  have bb : ∀ p : ℝ, |p| ≤ 1 → |Gen.projmath.auxlat_convert p f| ≤ 1.05 := by
    intro p hp
    have a := gf.slope p 0
    rw [z0, sub_zero, sub_zero] at a
    have := abs_sub_abs_le_abs_sub (Gen.projmath.auxlat_convert p f) p
    linarith
  have cb : ∀ t : ℝ, |t| ≤ 1.05 → 0.49 ≤ cos t := by
    intro t ht
    have a := (abs_le.mp (sin_bound (x := π / 2 - 1.05) (by rw [abs_le]; constructor <;> linarith [pi_lt_d2]))).1
    have b : cos 1.05 ≤ cos t := by rw [← cos_abs t]; exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ht
    have l := pi_gt_d4
    have u := pi_lt_d4
    have c1 : (π / 2 - 1.05) ^ 3 ≤ 0.521 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have c2 : |π / 2 - 1.05| ^ 5 ≤ 0.521 ^ 5 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith) 5
    rw [sin_pi_div_two_sub] at a
    norm_num at a b c1 c2 ⊢
    linarith
  have der : ∀ p ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt (fun p => artanh (sin (Gen.projmath.auxlat_convert p f)) - Gen.projmath.iso e p)
      (1 / (1 - sin (Gen.projmath.auxlat_convert p f) ^ 2) * (cos (Gen.projmath.auxlat_convert p f) * slope f p) -
        (1 - e ^ 2) / (cos p * (1 - e ^ 2 * sin p ^ 2))) (Set.Icc (-1 : ℝ) 1) p := by
    intro p hp
    have hp1 : |p| ≤ 1 := abs_le.mpr hp
    have b1 := bb p hp1
    have l1 : |sin (Gen.projmath.auxlat_convert p f)| < 1 := Gen.projmath.abs_sin_lt_one (by linarith)
    exact (((Gen.projmath.hasDerivAt_artanh l1).comp p ((hasDerivAt_sin _).comp p (x2_slope gf.fuel p))).sub
      (Gen.projmath.hasDerivAt_iso h0 h1 (by linarith))).hasDerivWithinAt
  have bound : ∀ p ∈ Set.Icc (-1 : ℝ) 1, ‖1 / (1 - sin (Gen.projmath.auxlat_convert p f) ^ 2) *
      (cos (Gen.projmath.auxlat_convert p f) * slope f p) - (1 - e ^ 2) / (cos p * (1 - e ^ 2 * sin p ^ 2))‖ ≤ 900 * |n| ^ 7 := by
    intro p hp
    have hp1 : |p| ≤ 1 := abs_le.mpr hp
    have hp2 : |p| < π / 2 := by linarith
    obtain ⟨k, -, -⟩ := x2_seventh (φ := p) hn hp2 hf rfl rfl
    have c1 := cb _ (bb p hp1)
    have c2 := cos_pos' hp2
    obtain ⟨d1, d2⟩ := Gen.projmath.denom_pos h0 h1 p
    generalize Gen.projmath.auxlat_convert p f = β at *
    generalize slope f p = w at *
    have cβ : 0 < cos β := by linarith
    have D0 : 0.99 ≤ 1 + 2 * n * cos (2 * p) + n ^ 2 := by
      have := abs_le.mp (show |n * cos (2 * p)| ≤ 1 / 500 by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hn)
      nlinarith [sq_nonneg n]
    have n1 : 0 < 1 + n := by linarith
    have eD : 1 - e ^ 2 * sin p ^ 2 = (1 + 2 * n * cos (2 * p) + n ^ 2) / (1 + n) ^ 2 := by
      rw [he, cos_two_mul, cos_sq']; field_simp; ring
    have eN : 1 - e ^ 2 = (1 - n) ^ 2 / (1 + n) ^ 2 := by rw [he]; field_simp; ring
    have s2 : 1 - sin β ^ 2 = cos β ^ 2 := by linarith [sin_sq_add_cos_sq β]
    rw [eD, eN, s2, Real.norm_eq_abs]
    generalize 1 + 2 * n * cos (2 * p) + n ^ 2 = Δ at *
    have Δ0 : 0 < Δ := by linarith
    have ex : 1 / cos β ^ 2 * (cos β * w) - (1 - n) ^ 2 / (1 + n) ^ 2 / (cos p * (Δ / (1 + n) ^ 2)) =
        (w * Δ - (1 - n) ^ 2 * (cos β / cos p)) / (Δ * cos β) := by field_simp
    rw [ex, abs_div, abs_of_pos (show 0 < Δ * cos β by positivity), div_le_iff₀ (by positivity)]
    have : 0.99 * 0.49 ≤ Δ * cos β := mul_le_mul D0 c1 (by norm_num) Δ0.le
    nlinarith
  have mv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le der bound (x := 0) (y := phi) (by constructor <;> norm_num)
    (abs_le.mp h)
  have i0 : Gen.projmath.iso e 0 = 0 := by unfold Gen.projmath.iso Gen.projmath.shift; simp
  simp only [z0, i0, sin_zero, artanh_zero, sub_zero, Real.norm_eq_abs] at mv
  have t1 : |gd (Gen.projmath.iso e phi) - Gen.projmath.auxlat_convert phi f| ≤ 900 * |n| ^ 7 := by
    rw [← z6_gd_artanh (t := Gen.projmath.auxlat_convert phi f) (by linarith [bb phi h]), abs_sub_comm]
    have l := stere.gd_lipschitz (artanh (sin (Gen.projmath.auxlat_convert phi f))) (Gen.projmath.iso e phi)
    unfold gd
    rw [sub_sub_sub_cancel_right]
    refine l.trans (mv.trans ?_)
    exact mul_le_of_le_one_right (by positivity) h
  have t2 := gg.slope (gd (Gen.projmath.iso e phi)) (Gen.projmath.auxlat_convert phi f)
  have t3 := Gen.projmath.conformal_round_trip hn' phi
  have t4 : ((Gen.projmath.auxlat_coeffs n .Conformal .Geographic).map (Gen.projmath.auxlat_convert
      (((Gen.projmath.auxlat_coeffs n .Geographic .Conformal).map (Gen.projmath.auxlat_convert phi)).getD phi))).getD phi =
      Gen.projmath.auxlat_convert (Gen.projmath.auxlat_convert phi f) g := by
    rw [hf, hg, Gen.projmath.phi_to_chi, Gen.projmath.chi_to_phi]; rfl
  rw [t4] at t3
  rw [← hg]
  have a1 := abs_le.mp t1
  have a2 := abs_le.mp (t2.trans (mul_le_mul_of_nonneg_left t1 (by norm_num)))
  have a3 := abs_le.mp t3
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-! ## What the parameters give -/

/-- The kernel that `build` makes: `phi0` and `k0` are the latitude of origin and the scale used, `en` is the lack of `+czech`. -/
noncomputable def z6Kernel (phi0 k0 x0 y0 : ℝ) (en m : Bool) : Krovak ℝ :=
  let e := √(BESSEL_ES : ℝ)
  let alpha := √(1 + BESSEL_ES * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES))
  let k := tan (arcsin (sin phi0 / alpha) / 2 + π / 4) / tan (phi0 / 2 + π / 4) ^ alpha *
    ((1 + e * sin phi0) / (1 - e * sin phi0)) ^ (alpha * e / 2)
  let tan_s0 := tan ((S0 : ℝ) / 2 + π / 4)
  let rho0 := k0 * (√(1 - BESSEL_ES) / (1 - BESSEL_ES * sin phi0 ^ (2 : ℤ))) / tan (S0 : ℝ)
  { alpha := alpha, k := k, n := sin (S0 : ℝ), rho0 := rho0, easting_northing := en, modified := m, e := e, x0 := x0, y0 := y0,
    sin_ad := sin (π / 2 - UQ), cos_ad := cos (π / 2 - UQ), sin_s0 := sin (S0 : ℝ), tan_s0 := tan_s0, rho_num := rho0 * tan_s0 ^ sin (S0 : ℝ),
    inv_alpha := 1 / alpha, inv_n := 1 / sin (S0 : ℝ), k_pow := k ^ (-1 / alpha),
    cgb := (Gen.projmath.auxlat_coeffs ((1 - √(1 - (BESSEL_ES : ℝ))) / (1 + √(1 - (BESSEL_ES : ℝ)))) .Conformal .Geographic).getD default }

theorem z6_bessel : (BESSEL_ES : ℝ) = 0.006674372230614 := rfl

/-- `krovak` and `mod_krovak` with the same parameters: the same frame and the same kernel but for the correction. -/
theorem z6_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hp : |frame.phi0| < π / 2) (hk : 99 / 100 ≤ frame.k0) :
    ∃ (phi0 k0 lam0 : ℝ) (en : Bool) (b : Gen.ellipsoid.Ellipsoid ℝ), |phi0| < π / 2 ∧ 99 / 100 ≤ k0 ∧ b.Valid ∧ b.a = 6377397.155 ∧
      (lam0 = if Gen.engine.Params.flag (α := ℝ) params "lon_0" = true then frame.lam0 else 0.7417649320975901 - 0.308341501185665) ∧
      (en = !Gen.engine.Params.flag (α := ℝ) params "czech") ∧
      ∀ name m, (name = "krovak" ∧ m = false ∨ name = "mod_krovak" ∧ m = true) → build name params frame =
        .ok (some (Gen.engine.classic_step { frame with lam0 := lam0, earth := b, factor_es := b.es', factor_one_es := b.one_es }
          (Krovak.toKernel (z6Kernel phi0 k0 frame.x0 frame.y0 en m)))) := by
  obtain ⟨phi0, hphi0⟩ : ∃ phi0, phi0 = if Gen.engine.Params.flag (α := ℝ) params "lat_0" = true then frame.phi0
    else (DEFAULT_PHI0 : ℝ) := ⟨_, rfl⟩
  have hphi : |phi0| < π / 2 := by
    rw [hphi0]; split
    · exact hp
    · have := pi_gt_three
      show |(0.863937979737193 : ℝ)| < π / 2
      rw [abs_of_pos (by norm_num)]; norm_num; linarith
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = if Gen.engine.Params.flag (α := ℝ) params "k" = true ∨
    Gen.engine.Params.flag (α := ℝ) params "k_0" = true then frame.k0 else (0.9999 : ℝ) := ⟨_, rfl⟩
  have hkp : 99 / 100 ≤ k0 := by
    rw [hk0]; split
    · exact hk
    · norm_num
  obtain ⟨b, hb, hbv, hba⟩ := bessel_ellipsoid
  have one : (1.0 : ℝ) = 1 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  have neg1 : (-1.0 : ℝ) = -1 := by norm_num
  refine ⟨phi0, k0, _, _, b, hphi, hkp, hbv, hba, rfl, rfl, fun name m h => ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    unfold build
    simp only [bind, Except.bind, pure, Except.pure, hb, Except.toOption, Option.getD]
    num_goal
    simp only [one, two, neg1, fracPi4_real, fracPi2_real, ← hphi0, ← hk0]
    rw [if_neg (tan_half hphi).1.ne']
    rfl

theorem z6_numbers : 0.979 ≤ sin (S0 : ℝ) ∧ sin (S0 : ℝ) ≤ 0.98 ∧ 0.1993 ≤ cos (S0 : ℝ) ∧ 0 ≤ sin (π / 2 - (UQ : ℝ)) ∧
    sin (π / 2 - (UQ : ℝ)) ≤ 0.505 ∧ 0 ≤ cos (π / 2 - (UQ : ℝ)) := by
  have l := pi_gt_d6
  have u := pi_lt_d6
  have hS : (S0 : ℝ) = 1.37008346281555 := rfl
  have hU : (UQ : ℝ) = 1.04216856380474 := rfl
  obtain ⟨x, hx⟩ : ∃ x, x = π / 2 - (S0 : ℝ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = π / 2 - (UQ : ℝ) := ⟨_, rfl⟩
  have x1 : 0.2007 ≤ x := by rw [hx, hS]; norm_num at l ⊢; linarith
  have x2 : x ≤ 0.20072 := by rw [hx, hS]; norm_num at u ⊢; linarith
  have y1 : 0.5286 ≤ y := by rw [hy, hU]; norm_num at l ⊢; linarith
  have y2 : y ≤ 0.52863 := by rw [hy, hU]; norm_num at u ⊢; linarith
  have sS : sin (S0 : ℝ) = cos x := by rw [hx, cos_pi_div_two_sub]
  have cS : cos (S0 : ℝ) = sin x := by rw [hx, sin_pi_div_two_sub]
  have bx : |x| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have bY : |y| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have c1 := abs_le.mp (cos_bound bx)
  have s1 := abs_le.mp (sin_bound bx)
  have c2 := abs_le.mp (cos_bound bY)
  have s2 := abs_le.mp (sin_bound bY)
  rw [abs_of_nonneg (show 0 ≤ x by linarith)] at c1 s1
  rw [abs_of_nonneg (show 0 ≤ y by linarith)] at c2 s2
  have pl : ∀ k : ℕ, 0.2007 ^ k ≤ x ^ k := fun k => pow_le_pow_left₀ (by norm_num) x1 k
  have pu : ∀ k : ℕ, x ^ k ≤ 0.20072 ^ k := fun k => pow_le_pow_left₀ (by linarith) x2 k
  have ql : ∀ k : ℕ, 0.5286 ^ k ≤ y ^ k := fun k => pow_le_pow_left₀ (by norm_num) y1 k
  have qu : ∀ k : ℕ, y ^ k ≤ 0.52863 ^ k := fun k => pow_le_pow_left₀ (by linarith) y2 k
  have a1 := pl 2
  have a2 := pu 2
  have a3 := pu 3
  have a4 := pu 4
  have a5 := pu 5
  have b1 := qu 2
  have b2 := ql 3
  have b3 := qu 3
  have b4 := qu 4
  have b5 := qu 5
  rw [sS, cS, ← hy]
  norm_num at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 x1 x2 y1 y2 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [c1.1, c1.2, s1.1, s1.2, c2.1, c2.2, s2.1, s2.2]

theorem z6_exp_numbers : cosh 1.26 ≤ 1 / 0.52 ∧ 5.1 ≤ exp 1.64 ∧ 3.43 ≤ exp 1.235 := by
  have a := exp_one_gt_d9
  have b := exp_one_lt_d9
  have q : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 ≤ exp x := fun x h => quadratic_le_exp_of_nonneg h
  refine ⟨?_, ?_, ?_⟩
  · have h := exp_bound' (x := 0.26) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    have e : exp 1.26 = exp 1 * exp 0.26 := by rw [← exp_add]; norm_num
    have l : 3.5 ≤ exp 1.26 := by
      have := q 0.26 (by norm_num)
      rw [e]; norm_num at a this ⊢; nlinarith
    have up : exp 1.26 ≤ 3.526 := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      rw [e]; norm_num at b h ⊢; nlinarith [exp_pos (1 : ℝ)]
    have inv : exp (-1.26) ≤ 1 / 3.5 := by rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) l
    rw [cosh_eq]; norm_num at up inv ⊢; linarith
  · have e : exp 1.64 = exp 1 * (exp 0.32 * exp 0.32) := by rw [← exp_add, ← exp_add]; norm_num
    have h1 : 1.3712 ≤ exp 0.32 := le_trans (by norm_num) (q 0.32 (by norm_num))
    have h2 : 1.3712 * 1.3712 ≤ exp 0.32 * exp 0.32 := mul_le_mul h1 h1 (by norm_num) (exp_pos _).le
    rw [e]; norm_num at a h2 ⊢; nlinarith
  · have e : exp 1.235 = exp 1 * exp 0.235 := by rw [← exp_add]; norm_num
    have := q 0.235 (by norm_num)
    rw [e]; norm_num at a this ⊢; nlinarith

theorem z6_alpha (phi0 k0 x0 y0 : ℝ) (en m : Bool) : 1 ≤ (z6Kernel phi0 k0 x0 y0 en m).alpha ∧
    (z6Kernel phi0 k0 x0 y0 en m).alpha - 1 ≤ 0.00336 * cos phi0 ^ 4 := by
  have hz : (z6Kernel phi0 k0 x0 y0 en m).alpha = √(1 + BESSEL_ES * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES)) := rfl
  have c4 : 0 ≤ cos phi0 ^ 4 := by positivity
  have c : (BESSEL_ES : ℝ) * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES) ≤ 0.00672 * cos phi0 ^ 4 := by
    rw [z6_bessel, div_le_iff₀ (by norm_num), show cos phi0 ^ (4 : ℤ) = cos phi0 ^ 4 by norm_cast]; nlinarith
  have c' : 0 ≤ (BESSEL_ES : ℝ) * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES) := by
    rw [z6_bessel, show cos phi0 ^ (4 : ℤ) = cos phi0 ^ 4 by norm_cast]; exact div_nonneg (by positivity) (by norm_num)
  rw [hz]
  have a1 : 1 ≤ √(1 + BESSEL_ES * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES)) := le_sqrt_of_sq_le (by linarith)
  have a2 := sq_sqrt (show 0 ≤ 1 + (BESSEL_ES : ℝ) * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES) by linarith)
  refine ⟨a1, ?_⟩
  nlinarith

theorem z6_e : 0 ≤ √(BESSEL_ES : ℝ) ∧ √(BESSEL_ES : ℝ) < 1 ∧ √(BESSEL_ES : ℝ) ^ 2 = BESSEL_ES ∧ √(BESSEL_ES : ℝ) ≤ 0.0817 := by
  have e : (0 : ℝ) ≤ BESSEL_ES := by rw [z6_bessel]; norm_num
  refine ⟨sqrt_nonneg _, ?_, sq_sqrt e, ?_⟩
  · rw [sqrt_lt' one_pos, z6_bessel]; norm_num
  · rw [sqrt_le_left (by norm_num), z6_bessel]; norm_num

theorem z6_kernel_built (phi0 k0 x0 y0 : ℝ) (en : Bool) (hp : |phi0| < π / 2) (hk : 99 / 100 ≤ k0) :
    (z6Kernel phi0 k0 x0 y0 en false).Built := by
  obtain ⟨n1, n2, n3, -⟩ := z6_numbers
  obtain ⟨e0, e1, -⟩ := z6_e
  have hal1 := (z6_alpha phi0 k0 x0 y0 en false).1
  have hal : 0 < (z6Kernel phi0 k0 x0 y0 en false).alpha := by linarith
  have hu : |arcsin (sin phi0 / (z6Kernel phi0 k0 x0 y0 en false).alpha)| < π / 2 := by
    have : |sin phi0 / (z6Kernel phi0 k0 x0 y0 en false).alpha| < 1 := by
      rw [abs_div, abs_of_pos hal, div_lt_one hal]
      exact lt_of_lt_of_le (not_le.mp (abs_sin_lt hp)) hal1
    obtain ⟨l, u⟩ := abs_lt.mp this
    rw [abs_lt]
    exact ⟨neg_pi_div_two_lt_arcsin.mpr l, arcsin_lt_pi_div_two.mpr u⟩
  have hE := abs_lt.mp (Gen.projmath.e_sin_lt e0 e1 phi0)
  have hS : (S0 : ℝ) = 1.37008346281555 := rfl
  have hpi := pi_gt_three
  have hT : 0 < tan ((S0 : ℝ) / 2 + π / 4) :=
    tan_pos_of_pos_of_lt_pi_div_two (by rw [hS]; norm_num; linarith) (by rw [hS]; norm_num; linarith)
  have es : (0 : ℝ) ≤ BESSEL_ES ∧ (BESSEL_ES : ℝ) < 1 := by rw [z6_bessel]; constructor <;> norm_num
  have d : 0 < 1 - (BESSEL_ES : ℝ) * sin phi0 ^ (2 : ℤ) := by
    have a := sin_sq_le_one phi0
    rw [show sin phi0 ^ (2 : ℤ) = sin phi0 ^ 2 by norm_cast]; nlinarith [sq_nonneg (sin phi0), es.1, es.2]
  refine ⟨hal, ?_, rfl, rfl, by show 0 < sin (S0 : ℝ); linarith, rfl, rfl, ?_, hT, rfl, sin_sq_add_cos_sq _, e0, e1, sin_le_one _, rfl⟩
  · exact mul_pos (div_pos (tan_half hu).1 (rpow_pos_of_pos (tan_half hp).1 _)) (rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)
  · exact div_pos (mul_pos (by linarith) (div_pos (sqrt_pos.mpr (by linarith [es.2])) d))
      (tan_pos_of_pos_of_lt_pi_div_two (by rw [hS]; norm_num) (by rw [hS]; norm_num; linarith))

/-- The size of the cone: what the cosine of the latitude about its pole is at most, over the distance to its apex. -/
theorem z6_cone (phi0 k0 x0 y0 : ℝ) (en m : Bool) (hk : 99 / 100 ≤ k0) :
    2 * exp (-(log (z6Kernel phi0 k0 x0 y0 en m).tan_s0 + log (z6Kernel phi0 k0 x0 y0 en m).rho0 / (z6Kernel phi0 k0 x0 y0 en m).n)) ≤ 1.045 := by
  obtain ⟨n1, n2, n3, -⟩ := z6_numbers
  have hS : (S0 : ℝ) = 1.37008346281555 := rfl
  have hpi := pi_gt_three
  have tS : tan ((S0 : ℝ) / 2 + π / 4) = (1 + sin (S0 : ℝ)) / cos (S0 : ℝ) := by
    have h : |(S0 : ℝ)| < π / 2 := by rw [hS, abs_of_pos (by norm_num)]; norm_num; linarith
    have c := cos_pos' h
    have h2 : 0 < cos ((S0 : ℝ) / 2 + π / 4) := cos_pos_of_mem_Ioo ⟨by rw [hS]; norm_num; linarith, by rw [hS]; norm_num; linarith⟩
    have a1 := cos_two_mul ((S0 : ℝ) / 2 + π / 4)
    have a2 := sin_two_mul ((S0 : ℝ) / 2 + π / 4)
    rw [show 2 * ((S0 : ℝ) / 2 + π / 4) = S0 + π / 2 by ring, cos_add_pi_div_two] at a1
    rw [show 2 * ((S0 : ℝ) / 2 + π / 4) = S0 + π / 2 by ring, sin_add_pi_div_two] at a2
    have p := sin_sq_add_cos_sq ((S0 : ℝ) / 2 + π / 4)
    rw [tan_eq_sin_div_cos, div_eq_div_iff h2.ne' c.ne', a2, show 1 + sin (S0 : ℝ) = 2 * sin ((S0 : ℝ) / 2 + π / 4) ^ 2 by linarith]
    ring
  show 2 * exp (-(log (tan ((S0 : ℝ) / 2 + π / 4)) + log (k0 * (√(1 - BESSEL_ES) / (1 - BESSEL_ES * sin phi0 ^ (2 : ℤ))) / tan (S0 : ℝ)) /
    sin (S0 : ℝ))) ≤ 1.045
  have n0 : 0.9966 ≤ √(1 - BESSEL_ES) / (1 - BESSEL_ES * sin phi0 ^ (2 : ℤ)) := by
    have a := sin_sq_le_one phi0
    have q : 0.9966 ≤ √(1 - (BESSEL_ES : ℝ)) := le_sqrt_of_sq_le (by rw [z6_bessel]; norm_num)
    rw [show sin phi0 ^ (2 : ℤ) = sin phi0 ^ 2 by norm_cast]
    have d0 : 0 < 1 - (BESSEL_ES : ℝ) * sin phi0 ^ 2 := by rw [z6_bessel]; nlinarith [sq_nonneg (sin phi0)]
    have d1 : 1 - (BESSEL_ES : ℝ) * sin phi0 ^ 2 ≤ 1 := by rw [z6_bessel]; nlinarith [sq_nonneg (sin phi0)]
    rw [le_div_iff₀ d0]; nlinarith
  obtain ⟨K, hK⟩ : ∃ K, K = k0 * (√(1 - BESSEL_ES) / (1 - BESSEL_ES * sin phi0 ^ (2 : ℤ))) := ⟨_, rfl⟩
  rw [← hK, tS, tan_eq_sin_div_cos]
  have hK1 : 0.9866 ≤ K := by
    rw [hK]
    exact le_trans (by norm_num) (mul_le_mul hk n0 (by norm_num) (by linarith))
  generalize sin (S0 : ℝ) = s at *
  generalize cos (S0 : ℝ) = c at *
  have s0 : 0 < s := by linarith
  have c0 : 0 < c := by linarith
  have r0 : 0 < K / (s / c) := by positivity
  have T0 : 0 < (1 + s) / c := by positivity
  have r1 : 1 / 5.1 ≤ K / (s / c) := by
    rw [div_div_eq_mul_div, le_div_iff₀ s0]
    have : 0.9866 * 0.1993 ≤ K * c := mul_le_mul hK1 n3 (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  have M1 : -1.64 ≤ log (K / (s / c)) := by
    rw [le_log_iff_exp_le r0, exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) z6_exp_numbers.2.1).trans r1
  have P : log ((1 + s) / c) + log (K / (s / c)) = log (K * (1 + 1 / s)) := by
    rw [← log_mul T0.ne' r0.ne']; congr 1; field_simp; ring
  have P0 : 0 < K * (1 + 1 / s) := by positivity
  have P1 : 1.9933 ≤ K * (1 + 1 / s) := by
    have : 1 / 0.98 ≤ 1 / s := one_div_le_one_div_of_le s0 n2
    have : 0.9866 * (1 + 1 / 0.98) ≤ K * (1 + 1 / s) := mul_le_mul hK1 (by linarith) (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  have w0 : 0 ≤ 1 / s - 1 := by rw [sub_nonneg, le_div_iff₀ s0]; linarith
  have w1 : 1 / s - 1 ≤ 0.0215 := by
    have : 1 / s ≤ 1 / 0.979 := one_div_le_one_div_of_le (by norm_num) n1
    norm_num at this ⊢; linarith
  have Mw : -0.03526 ≤ log (K / (s / c)) * (1 / s - 1) := by nlinarith
  have L : log ((1 + s) / c) + log (K / (s / c)) / s = log (K * (1 + 1 / s)) + log (K / (s / c)) * (1 / s - 1) := by rw [← P]; ring
  have E : 1.923 ≤ exp (log ((1 + s) / c) + log (K / (s / c)) / s) := by
    rw [L, exp_add, exp_log P0]
    have := add_one_le_exp (log (K / (s / c)) * (1 / s - 1))
    have : 1.9933 * 0.96474 ≤ K * (1 + 1 / s) * exp (log (K / (s / c)) * (1 / s - 1)) :=
      mul_le_mul P1 (by linarith) (by norm_num) P0.le
    norm_num at this ⊢; linarith
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  norm_num at E ⊢; linarith

theorem z6_tan_half {t : ℝ} (h : |t| < π / 2) : tan (t / 2 + π / 4) = exp (artanh (sin t)) := by
  rw [show t / 2 + π / 4 = π / 4 - -t / 2 by ring, Gen.projmath.tan_quarter (by rwa [abs_neg]), sin_neg, X2Krovak.x2_artanh_neg, neg_neg]

theorem z6_artanh_lipschitz {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) (hc : c < 1) : |artanh a - artanh b| ≤ |a - b| / (1 - c ^ 2) := by
  have c0 : 0 ≤ c := (abs_nonneg a).trans ha
  have mv := (convex_Icc (-c) c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := artanh) (f' := fun x => 1 / (1 - x ^ 2)) (C := 1 / (1 - c ^ 2))
    (fun x hx => (Gen.projmath.hasDerivAt_artanh (lt_of_le_of_lt (abs_le.mpr hx) hc)).hasDerivWithinAt) (fun x hx => ?_)
    (abs_le.mp hb) (abs_le.mp ha)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs] at mv
    rw [div_eq_inv_mul, ← one_div]; exact mv
  · have h2 : x ^ 2 ≤ c ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
    have h3 : c ^ 2 < 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith))]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The latitude on the conformal sphere, whatever `+lat_0`: for a latitude up to 1 rad its isometric latitude is at most `1.26`. -/
theorem z6_band (phi0 k0 x0 y0 : ℝ) (en m : Bool) (hp : |phi0| < π / 2) {phi : ℝ} (h : |phi| ≤ 1) :
    |(z6Kernel phi0 k0 x0 y0 en m).alpha * Gen.projmath.iso (z6Kernel phi0 k0 x0 y0 en m).e phi + log (z6Kernel phi0 k0 x0 y0 en m).k| ≤ 1.26 := by
  obtain ⟨al1, al2⟩ := z6_alpha phi0 k0 x0 y0 en m
  obtain ⟨e0, e1, e2, -⟩ := z6_e
  have hk : (z6Kernel phi0 k0 x0 y0 en m).k = tan (arcsin (sin phi0 / (z6Kernel phi0 k0 x0 y0 en m).alpha) / 2 + π / 4) /
      tan (phi0 / 2 + π / 4) ^ (z6Kernel phi0 k0 x0 y0 en m).alpha *
      ((1 + √(BESSEL_ES : ℝ) * sin phi0) / (1 - √(BESSEL_ES : ℝ) * sin phi0)) ^ ((z6Kernel phi0 k0 x0 y0 en m).alpha * √(BESSEL_ES : ℝ) / 2) := rfl
  have he : (z6Kernel phi0 k0 x0 y0 en m).e = √(BESSEL_ES : ℝ) := rfl
  rw [hk, he]
  generalize (z6Kernel phi0 k0 x0 y0 en m).alpha = α at *
  generalize hE : √(BESSEL_ES : ℝ) = e at *
  have a0 : 0 < α := by linarith
  have cp := cos_pos' hp
  have cl := cos_le_one phi0
  have py := sin_sq_add_cos_sq phi0
  have s1 : |sin phi0| < 1 := Gen.projmath.abs_sin_lt_one hp
  have q1 : |sin phi0 / α| ≤ |sin phi0| := by
    rw [abs_div, abs_of_pos a0]; exact div_le_self (abs_nonneg _) al1
  have q2 := abs_lt.mp (lt_of_le_of_lt q1 s1)
  have hu : |arcsin (sin phi0 / α)| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr q2.1, arcsin_lt_pi_div_two.mpr q2.2⟩
  have hE2 := abs_lt.mp (Gen.projmath.e_sin_lt e0 e1 phi0)
  have hr : 0 < (1 + e * sin phi0) / (1 - e * sin phi0) := div_pos (by linarith) (by linarith)
  have lk : log (tan (arcsin (sin phi0 / α) / 2 + π / 4) / tan (phi0 / 2 + π / 4) ^ α *
      ((1 + e * sin phi0) / (1 - e * sin phi0)) ^ (α * e / 2)) = artanh (sin phi0 / α) - α * artanh (sin phi0) + α * Gen.projmath.shift e phi0 := by
    rw [z6_tan_half hu, z6_tan_half hp, sin_arcsin q2.1.le q2.2.le, show α * e / 2 = 1 / 2 * e * α by ring, rpow_mul hr.le,
      stere.pow_shift e0 e1, ← exp_mul, ← exp_mul, ← exp_sub, ← exp_add, log_exp]
    ring
  rw [lk]
  have c2 : 1 - |sin phi0| ^ 2 = cos phi0 ^ 2 := by rw [sq_abs]; linarith
  have b1 : |artanh (sin phi0 / α) - artanh (sin phi0)| ≤ 0.00336 := by
    refine (z6_artanh_lipschitz q1 le_rfl s1).trans ?_
    rw [c2, div_le_iff₀ (by positivity)]
    have : |sin phi0 / α - sin phi0| ≤ α - 1 := by
      rw [show sin phi0 / α - sin phi0 = -(sin phi0 * (α - 1) / α) by field_simp; ring, abs_neg, abs_div, abs_mul, abs_of_pos a0,
        abs_of_nonneg (show 0 ≤ α - 1 by linarith), div_le_iff₀ a0]
      nlinarith [abs_nonneg (sin phi0)]
    have c3 : cos phi0 ^ 4 ≤ cos phi0 ^ 2 := by
      rw [show cos phi0 ^ 4 = cos phi0 ^ 2 * cos phi0 ^ 2 by ring]; nlinarith [sq_nonneg (cos phi0)]
    linarith
  have b2 : |(α - 1) * artanh (sin phi0)| ≤ 0.00336 := by
    have t := z6_artanh_lipschitz (a := sin phi0) (b := 0) le_rfl (by rw [abs_zero]; exact abs_nonneg _) s1
    rw [artanh_zero, sub_zero, sub_zero, c2] at t
    rw [abs_mul, abs_of_nonneg (show 0 ≤ α - 1 by linarith)]
    have t2 : |artanh (sin phi0)| ≤ 1 / cos phi0 ^ 2 := t.trans (by gcongr)
    calc (α - 1) * |artanh (sin phi0)| ≤ 0.00336 * cos phi0 ^ 4 * (1 / cos phi0 ^ 2) := mul_le_mul al2 t2 (abs_nonneg _) (by positivity)
      _ = 0.00336 * cos phi0 ^ 2 := by field_simp
      _ ≤ _ := by nlinarith
  have sh : ∀ p, |Gen.projmath.shift e p| ≤ 0.00672 := by
    intro p
    refine (Gen.projmath.shift_le e0 e1 p).trans ?_
    have t := z6_artanh_lipschitz (a := e) (b := 0) (c := e) (by rw [abs_of_nonneg e0]) (by rw [abs_zero]; exact e0) e1
    rw [artanh_zero, sub_zero, sub_zero, abs_of_nonneg e0] at t
    have t3 := (le_abs_self _).trans t
    have d : 0 < 1 - e ^ 2 := by rw [e2, z6_bessel]; norm_num
    calc e * artanh e ≤ e * (e / (1 - e ^ 2)) := by gcongr
      _ = e ^ 2 / (1 - e ^ 2) := by ring
      _ ≤ _ := by rw [e2, z6_bessel]; norm_num
  have b3 : |artanh (sin phi)| ≤ 1.235 := by
    have hpi := pi_gt_three
    have s5 := (abs_le.mp (sin_bound (x := 1 / 2) (by rw [abs_of_pos] <;> norm_num))).2
    have c5 := (abs_le.mp (cos_bound (x := 1 / 2) (by rw [abs_of_pos] <;> norm_num))).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at s5 c5
    have s0 : 0 ≤ sin (1 / 2) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
    have c0 : 0 ≤ cos (1 / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have s11 : sin 1 ≤ 0.84224 := by
      have := sin_two_mul (1 / 2 : ℝ)
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at this
      have : sin (1 / 2) * cos (1 / 2) ≤ 0.47948 * 0.87826 :=
        mul_le_mul (by norm_num at s5 ⊢; linarith) (by norm_num at c5 ⊢; linarith) c0 (by norm_num)
      norm_num at this ⊢; linarith
    have key : ∀ x : ℝ, -1 < x → x ≤ 0.84224 → artanh x ≤ 1.235 := by
      intro x h1 h2
      refine (artanh_le_artanh h1 (by norm_num) h2).trans ?_
      rw [← exp_le_exp, exp_artanh ⟨by norm_num, by norm_num⟩]
      refine le_trans ?_ z6_exp_numbers.2.2
      rw [sqrt_le_left (by norm_num)]; norm_num
    have hb := abs_le.mp h
    have l1 : sin phi ≤ sin 1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hb.2
    have l2 : -sin 1 ≤ sin phi := by rw [← sin_neg]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hb.1
    rw [abs_le]
    refine ⟨?_, key _ (by norm_num at s11 ⊢; linarith) (by linarith)⟩
    have := key (-sin phi) (by norm_num at s11 ⊢; linarith) (by linarith)
    rw [X2Krovak.x2_artanh_neg] at this; linarith
  have al3 : α - 1 ≤ 0.00336 := by
    have : cos phi0 ^ 4 ≤ 1 := pow_le_one₀ cp.le cl
    linarith
  unfold Gen.projmath.iso
  have ex : α * (artanh (sin phi) - Gen.projmath.shift e phi) + (artanh (sin phi0 / α) - α * artanh (sin phi0) + α * Gen.projmath.shift e phi0) =
      α * (artanh (sin phi) - Gen.projmath.shift e phi + Gen.projmath.shift e phi0) + (artanh (sin phi0 / α) - artanh (sin phi0)) -
        (α - 1) * artanh (sin phi0) := by ring
  rw [ex]
  have g1 := abs_le.mp b1
  have g2 := abs_le.mp b2
  have g3 := abs_le.mp b3
  have g4 := abs_le.mp (sh phi)
  have g5 := abs_le.mp (sh phi0)
  have g6 : |α * (artanh (sin phi) - Gen.projmath.shift e phi + Gen.projmath.shift e phi0)| ≤ 1.00336 * 1.24844 := by
    rw [abs_mul, abs_of_pos a0]
    refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have g7 := abs_le.mp g6
  rw [abs_le]
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g7.1, g7.2]

/-! ## The kernel and the step -/

set_option maxHeartbeats 1000000 in
/-- `Krovak.mod_round_shift` where the forward does not stop on the pole of the cone, whatever point is drawn. -/
theorem Krovak.z6_shift (self : Krovak ℝ) (hm : self.modified = true) (lam phi x y u v : ℝ)
    (ok : Krovak.forward self lam phi = .ok (x, y)) (plain : Krovak.forward { self with modified := false } lam phi = .ok (u, v)) (U : ℝ)
    (hU : U = 2 * (arctan (self.k * tan (phi / 2 + π / 4) ^ self.alpha /
      ((1 + self.e * sin phi) / (1 - self.e * sin phi)) ^ (self.alpha * self.e / 2)) - π / 4))
    (off : ¬ cos (arcsin (self.cos_ad * sin U + self.sin_ad * cos U * cos (-lam * self.alpha))) < 1.0e-12)
    (bx : |(if self.easting_northing = true then -v - 2 * self.y0 / BESSEL_A else v) * BESSEL_A - 1089000| ≤ 500000)
    (by' : |(if self.easting_northing = true then -u - 2 * self.x0 / BESSEL_A else u) * BESSEL_A - 654000| ≤ 500000) :
    ∃ u' v', Krovak.inverse self x y = Krovak.inverse { self with modified := false } u' v' ∧
      |(u' - u) * BESSEL_A| ≤ 0.02 ∧ |(v' - v) * BESSEL_A| ≤ 0.02 := by
  have eX : (X0 : ℝ) = 1089000 := by show (1089000.0 : ℝ) = 1089000; norm_num
  have eY : (Y0 : ℝ) = 654000 := by show (654000.0 : ℝ) = 654000; norm_num
  have eA : (BESSEL_A : ℝ) = 6377397.155 := rfl
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold Krovak.forward at ok plain
  simp only [hm] at ok plain
  num_at ok
  num_at plain
  simp only [Bool.false_eq_true, ite_false, ite_true, eX, eY, two] at ok plain
  rw [← hU, ite_eq_right off] at ok plain
  generalize self.rho_num / _ = rho at ok plain
  generalize self.n * _ = eps at ok plain
  generalize rho * cos eps = px at ok plain
  generalize rho * sin eps = py at ok plain
  set qx := px - (correction (px * BESSEL_A - 1089000) (py * BESSEL_A - 654000)).1 / BESSEL_A with hqx
  set qy := py - (correction (px * BESSEL_A - 1089000) (py * BESSEL_A - 654000)).2 / BESSEL_A with hqy
  set rx := qx + (correction (qx * BESSEL_A - 1089000) (qy * BESSEL_A - 654000)).1 / BESSEL_A with hrx
  set ry := qy + (correction (qx * BESSEL_A - 1089000) (qy * BESSEL_A - 654000)).2 / BESSEL_A with hry
  by_cases hen : self.easting_northing = true
  · simp only [hen, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok plain bx by'
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨rfl, rfl⟩ := plain
    have c : ∀ p o : ℝ, -(-p - 2 * o / BESSEL_A) - 2 * o / BESSEL_A = p := fun p o => by ring
    rw [c] at bx by'
    have res := correction_residual BESSEL_A px py eA bx by' qx qy hqx hqy
    refine ⟨-ry - 2 * self.x0 / BESSEL_A, -rx - 2 * self.y0 / BESSEL_A, ?_, ?_, ?_⟩
    · unfold Krovak.inverse
      simp only [hm, hen]
      num_goal
      simp only [Bool.false_eq_true, ite_false, ite_true, eX, eY, two, c, ← hrx, ← hry]
    · rw [show (-ry - 2 * self.x0 / BESSEL_A - (-py - 2 * self.x0 / BESSEL_A)) * BESSEL_A =
        -((ry - py) * BESSEL_A) by ring, abs_neg]
      exact res.2
    · rw [show (-rx - 2 * self.y0 / BESSEL_A - (-px - 2 * self.y0 / BESSEL_A)) * BESSEL_A =
        -((rx - px) * BESSEL_A) by ring, abs_neg]
      exact res.1
  · simp only [hen, ite_false, Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq] at ok plain bx by'
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨rfl, rfl⟩ := plain
    have res := correction_residual BESSEL_A px py eA bx by' qx qy hqx hqy
    refine ⟨ry, rx, ?_, res.2, res.1⟩
    unfold Krovak.inverse
    simp only [hm, hen]
    num_goal
    simp only [Bool.false_eq_true, ite_false, ite_true, eX, eY, two, ← hrx, ← hry]

/-- At a latitude of cosine at least `0.52` on the conformal sphere, a point is away from the pole of the cone and from its antipode. -/
theorem z6_off {p q s c t : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 0.505) (hq : 0 ≤ q) (h : p ^ 2 + q ^ 2 = 1) (hs : s ^ 2 + c ^ 2 = 1) (hc : 0.52 ≤ c)
    (ht : |t| ≤ 1) : ¬ cos (arcsin (q * s + p * c * t)) < 1.0e-12 := by
  have q1 : 0.863 ≤ q := le_of_sq_le_sq (by norm_num; nlinarith) hq
  have s1 : |s| ≤ 0.8542 := abs_le_of_sq_le_sq (by norm_num; nlinarith) (by norm_num)
  have m : |q * s + p * c * t| ≤ q * |s| + p * c := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hq]
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p * c)]; exact mul_le_of_le_one_right (by positivity) ht
  have d : 0.017 ≤ q * c - p * |s| := by
    have a : 0.863 * 0.52 ≤ q * c := mul_le_mul q1 hc (by norm_num) hq
    have b : p * |s| ≤ 0.505 * 0.8542 := mul_le_mul hp s1 (abs_nonneg _) (by norm_num)
    norm_num at a b ⊢; linarith
  have e : 1 - (q * |s| + p * c) ^ 2 = (q * c - p * |s|) ^ 2 := by
    have : |s| ^ 2 + c ^ 2 = 1 := by rw [sq_abs]; exact hs
    linear_combination (-(1 : ℝ)) * h * (|s| ^ 2 + c ^ 2) + (-(1 : ℝ)) * this
  have f : (q * s + p * c * t) ^ 2 ≤ (q * |s| + p * c) ^ 2 := by rw [← sq_abs (q * s + p * c * t)]; exact pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [cos_arcsin, not_lt]
  refine le_sqrt_of_sq_le ?_
  have g : (0.017 : ℝ) ^ 2 ≤ (q * c - p * |s|) ^ 2 := pow_le_pow_left₀ (by norm_num) d 2
  norm_num at g ⊢
  linarith

theorem z6_third : |(1 - √(1 - (BESSEL_ES : ℝ))) / (1 + √(1 - (BESSEL_ES : ℝ)))| ≤ 1 / 500 ∧ √(BESSEL_ES : ℝ) ^ 2 =
    4 * ((1 - √(1 - (BESSEL_ES : ℝ))) / (1 + √(1 - (BESSEL_ES : ℝ)))) / (1 + (1 - √(1 - (BESSEL_ES : ℝ))) / (1 + √(1 - (BESSEL_ES : ℝ)))) ^ 2 := by
  have a : 0.9966 ≤ √(1 - (BESSEL_ES : ℝ)) := le_sqrt_of_sq_le (by rw [z6_bessel]; norm_num)
  have b : √(1 - (BESSEL_ES : ℝ)) ≤ 1 := by rw [sqrt_le_left zero_le_one, z6_bessel]; norm_num
  have c := sq_sqrt (show (0 : ℝ) ≤ 1 - BESSEL_ES by rw [z6_bessel]; norm_num)
  obtain ⟨-, -, e2, -⟩ := z6_e
  rw [e2]
  generalize √(1 - (BESSEL_ES : ℝ)) = w at *
  constructor
  · rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; norm_num at a ⊢; linarith
  · have : 1 + w ≠ 0 := by linarith
    field_simp
    linear_combination (4 : ℝ) * c

set_option maxHeartbeats 2000000 in
/-- **`mod_krovak` there and back, the kernel**, whatever `+lat_0` and a scale of at least `0.99`: for a latitude up to 1 rad and a longitude
within 3 rad of the central meridian, when the plain `krovak` with the same parameters draws the point within 500 km, on each axis, of
`(1089000, 654000)` (southing and westing, in metres), the inverse answers with both angles within `1e-8` rad of those received. -/
theorem z6_mod_kernel (phi0 k0 x0 y0 : ℝ) (en : Bool) (hp : |phi0| < π / 2) (hk : 99 / 100 ≤ k0) (lam phi x y u v : ℝ)
    (h : |phi| ≤ 1) (hl : |lam| ≤ 3) (ok : Krovak.forward (z6Kernel phi0 k0 x0 y0 en true) lam phi = .ok (x, y))
    (plain : Krovak.forward (z6Kernel phi0 k0 x0 y0 en false) lam phi = .ok (u, v))
    (bx : |(if en = true then -v - 2 * y0 / BESSEL_A else v) * BESSEL_A - 1089000| ≤ 500000)
    (by' : |(if en = true then -u - 2 * x0 / BESSEL_A else u) * BESSEL_A - 654000| ≤ 500000) :
    ∃ lam' phi', Krovak.inverse (z6Kernel phi0 k0 x0 y0 en true) x y = .ok (lam', phi') ∧ |lam' - lam| ≤ 1e-8 ∧ |phi' - phi| ≤ 1e-8 := by
  have hpi := pi_gt_d2
  have hA : (BESSEL_A : ℝ) = 6377397.155 := rfl
  have hphi : |phi| < π / 2 := by norm_num at hpi; linarith
  have built := z6_kernel_built phi0 k0 x0 y0 en hp hk
  have band := z6_band phi0 k0 x0 y0 en false hp h
  have cone := z6_cone phi0 k0 x0 y0 en false hk
  obtain ⟨al1, al2⟩ := z6_alpha phi0 k0 x0 y0 en false
  obtain ⟨N1, N2, N3, N4, N5, N6⟩ := z6_numbers
  obtain ⟨T1, T2⟩ := z6_third
  have same : ({ z6Kernel phi0 k0 x0 y0 en true with modified := false } : Krovak ℝ) = z6Kernel phi0 k0 x0 y0 en false := rfl
  have hen : (z6Kernel phi0 k0 x0 y0 en false).easting_northing = en := rfl
  have hx0 : (z6Kernel phi0 k0 x0 y0 en false).x0 = x0 := rfl
  have hy0 : (z6Kernel phi0 k0 x0 y0 en false).y0 = y0 := rfl
  have hee : (z6Kernel phi0 k0 x0 y0 en false).e = √(BESSEL_ES : ℝ) := rfl
  have hcg : (z6Kernel phi0 k0 x0 y0 en false).cgb = (Gen.projmath.auxlat_coeffs ((1 - √(1 - (BESSEL_ES : ℝ))) / (1 + √(1 - (BESSEL_ES : ℝ))))
    .Conformal .Geographic).getD default := rfl
  have hn : 0.979 ≤ (z6Kernel phi0 k0 x0 y0 en false).n := N1
  have hsa : 0 ≤ (z6Kernel phi0 k0 x0 y0 en false).sin_ad := N4
  have hsb : (z6Kernel phi0 k0 x0 y0 en false).sin_ad ≤ 0.505 := N5
  have hca : 0 ≤ (z6Kernel phi0 k0 x0 y0 en false).cos_ad := N6
  have shift := Krovak.z6_shift (z6Kernel phi0 k0 x0 y0 en true) rfl lam phi x y u v ok plain
  rw [same] at shift
  have f1 : (z6Kernel phi0 k0 x0 y0 en true).k = (z6Kernel phi0 k0 x0 y0 en false).k := rfl
  have f2 : (z6Kernel phi0 k0 x0 y0 en true).alpha = (z6Kernel phi0 k0 x0 y0 en false).alpha := rfl
  have f3 : (z6Kernel phi0 k0 x0 y0 en true).e = (z6Kernel phi0 k0 x0 y0 en false).e := rfl
  have f4 : (z6Kernel phi0 k0 x0 y0 en true).cos_ad = (z6Kernel phi0 k0 x0 y0 en false).cos_ad := rfl
  have f5 : (z6Kernel phi0 k0 x0 y0 en true).sin_ad = (z6Kernel phi0 k0 x0 y0 en false).sin_ad := rfl
  have f6 : (z6Kernel phi0 k0 x0 y0 en true).easting_northing = en := rfl
  have f7 : (z6Kernel phi0 k0 x0 y0 en true).x0 = x0 := rfl
  have f8 : (z6Kernel phi0 k0 x0 y0 en true).y0 = y0 := rfl
  simp only [f1, f2, f3, f4, f5, f6, f7, f8] at shift
  clear ok
  generalize z6Kernel phi0 k0 x0 y0 en true = oo at *
  generalize z6Kernel phi0 k0 x0 y0 en false = o at *
  obtain ⟨b, hb⟩ : ∃ b, b = o.alpha * Gen.projmath.iso o.e phi + log o.k := ⟨_, rfl⟩
  rw [← hb] at band
  have al0 : 0 < o.alpha := by linarith
  have hU : gd b = 2 * (arctan (o.k * tan (phi / 2 + π / 4) ^ o.alpha /
      ((1 + o.e * sin phi) / (1 - o.e * sin phi)) ^ (o.alpha * o.e / 2)) - π / 4) := by
    rw [X2Krovak.x2_krovak_u o built.k built.e0 built.e1 hphi, ← hb]; unfold gd; ring
  have cb : 0.52 ≤ cos (gd b) := by
    rw [(z6_gd b).2, le_div_iff₀ (cosh_pos _)]
    have c1 : cosh b ≤ cosh 1.26 := cosh_le_cosh.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1.26)]; exact band)
    have c2 := c1.trans z6_exp_numbers.1
    rw [le_div_iff₀ (by norm_num)] at c2; linarith
  have off := z6_off (t := cos (-lam * o.alpha)) hsa hsb hca built.ad (sin_sq_add_cos_sq (gd b)) cb (abs_cos_le_one _)
  have al3 : o.alpha ≤ 1.00336 := by
    have : cos phi0 ^ 4 ≤ 1 := pow_le_one₀ (cos_pos' hp).le (cos_le_one _)
    linarith
  have lm : |lam * o.alpha| < π := by
    rw [abs_mul, abs_of_pos al0]
    have : |lam| * o.alpha ≤ 3 * 1.00336 := mul_le_mul hl al3 al0.le (by norm_num)
    norm_num at this hpi; linarith
  have there := Krovak.round_trip o built lam phi u v hphi lm (gd b) _ hU rfl off plain
  obtain ⟨u', v', hinv, du, dv⟩ := shift (gd b) hU off bx by'
  obtain ⟨X, hX⟩ : ∃ X, X = if o.easting_northing = true then -v - 2 * o.y0 / BESSEL_A else v := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = if o.easting_northing = true then -u - 2 * o.x0 / BESSEL_A else u := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = if o.easting_northing = true then -v' - 2 * o.y0 / BESSEL_A else v' := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = if o.easting_northing = true then -u' - 2 * o.x0 / BESSEL_A else u' := ⟨_, rfl⟩
  have bX : |X * BESSEL_A - 1089000| ≤ 500000 := by rw [hX, hen, hy0]; exact bx
  have bY : |Y * BESSEL_A - 654000| ≤ 500000 := by rw [hY, hen, hx0]; exact by'
  have dX : |(X - X') * BESSEL_A| ≤ 0.02 := by
    rw [hX, hX']; split
    · rw [show (-v - 2 * o.y0 / BESSEL_A - (-v' - 2 * o.y0 / BESSEL_A)) * BESSEL_A = (v' - v) * BESSEL_A by ring]; exact dv
    · rw [show (v - v') * BESSEL_A = -((v' - v) * BESSEL_A) by ring, abs_neg]; exact dv
  have dY : |(Y - Y') * BESSEL_A| ≤ 0.02 := by
    rw [hY, hY']; split
    · rw [show (-u - 2 * o.x0 / BESSEL_A - (-u' - 2 * o.x0 / BESSEL_A)) * BESSEL_A = (u' - u) * BESSEL_A by ring]; exact du
    · rw [show (u - u') * BESSEL_A = -((u' - u) * BESSEL_A) by ring, abs_neg]; exact du
  rw [abs_mul, hA, abs_of_pos (by norm_num : (0 : ℝ) < 6377397.155)] at dX dY
  have dX1 : |X - X'| ≤ 3.1362e-9 := by norm_num at dX ⊢; linarith
  have dY1 : |Y - Y'| ≤ 3.1362e-9 := by norm_num at dY ⊢; linarith
  rw [hA] at bX bY
  have g1 := abs_le.mp bX
  have g2 := abs_le.mp bY
  have g3 := abs_le.mp dX1
  have g4 := abs_le.mp dY1
  norm_num at g1 g2 g3 g4
  have X1 : 0.092 ≤ X := by norm_num; linarith [g1.1]
  have X2 : X ≤ 0.25 := by norm_num; linarith [g1.2]
  have Y1 : 0.024 ≤ Y := by norm_num; linarith [g2.1]
  have Y2 : Y ≤ 0.19 := by norm_num; linarith [g2.2]
  have X3 : 0.09 ≤ X' := by norm_num at X1 ⊢; linarith [g3.2]
  have X4 : X' ≤ 0.26 := by norm_num at X2 ⊢; linarith [g3.1]
  have Y3 : 0.02 ≤ Y' := by norm_num at Y1 ⊢; linarith [g4.2]
  have Y4 : Y' ≤ 0.2 := by norm_num at Y2 ⊢; linarith [g4.1]
  have X0p : 0 < X := by linarith
  have Y0p : 0 < Y := by linarith
  have X0p' : 0 < X' := by linarith
  have Y0p' : 0 < Y' := by linarith
  have i1 := Krovak.z6_inverse o built u v X Y (by positivity) hX hY
  have i2 := Krovak.z6_inverse o built u' v' X' Y' (by positivity) hX' hY'
  rw [there] at i1
  simp only [Except.ok.injEq, Prod.mk.injEq] at i1
  obtain ⟨j1, j2⟩ := i1
  have chiE : 2 * arctan (chi o.e phi) - π / 2 = gd (Gen.projmath.iso o.e phi) := by
    rw [z6_chi built.e0 built.e1 hphi]; rfl
  rw [chiE] at j2
  have gg : Gen.projmath.Gentle o.cgb := hcg ▸ Gen.projmath.gentle_chi_to_phi (T1.trans (by norm_num))
  have chiX : o.chiAt X Y = gd (Gen.projmath.iso o.e phi) := by
    have a := gg.slope (gd (Gen.projmath.iso o.e phi)) (o.chiAt X Y)
    rw [j2, sub_self, zero_sub, abs_neg] at a
    have : |gd (Gen.projmath.iso o.e phi) - o.chiAt X Y| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    linarith [abs_eq_zero.mp this]
  have cu : 0.52 ≤ cos (o.uAt X Y) := by
    obtain ⟨r, e, b', -, -, -, -, -, -, -, -, hub, hc, -⟩ := o.z6_point built hn X Y X0p Y0p
    have := z6_gd_inj (hc.symm.trans chiX)
    rw [built.k_pow, log_rpow built.k] at this
    have bb : b' = b := by
      rw [hb, ← this]; field_simp; ring
    rw [hub, bb]; exact cb
  obtain ⟨m1, m2⟩ := o.z6_moved built hn al1 cone (X := X) (Y := Y) (X' := X') (Y' := Y') (by linarith) X3 Y0p Y0p' (by nlinarith) (by nlinarith)
    dX1 dY1 cu
  refine ⟨_, _, hinv.trans i2, ?_, ?_⟩
  · rw [j1, show -o.vAt X' Y' / o.alpha - -o.vAt X Y / o.alpha = (o.vAt X Y - o.vAt X' Y') / o.alpha by ring, abs_div, abs_of_pos al0,
      div_le_iff₀ al0]
    norm_num at m1 ⊢; linarith
  · have w1 := gg.slope (o.chiAt X' Y') (o.chiAt X Y)
    have w2 := z6_gauss (phi := phi) T1 built.e0 built.e1 (by rw [hee]; exact T2) h
    rw [← hcg, ← chiX] at w2
    have w3 : 32600 * |(1 - √(1 - (BESSEL_ES : ℝ))) / (1 + √(1 - (BESSEL_ES : ℝ)))| ^ 7 ≤ 1e-13 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) T1 7) (by norm_num)).trans (by norm_num)
    rw [abs_sub_comm (o.chiAt X' Y')] at w1
    have z1 := abs_le.mp w1
    have z2 := abs_le.mp (w2.trans w3)
    have z3 := abs_le.mp m2
    rw [abs_le]
    norm_num at z1 z2 z3 m2 ⊢
    constructor <;> linarith [z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]

end ProjModel.Gen.projections.krovak

namespace ProjModel.Gen.projections

open Real LemmasB LotC

/-- The central meridian that `krovak` and `mod_krovak` use: `+lon_0` when it is written, else 42.5 degrees east of Ferro. -/
noncomputable def z6_krovak_lam0 (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) : ℝ :=
  if Gen.engine.Params.flag (α := ℝ) params "lon_0" = true then f.lam0 else 0.7417649320975901 - 0.308341501185665

/-- **`+proj=mod_krovak` from its parameters**, whatever the ellipsoid, `+lat_0`, `+lon_0`, `+pm`, `+lon_wrap`, `+x_0`, `+y_0`, units, with or
without `+czech` and `+over`, a scale `+k_0` of at least `0.99` and no `+geoc`. For a latitude up to 1 rad (57.3 degrees) and a longitude within 3
rad of the central meridian, when `+proj=krovak` with the same parameters draws the point at `d0`, of southing and westing (in metres, the false
origin taken off) within 500 km of 1089000 and of 654000, what `mod_krovak` draws comes back within `1e-8` rad (6 cm on the Earth) in latitude and
in longitude, the longitude up to `k` whole turns, the height and the time exactly. With `+over`, `k = 0`; without it, what comes back is in the
turn around 0. -/
theorem z6_mod_krovak (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st st0 : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : krovak.build "mod_krovak" params f = .ok (some st))
    (hb0 : krovak.build "krovak" params f = .ok (some st0)) (hp : |f.phi0| < π / 2) (hk : 99 / 100 ≤ f.k0) (hg : f.geoc = false)
    (c d d0 : Gen.engine.Coord ℝ) (hy : |c.y| ≤ 1) (hl : |z3_lam { f with lam0 := z6_krovak_lam0 params f } c.x| ≤ 3)
    (ok : st.forward c = .ok d) (ok0 : st0.forward c = .ok d0)
    (south : |(if Gen.engine.Params.flag (α := ℝ) params "czech" = true then f.to_meter * d0.y - f.y0 else -(f.to_meter * d0.y) - f.y0) - 1089000| ≤
      500000)
    (west : |(if Gen.engine.Params.flag (α := ℝ) params "czech" = true then f.to_meter * d0.x - f.x0 else -(f.to_meter * d0.x) - f.x0) - 654000| ≤
      500000) :
    ∃ (x' phi' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := phi' } ∧ |x' - (c.x + 2 * π * k)| ≤ 1e-8 ∧ |phi' - c.y| ≤ 1e-8 ∧
      (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨phi0, k0, lam0, en, b, p1, p2, vb, hba, hlam, hen, both⟩ := krovak.z6_build params f hp hk
  rw [both "mod_krovak" true (Or.inr ⟨rfl, rfl⟩)] at hb
  rw [both "krovak" false (Or.inl ⟨rfl, rfl⟩)] at hb0
  cases hb
  cases hb0
  have hlam' : lam0 = z6_krovak_lam0 params f := hlam
  subst hlam'
  have ha : b.a * b.ra = 1 := by rw [mul_comm]; exact vb.ra
  have hA : (krovak.BESSEL_A : ℝ) = b.a := hba.symm
  have hy' : |c.y| ≤ π / 2 := hy.trans (by linarith [pi_gt_three])
  have dr := z4_drawn { f with lam0 := z6_krovak_lam0 params f, earth := b, factor_es := b.es', factor_one_es := b.one_es } ha hu hr hg _ c d hy' ok
  have dr0 := z4_drawn { f with lam0 := z6_krovak_lam0 params f, earth := b, factor_es := b.es', factor_one_es := b.one_es }
    ha hu hr hg _ c d0 hy' ok0
  have a0 : b.a ≠ 0 := vb.a.ne'
  have scale : ∀ w o : ℝ, (if en = true then -((w - o) * b.ra) - 2 * o / krovak.BESSEL_A else (w - o) * b.ra) * krovak.BESSEL_A =
      if Gen.engine.Params.flag (α := ℝ) params "czech" = true then w - o else -w - o := by
    intro w o
    have e1 : (w - o) * b.ra * b.a = w - o := by rw [mul_assoc, vb.ra, mul_one]
    rw [hA, hen]
    cases Gen.engine.Params.flag (α := ℝ) params "czech" with
    | true => simpa using e1
    | false =>
      simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      rw [sub_mul, neg_mul, e1, div_mul_cancel₀ _ a0]; ring
  obtain ⟨lam', phi', hI, e1, e2⟩ := krovak.z6_mod_kernel phi0 k0 f.x0 f.y0 en p1 p2 _ _ _ _ _ _ hy hl dr dr0
    (by rw [scale]; exact south) (by rw [scale]; exact west)
  obtain ⟨x', k, inv, hx, k1, k2⟩ := z6_back { f with lam0 := z6_krovak_lam0 params f, earth := b, factor_es := b.es', factor_one_es := b.one_es }
    ha hu hv hr hg _ c d hy' ok lam' phi' (fun x y hF => by
      rw [dr] at hF
      simp only [Except.ok.injEq, Prod.mk.injEq] at hF
      rw [← hF.1, ← hF.2]; exact hI)
  exact ⟨x', phi', k, inv, by rw [hx]; exact e1, e2, k1, k2⟩

end ProjModel.Gen.projections
