import ProjProofs.Projections.Z6Nsper

/-! # `cart` read at any point that is not inside the ellipsoid, the axis and the poles included -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.X3Eye

open Real LemmasB X3Bowring

/-- The height that `cart` reads within `1e-6` of the poles. -/
theorem z6_code_pole (e : Gen.ellipsoid.Ellipsoid ℝ) (x y z P Z b lam X Y N : ℝ) (hP : 0 < P) (hb : 1 - e.f = b)
    (k1 : x * e.ra = P * cos lam) (k2 : y * e.ra = P * sin lam) (k3 : z * e.ra = Z)
    (hN : N = √(Z ^ 2 + (P * b) ^ 2)) (hN0 : 0 < N) (hX : X = P - e.es * (P * b / N) ^ 3)
    (hY : Y = Z + e.es / (1 - e.es) * b * (Z / N) ^ 3) (hX0 : 0 < X) (low : cos (arctan (Y / X)) < 1.0e-6) :
    (Gen.engine.cartesian_to_geodetic e x y z).2.2 =
      |z| - e.a * √((cos (arctan (Y / X)) ^ 2 + b ^ 4 * sin (arctan (Y / X)) ^ 2) / (cos (arctan (Y / X)) ^ 2 +
          b ^ 2 * sin (arctan (Y / X)) ^ 2)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = √(Y * Y + X * X) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact sqrt_pos.mpr (by nlinarith [mul_pos hX0 hX0, mul_self_nonneg Y])
  have er : √(1 + (Y / X) ^ 2) = R / X := by
    rw [show 1 + (Y / X) ^ 2 = (Y * Y + X * X) / X ^ 2 by field_simp; ring, sqrt_div' _ (sq_nonneg _),
      sqrt_sq hX0.le, ← hR]
  have cpsi : X * (1 / R) = cos (arctan (Y / X)) := by rw [cos_arctan, er]; field_simp
  have spsi : Y * (1 / R) = sin (arctan (Y / X)) := by rw [sin_arctan, er]; field_simp
  have hroot : √(P * cos lam * (P * cos lam) + P * sin lam * (P * sin lam)) = P := by
    rw [show P * cos lam * (P * cos lam) + P * sin lam * (P * sin lam) = P ^ 2 by
      linear_combination P ^ 2 * sin_sq_add_cos_sq lam, sqrt_sq hP.le]
  have hnn : √(Z * Z + P * b * (P * b)) = N := by rw [hN]; congr 1; ring
  have hyy : Z + e.es / (1 - e.es) * b * (Z * (1 / N)) * (Z * (1 / N)) * (Z * (1 / N)) = Y := by rw [hY]; ring
  have hxx : P - e.es * (P * b * (1 / N)) * (P * b * (1 / N)) * (P * b * (1 / N)) = X := by rw [hX]; ring
  clear hN hX hY er
  simp only [Gen.engine.cartesian_to_geodetic, Gen.engine.geocentric_radius, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a',
    Gen.ellipsoid.Ellipsoid.ra', Gen.ellipsoid.Ellipsoid.flattening, Gen.ellipsoid.Ellipsoid.e2s]
  num_goal
  rw [k1, k2, k3, hroot, hb, hnn]
  simp only [hN0.ne', not_false_eq_true, ite_true, hyy, hxx, ite_eq_right (not_le.mpr hX0), ← hR, hR0.ne', cpsi, spsi]
  rw [ite_eq_left low]
  congr 3
  ring

/-- Within `1e-6` of a pole the radius of the ellipsoid stands for the vertical: what is lost is under `1e-12` of the distance. -/
theorem z6_pole_height {E b w S C H c s : ℝ} (m : Meridian E b w S C H) (H0 : 0 ≤ H) (hc : 0 ≤ c) (c6 : c ≤ 1 / 1000000) (sc : s ^ 2 + c ^ 2 = 1)
    (near : 99 / 100 * C ≤ c) :
    |(|zz b w S H| - √((c ^ 2 + b ^ 4 * s ^ 2) / (c ^ 2 + b ^ 2 * s ^ 2))) - H| ≤ 1 / 1000000000000 * (1 + H) := by
  obtain ⟨-, b1, hb, hbw, hw1⟩ := m.x3_sizes
  have hw := m.w0
  have b0 := m.b0
  have b2 := m.b2
  have E0 := m.E0
  have E1 := m.E1
  have C0 := m.C0
  have C6 : C ≤ 102 / 100000000 := by linarith
  have C2 : C ^ 2 ≤ 105 / 100000000000000 := by nlinarith
  have c2 : c ^ 2 ≤ 1 / 1000000000000 := by nlinarith
  obtain ⟨T, hT⟩ : ∃ T, T = |S| := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ abs_nonneg _
  have T2 : T ^ 2 = 1 - C ^ 2 := by rw [hT, sq_abs]; linarith [m.sc]
  have T9 : T ≤ 1 := by by_contra q; push_neg at q; linarith [mul_self_lt_mul_self zero_le_one q, sq_nonneg C, sq T]
  have T3 : 0 ≤ 1 - T := by linarith
  have T8 : 999 / 1000 ≤ T := by
    have : T ^ 2 ≤ T := by rw [sq]; exact mul_le_of_le_one_left T0 T9
    linarith
  have T1 : 1 - T ≤ 53 / 100000000000000 := by
    have k : (1 - T) * (1999 / 1000) ≤ (1 - T) * (1 + T) := mul_le_mul_of_nonneg_left (by linarith) T3
    linarith [show (1 - T) * (1 + T) = 1 - T ^ 2 by ring]
  have wb : w - b ≤ 55 / 10000000000000000 := by
    have k : (w - b) * (w + b) ≤ 1 / 100 * (105 / 100000000000000) := by
      rw [show (w - b) * (w + b) = w ^ 2 - b ^ 2 by ring, m.w2, b2, show 1 - E * S ^ 2 - (1 - E) = E * C ^ 2 by linear_combination (-E) * m.sc]
      exact mul_le_mul E1 C2 (sq_nonneg _) (by norm_num)
    have := mul_le_mul_of_nonneg_left (by linarith : 198 / 100 ≤ w + b) (sub_nonneg.mpr hbw)
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = 1 / w * b ^ 2 := ⟨_, rfl⟩
  have nw : n * w = b ^ 2 := by rw [hn]; field_simp
  have n1 : n ≤ b := by
    have : n * w ≤ b * w := by rw [nw, sq]; exact mul_le_mul_of_nonneg_left hbw b0.le
    exact le_of_mul_le_mul_right this hw
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have n2 : b - 6 / 1000000000000000 ≤ n := by
    have : n * (w - b) ≤ 1 * (w - b) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have : (b - n) * b = n * (w - b) := by linear_combination -nw
    have : (b - n) * (9949 / 10000) ≤ (b - n) * b := mul_le_mul_of_nonneg_left hb (by linarith)
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = √((c ^ 2 + b ^ 4 * s ^ 2) / (c ^ 2 + b ^ 2 * s ^ 2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = c ^ 2 + b ^ 2 * s ^ 2 := ⟨_, rfl⟩
  have d0 : 99 / 100 ≤ D := by
    have : 99 / 100 * s ^ 2 ≤ b ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
    linarith [sq_nonneg c]
  have R0 : 0 ≤ R := hR ▸ sqrt_nonneg _
  have R2 : R ^ 2 * D = c ^ 2 + b ^ 4 * s ^ 2 := by
    rw [hR, sq_sqrt (by positivity), ← hD, div_mul_cancel₀ _ (by linarith)]
  have R3 : R ^ 2 - b ^ 2 = E * c ^ 2 / D := by
    rw [eq_div_iff (by linarith)]; rw [hD] at R2 ⊢; linear_combination R2 - c ^ 2 * b2
  have R4 : 0 ≤ R ^ 2 - b ^ 2 := by rw [R3]; exact div_nonneg (mul_nonneg E0 (sq_nonneg c)) (by linarith)
  have R5 : R ^ 2 - b ^ 2 ≤ 2 / 100000000000000 := by
    have : E * c ^ 2 ≤ 1 / 100 * (1 / 1000000000000) := mul_le_mul E1 c2 (sq_nonneg _) (by norm_num)
    rw [R3, div_le_iff₀ (by linarith)]
    linarith
  have R6 : b ≤ R := le_of_sq_le_sq (by linarith) R0
  have R7 : R - b ≤ 2 / 100000000000000 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ R + b) (sub_nonneg.mpr R6)
    linarith [show (R - b) * (R + b) = R ^ 2 - b ^ 2 by ring]
  rw [← hR, show |zz b w S H| = (n + H) * T by unfold zz; rw [← hn, abs_mul, abs_of_nonneg (by linarith), ← hT]]
  have k1 : (n + H) * (1 - T) ≤ (1 + H) * (53 / 100000000000000) := mul_le_mul (by linarith) T1 T3 (by linarith)
  have k2 : 0 ≤ (n + H) * (1 - T) := mul_nonneg (by linarith) T3
  rw [abs_le]
  constructor <;> linarith [show (n + H) * T = (n + H) - (n + H) * (1 - T) by ring]

/-- `cart` at a height of 0 or more, off the axis, the neighbourhood of the poles included. -/
theorem z6_cart_high (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (lam phi h : ℝ) (h1 : -π < lam)
    (h2 : lam ≤ π) (hp : |phi| < π / 2) (hh : 0 ≤ h) :
    let p := above e lam phi h
    let q := Gen.engine.cartesian_to_geodetic e p.1 p.2.1 p.2.2
    q.1 = lam ∧ |q.2.1 - phi| ≤ e.es ^ 3 * h ^ 2 * e.a / (e.a + h) ^ 3 ∧
      |q.2.2 - h| ≤ 4 * e.es ^ 3 * h ^ 2 * e.a / (e.a + h) ^ 2 + 1e-12 * (e.a + h) := by
  intro p q
  obtain ⟨x1, x2, -⟩ := x3_cart_any_height e hs lam phi h h1 h2 hp (by linarith [hs.a])
  refine ⟨x1, x2, ?_⟩
  obtain ⟨ha, hE0, hE1, hf, hra⟩ := hs
  have hc := cos_pos' hp
  have hsc := sin_sq_add_cos_sq phi
  have hwpos : 0 < 1 - e.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(1 - e.es) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact sqrt_pos.mpr (by linarith)
  have hb2 : b ^ 2 = 1 - e.es := by rw [hb]; exact sq_sqrt (by linarith)
  have H0 : 0 ≤ h / e.a := by positivity
  have m : Meridian e.es b w (sin phi) (cos phi) (h / e.a) :=
    ⟨hE0, hE1, hb0, hb2, by rw [hw]; exact sqrt_pos.mpr hwpos, by rw [hw]; exact sq_sqrt hwpos.le, hsc, hc, by linarith⟩
  have hpp := m.x3_p_pos
  have hbf : 1 - e.f = b := by rw [hf, hb]; ring
  have hq : p = _ := x3_b_forward e lam phi h
  rw [← hw] at hq
  have k1 : p.1 * (1 / e.a) = pp w (cos phi) (h / e.a) * cos lam := by
    rw [hq]; unfold pp; field_simp
  have k2 : p.2.1 * (1 / e.a) = pp w (cos phi) (h / e.a) * sin lam := by
    rw [hq]; unfold pp; field_simp
  have k3 : p.2.2 * (1 / e.a) = zz b w (sin phi) (h / e.a) := by
    rw [hq]; unfold zz; rw [hb2]; field_simp
  have hx := m.x3_x_pos
  have hn := m.x3_norm_pos
  have hY : yy e.es b w (sin phi) (cos phi) (h / e.a) = zz b w (sin phi) (h / e.a) +
      e.es / (1 - e.es) * b * (zz b w (sin phi) (h / e.a) / nn b w (sin phi) (cos phi) (h / e.a)) ^ 3 := by
    unfold yy su; rw [← hb2]; field_simp
  have code := x3_b_code e p.1 p.2.1 p.2.2 _ _ b lam (xx e.es b w (sin phi) (cos phi) (h / e.a))
    (yy e.es b w (sin phi) (cos phi) (h / e.a)) (nn b w (sin phi) (cos phi) (h / e.a)) hpp hbf (hra ▸ k1) (hra ▸ k2)
    (hra ▸ k3) rfl hn rfl hY hx
  have pole := z6_code_pole e p.1 p.2.1 p.2.2 _ _ b lam (xx e.es b w (sin phi) (cos phi) (h / e.a))
    (yy e.es b w (sin phi) (cos phi) (h / e.a)) (nn b w (sin phi) (cos phi) (h / e.a)) hpp hbf (hra ▸ k1) (hra ▸ k2)
    (hra ▸ k3) rfl hn rfl hY hx
  have ang := m.x3_angle phi hp rfl rfl
  have at0 := cos_arctan_pos (yy e.es b w (sin phi) (cos phi) (h / e.a) / xx e.es b w (sin phi) (cos phi) (h / e.a))
  set psi := arctan (yy e.es b w (sin phi) (cos phi) (h / e.a) / xx e.es b w (sin phi) (cos phi) (h / e.a)) with hpsi
  have hall : q.2.1 = psi ∧ (1.0e-6 ≤ cos psi → q.2.2 = e.a * (pp w (cos phi) (h / e.a) / cos psi -
      1 / √(1 - e.es * sin psi ^ 2))) := code
  have hw2pos : 0 < 1 - e.es * sin psi ^ 2 := by nlinarith [sin_sq_le_one psi, sq_nonneg (sin psi)]
  obtain ⟨c1, c2⟩ := m.x3_height phi psi √(1 - e.es * sin psi ^ 2) rfl rfl (sqrt_pos.mpr hw2pos) (sq_sqrt hw2pos.le) ang
  have T0 : 0 ≤ 4 * e.es ^ 3 * h ^ 2 * e.a / (e.a + h) ^ 2 := by positivity
  have U0 : 0 ≤ 1e-12 * (e.a + h) := by positivity
  rcases le_or_gt 1.0e-6 (cos psi) with far | near
  · rw [hall.2 far]
    have e1 : e.a * (pp w (cos phi) (h / e.a) / cos psi - 1 / √(1 - e.es * sin psi ^ 2)) - h =
        e.a * (pp w (cos phi) (h / e.a) / cos psi - 1 / √(1 - e.es * sin psi ^ 2) - h / e.a) := by field_simp
    rw [e1, abs_mul, abs_of_pos ha]
    refine ((mul_le_mul_of_nonneg_left c2 ha.le).trans (le_of_eq ?_)).trans (le_add_of_nonneg_right U0)
    rw [show 1 + h / e.a = (e.a + h) / e.a by field_simp]; field_simp
  · have height : q.2.2 = _ := pole near
    have k := z6_pole_height m H0 at0.le (by norm_num at near ⊢; linarith) (sin_sq_add_cos_sq psi) c1
    have za : |p.2.2| = e.a * |zz b w (sin phi) (h / e.a)| := by
      rw [← k3, abs_mul, abs_of_pos (by positivity : 0 < 1 / e.a)]; field_simp
    rw [height, za, show ∀ u v : ℝ, e.a * u - e.a * v - h = e.a * (u - v - h / e.a) from fun u v => by field_simp, abs_mul, abs_of_pos ha]
    refine ((mul_le_mul_of_nonneg_left k ha.le).trans (le_of_eq ?_)).trans (le_add_of_nonneg_left T0)
    field_simp; norm_num

/-- `cart` on the axis, at a pole or above. -/
theorem z6_cart_axis (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (z : ℝ) (out : ¬ Inside e (0, 0, z)) :
    ∃ psi H, |psi| ≤ π / 2 ∧ 0 ≤ H ∧ (0, 0, z) = above e 0 psi H ∧ Gen.engine.cartesian_to_geodetic e 0 0 z = (0, psi, H) := by
  obtain ⟨ha, hE0, hE1, hf, hra⟩ := hs
  obtain ⟨b, hb⟩ : ∃ b, b = √(1 - e.es) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact sqrt_pos.mpr (by linarith)
  have hb2 : b ^ 2 = 1 - e.es := by rw [hb]; exact sq_sqrt (by linarith)
  have hbf : 1 - e.f = b := by rw [hf, hb]; ring
  have far : e.a * b ≤ |z| := by
    unfold Inside at out
    simp only [not_lt] at out
    rw [← hb2] at out
    norm_num at out
    rw [le_div_iff₀ (by positivity), ← mul_pow] at out
    exact le_of_sq_le_sq (by rwa [sq_abs]) (abs_nonneg _)
  have zn : z ≠ 0 := by rintro rfl; rw [abs_zero] at far; linarith [mul_pos ha hb0]
  have ra0 : 0 < e.ra := by rw [hra]; positivity
  refine ⟨(if 0 ≤ z then 1 else -1) * (π / 2), |z| - e.a * b, ?_, by linarith, ?_, ?_⟩
  · split_ifs <;> simp [abs_of_pos pi_pos, abs_div]
  · rw [x3_e_above]
    have s1 : sin ((if 0 ≤ z then 1 else -1) * (π / 2)) = if 0 ≤ z then 1 else -1 := by split_ifs <;> simp
    have c1 : cos ((if 0 ≤ z then 1 else -1) * (π / 2)) = 0 := by split_ifs <;> simp
    have s2 : (if 0 ≤ z then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [s1, c1, s2, mul_one, ← hb, ← hb2]
    simp only [mul_zero, zero_mul, Prod.mk.injEq, true_and]
    rw [show e.a / b * b ^ 2 = e.a * b by field_simp]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  · have a0 : e.ra ≠ 0 := ra0.ne'
    have nr : √(z * e.ra * (z * e.ra)) = |z| * e.ra := by rw [← sq, sqrt_sq_eq_abs, abs_mul, abs_of_pos ra0]
    have nr0 : |z| * e.ra ≠ 0 := mul_ne_zero (abs_ne_zero.mpr zn) a0
    have rad : √(b * b * (b * b) / (b * b)) = b := by rw [show b * b * (b * b) / (b * b) = b ^ 2 by field_simp, sqrt_sq hb0.le]
    have argz : Complex.arg (⟨0, 0⟩ : ℂ) = 0 := Complex.arg_zero
    simp only [Gen.engine.cartesian_to_geodetic, Gen.engine.geocentric_radius, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', Gen.ellipsoid.Ellipsoid.flattening, Gen.ellipsoid.Ellipsoid.e2s]
    num_goal
    rw [hbf]
    simp only [zero_mul, mul_zero, add_zero, sqrt_zero, nr, nr0, not_false_eq_true, ite_true, sub_zero, le_refl]
    have s1 : (if 0 ≤ z then (1 : ℝ) else -1) * (if 0 ≤ z then 1 else -1) = 1 := by split_ifs <;> norm_num
    rw [s1, argz, ite_eq_left (by norm_num : (0 : ℝ) < 1.0e-6), mul_one, zero_add, zero_add, rad]

/-- `cart` read at any point that is not inside the ellipsoid, the axis included: the longitude is exact, the latitude is wrong by at most `es³ H² a /
(a + H)³` radian, the height by at most `4 es³ H² a / (a + H)² + 1e-12 (a + H)`. -/
theorem z6_read (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (p : V) (out : ¬ Inside e p) :
    let g := Gen.engine.cartesian_to_geodetic e p.1 p.2.1 p.2.2
    ∃ psi H, |psi| ≤ π / 2 ∧ 0 ≤ H ∧ p = above e g.1 psi H ∧ |g.2.1 - psi| ≤ e.es ^ 3 * H ^ 2 * e.a / (e.a + H) ^ 3 ∧
      |g.2.2 - H| ≤ 4 * e.es ^ 3 * H ^ 2 * e.a / (e.a + H) ^ 2 + 1e-12 * (e.a + H) := by
  intro g
  have a0 := hs.a
  have E0 := hs.es0
  by_cases axis : p.1 ≠ 0 ∨ p.2.1 ≠ 0
  · obtain ⟨l, psi, H, l1, l2, p1, H0, foot⟩ := z6_foot e hs.a hs.es0 (by linarith [hs.es1]) p out axis
    have b := z6_cart_high e hs l psi H l1 l2 p1 H0
    simp only [← foot] at b
    obtain ⟨b1, b2, b3⟩ := b
    exact ⟨psi, H, p1.le, H0, by rw [foot]; congr 1; exact b1.symm, b2, b3⟩
  · push_neg at axis
    obtain ⟨x, y, z⟩ := p
    obtain ⟨rfl, rfl⟩ := axis
    obtain ⟨psi, H, h1, h2, h3, h4⟩ := z6_cart_axis e hs z out
    have hg : g = (0, psi, H) := h4
    rw [hg]
    refine ⟨psi, H, h1, h2, h3, ?_, ?_⟩
    · simp only [sub_self, abs_zero]; positivity
    · simp only [sub_self, abs_zero]; positivity

end ProjModel.X3Eye
