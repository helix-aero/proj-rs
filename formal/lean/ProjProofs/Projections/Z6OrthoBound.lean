import ProjProofs.Projections.Z6OrthoNewton

/-! # `ortho` on an ellipsoid, oblique aspect: how near its place the inverse comes -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.Gen.projections.ortho

open Real LemmasB PaOrthoEll

private theorem root {es phi : ℝ} (h0 : 0 ≤ es) (h1 : es ≤ 1 / 10) :
    0 < √(1 - es * sin phi * sin phi) ∧ √(1 - es * sin phi * sin phi) ^ 2 = 1 - es * sin phi * sin phi ∧
      947 / 1000 ≤ √(1 - es * sin phi * sin phi) := by
  have s := sin_sq_le_one phi
  have t : 947 / 1000 * (947 / 1000) ≤ 1 - es * sin phi * sin phi := by nlinarith [sq_nonneg (sin phi)]
  have r : 947 / 1000 ≤ √(1 - es * sin phi * sin phi) := by
    rw [show (947 / 1000 : ℝ) = √(947 / 1000 * (947 / 1000)) by rw [sqrt_mul_self]; norm_num]
    exact sqrt_le_sqrt t
  exact ⟨by linarith, sq_sqrt (by linarith), r⟩

private theorem radius {es phi : ℝ} (h0 : 0 ≤ es) (h1 : es ≤ 1 / 10) : 0 < z6N es phi ∧ z6N es phi ≤ 1057 / 1000 := by
  obtain ⟨w0, -, w1⟩ := root (phi := phi) h0 h1
  unfold z6N
  exact ⟨by positivity, by rw [div_le_iff₀ w0]; linarith⟩

private theorem curvature {es phi : ℝ} (h0 : 0 ≤ es) (h1 : es ≤ 1 / 10) : 0 ≤ z6M es phi ∧ z6M es phi ≤ 1057 / 1000 := by
  obtain ⟨n0, n1⟩ := radius (phi := phi) h0 h1
  have s := sin_sq_le_one phi
  have q : 1 - es ≤ 1 - es * sin phi * sin phi := by nlinarith [sq_nonneg (sin phi)]
  have q0 : 0 < 1 - es * sin phi * sin phi := by linarith
  unfold z6M
  refine ⟨div_nonneg (mul_nonneg (by linarith) n0.le) q0.le, ?_⟩
  rw [div_le_iff₀ q0]
  nlinarith

private theorem radius_moves {es p q : ℝ} (h0 : 0 ≤ es) (h1 : es ≤ 1 / 10) : |z6N es q - z6N es p| ≤ 1 / 8 * |q - p| := by
  obtain ⟨v0, v2, v1⟩ := root (phi := p) h0 h1
  obtain ⟨w0, w2, w1⟩ := root (phi := q) h0 h1
  have d : z6N es q - z6N es p = es * (sin q - sin p) * (sin q + sin p) /
      (√(1 - es * sin p * sin p) * √(1 - es * sin q * sin q) * (√(1 - es * sin p * sin p) + √(1 - es * sin q * sin q))) := by
    unfold z6N
    generalize √(1 - es * sin p * sin p) = v at *
    generalize √(1 - es * sin q * sin q) = w at *
    have : v + w ≠ 0 := by linarith
    field_simp
    linear_combination v2 - w2
  have b : (16 / 10 : ℝ) ≤ √(1 - es * sin p * sin p) * √(1 - es * sin q * sin q) * (√(1 - es * sin p * sin p) + √(1 - es * sin q * sin q)) := by
    have := mul_le_mul v1 w1 (by norm_num) v0.le
    nlinarith
  rw [d, abs_div, abs_of_pos (by linarith : (0 : ℝ) < √(1 - es * sin p * sin p) * √(1 - es * sin q * sin q) *
    (√(1 - es * sin p * sin p) + √(1 - es * sin q * sin q))), div_le_iff₀ (by linarith), abs_mul, abs_mul, abs_of_nonneg h0]
  have a1 : |sin q - sin p| ≤ |q - p| := by
    have := abs_sin_sub_sin_le q p
    exact this
  have a2 : |sin q + sin p| ≤ 2 := (abs_add_le _ _).trans (by linarith [abs_sin_le_one q, abs_sin_le_one p])
  have a3 : es * |sin q - sin p| * |sin q + sin p| ≤ 1 / 10 * |q - p| * 2 := by
    refine mul_le_mul (mul_le_mul h1 a1 (abs_nonneg _) (by norm_num)) a2 (abs_nonneg _) (by positivity)
  nlinarith [abs_nonneg (q - p)]

private theorem times_moves {n n' u u' d e : ℝ} (n0 : 0 < n') (n1 : n' ≤ 1057 / 1000) (hn : |n' - n| ≤ 1 / 8 * d) (hu : |u' - u| ≤ e)
    (u1 : |u| ≤ 1) : |n' * u' - n * u| ≤ 1057 / 1000 * e + 1 / 8 * d := by
  have e0 := (abs_nonneg _).trans hu
  rw [show n' * u' - n * u = n' * (u' - u) + (n' - n) * u by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos n0]; exact mul_le_mul n1 hu (abs_nonneg _) (by norm_num)
  · rw [abs_mul]
    calc _ ≤ |n' - n| * 1 := mul_le_mul_of_nonneg_left u1 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hn

private theorem two_moves (p q l m : ℝ) : |cos q * sin m - cos p * sin l| ≤ |q - p| + |m - l| ∧
    |cos q * cos m - cos p * cos l| ≤ |q - p| + |m - l| := by
  have c1 : |cos q - cos p| ≤ |q - p| := abs_cos_sub_cos_le q p
  have s2 : |sin m - sin l| ≤ |m - l| := abs_sin_sub_sin_le m l
  have c2 : |cos m - cos l| ≤ |m - l| := abs_cos_sub_cos_le m l
  constructor
  · rw [show cos q * sin m - cos p * sin l = (cos q - cos p) * sin m + cos p * (sin m - sin l) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_mul_of_nonneg_left (abs_sin_le_one m) (abs_nonneg _)).trans (by linarith)
    · exact (mul_le_mul_of_nonneg_right (abs_cos_le_one p) (abs_nonneg _)).trans (by linarith)
  · rw [show cos q * cos m - cos p * cos l = (cos q - cos p) * cos m + cos p * (cos m - cos l) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_mul_of_nonneg_left (abs_cos_le_one m) (abs_nonneg _)).trans (by linarith)
    · exact (mul_le_mul_of_nonneg_right (abs_cos_le_one p) (abs_nonneg _)).trans (by linarith)

private theorem abs3 {a b c A B C : ℝ} (h1 : |a| ≤ A) (h2 : |b| ≤ B) (h3 : |c| ≤ C) : |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  have A0 := (abs_nonneg _).trans h1
  have B0 := (abs_nonneg _).trans h2
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) A0) h3 (abs_nonneg _) (mul_nonneg A0 B0)

/-- Where the search stops, the place answered is drawn within `1e-11` half-axes of the point. -/
theorem Ortho.z6_near (o : Ortho ℝ) (h0 : 0 ≤ o.es) (h1 : o.es ≤ 1 / 10) (one : o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1) (u v lam' phi' : ℝ)
    (st : o.Z6Stop u v lam' phi') : |u - o.z6X lam' phi'| ≤ 5e-12 ∧ |v - o.z6Y lam' phi'| ≤ 8e-12 := by
  obtain ⟨g1, g2, dl, dp, hp, hl, e1, e2, c1, c2, s1⟩ := st
  have t : (1.0e-12 : ℝ) = 1e-12 := by norm_num
  rw [t] at hp hl
  have s0 : |o.sinph0| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg o.cosph0])
  have c0 : |o.cosph0| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg o.sinph0])
  obtain ⟨n0, n1⟩ := radius (phi := g2) h0 h1
  obtain ⟨m0, m1⟩ := curvature (phi := g2) h0 h1
  obtain ⟨n0', n1'⟩ := radius (phi := g2 + dp) h0 h1
  have rm := radius_moves (p := g2) (q := g2 + dp) h0 h1
  rw [add_sub_cancel_left] at rm
  obtain ⟨t1, t2⟩ := two_moves g2 (g2 + dp) g1 (g1 + dl)
  rw [add_sub_cancel_left, add_sub_cancel_left] at t1 t2
  have t3 : |sin (g2 + dp) - sin g2| ≤ |dp| := by simpa using abs_sin_sub_sin_le (g2 + dp) g2
  have N' : z6N o.es phi' = z6N o.es (g2 + dp) := by unfold z6N; rw [s1]
  have X' : o.z6X lam' phi' = z6N o.es (g2 + dp) * (cos (g2 + dp) * sin (g1 + dl)) := by
    unfold Ortho.z6X; rw [N', ← c2]; ring
  have Y' : o.z6Y lam' phi' = z6N o.es (g2 + dp) * sin (g2 + dp) * ((1 - o.es) * o.cosph0) -
      z6N o.es (g2 + dp) * (cos (g2 + dp) * cos (g1 + dl)) * o.sinph0 + o.es * o.nu0 * o.sinph0 * o.cosph0 := by
    unfold Ortho.z6Y; rw [N', s1, ← c1]; ring
  have X0 : o.z6X g1 g2 = z6N o.es g2 * (cos g2 * sin g1) := by unfold Ortho.z6X; ring
  have Y0 : o.z6Y g1 g2 = z6N o.es g2 * sin g2 * ((1 - o.es) * o.cosph0) -
      z6N o.es g2 * (cos g2 * cos g1) * o.sinph0 + o.es * o.nu0 * o.sinph0 * o.cosph0 := by unfold Ortho.z6Y; ring
  have one1 : ∀ a b : ℝ, |cos a * sin b| ≤ 1 := fun a b => by
    rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one a) (abs_nonneg _) (abs_sin_le_one b)
  have one2 : ∀ a b : ℝ, |cos a * cos b| ≤ 1 := fun a b => by
    rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one a) (abs_nonneg _) (abs_cos_le_one b)
  have q1 := times_moves n0' n1' rm t1 (one1 g2 g1)
  have q2 := times_moves n0' n1' rm t2 (one2 g2 g1)
  have q3 := times_moves n0' n1' rm t3 (abs_sin_le_one g2)
  have M1 : |-(z6M o.es g2)| ≤ 1057 / 1000 := by rw [abs_neg, abs_of_nonneg m0]; exact m1
  have N1 : |z6N o.es g2| ≤ 1057 / 1000 := by rw [abs_of_pos n0]; exact n1
  have j1 : |-(z6M o.es g2) * sin g2 * sin g1 * dp + z6N o.es g2 * cos g2 * cos g1 * dl| ≤ 1057 / 1000 * |dp| + 1057 / 1000 * |dl| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    · exact (abs3 M1 (abs_sin_le_one g2) (abs_sin_le_one g1)).trans (by norm_num)
    · exact (abs3 N1 (abs_cos_le_one g2) (abs_cos_le_one g1)).trans (by norm_num)
  have j2 : |z6M o.es g2 * (cos g2 * o.cosph0 + sin g2 * o.sinph0 * cos g1) * dp + z6N o.es g2 * o.sinph0 * cos g2 * sin g1 * dl| ≤
      1057 / 1000 * 2 * |dp| + 1057 / 1000 * |dl| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg m0]
      refine mul_le_mul m1 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
      have a : |cos g2 * o.cosph0| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) c0
      have b := abs3 (abs_sin_le_one g2) s0 (abs_cos_le_one g1)
      linarith
    · rw [mul_assoc]
      have b := abs3 N1 s0 (one1 g2 g1)
      linarith
  have es1 : |(1 - o.es) * o.cosph0| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - o.es)]; exact mul_le_one₀ (by linarith) (abs_nonneg _) c0
  constructor
  · rw [show u - o.z6X lam' phi' = (u - o.z6X g1 g2) - (o.z6X lam' phi' - o.z6X g1 g2) by ring, e1, X', X0]
    refine ((abs_sub _ _).trans (add_le_add j1 q1)).trans ?_
    norm_num at hp hl ⊢
    linarith
  · rw [show v - o.z6Y lam' phi' = (v - o.z6Y g1 g2) - ((z6N o.es (g2 + dp) * sin (g2 + dp) - z6N o.es g2 * sin g2) * ((1 - o.es) * o.cosph0) -
      (z6N o.es (g2 + dp) * (cos (g2 + dp) * cos (g1 + dl)) - z6N o.es g2 * (cos g2 * cos g1)) * o.sinph0) by rw [Y', Y0]; ring, e2]
    have k1 : |(z6N o.es (g2 + dp) * sin (g2 + dp) - z6N o.es g2 * sin g2) * ((1 - o.es) * o.cosph0)| ≤
        1057 / 1000 * |dp| + 1 / 8 * |dp| := by
      rw [abs_mul]; exact (mul_le_mul q3 es1 (abs_nonneg _) ((abs_nonneg _).trans q3)).trans (by linarith)
    have k2 : |(z6N o.es (g2 + dp) * (cos (g2 + dp) * cos (g1 + dl)) - z6N o.es g2 * (cos g2 * cos g1)) * o.sinph0| ≤
        1057 / 1000 * (|dp| + |dl|) + 1 / 8 * |dp| := by
      rw [abs_mul]; exact (mul_le_mul q2 s0 (abs_nonneg _) ((abs_nonneg _).trans q2)).trans (by linarith)
    have := (abs_sub ((z6N o.es (g2 + dp) * sin (g2 + dp) - z6N o.es g2 * sin g2) * ((1 - o.es) * o.cosph0))
      ((z6N o.es (g2 + dp) * (cos (g2 + dp) * cos (g1 + dl)) - z6N o.es g2 * (cos g2 * cos g1)) * o.sinph0)).trans (add_le_add k1 k2)
    refine ((abs_sub _ _).trans (add_le_add j2 this)).trans ?_
    norm_num at hp hl ⊢
    linarith

/-- The square of the straight line through the Earth between two places of the ellipsoid, in half-axes. -/
noncomputable def z6Gap (es lam phi lam' phi' : ℝ) : ℝ :=
  (z6N es phi * cos phi) ^ 2 + (z6N es phi' * cos phi') ^ 2 - 2 * (z6N es phi * cos phi) * (z6N es phi' * cos phi') * cos (lam' - lam) +
    (1 - es) ^ 2 * (z6N es phi' * sin phi' - z6N es phi * sin phi) ^ 2

/-- The sine of the height above the horizon of a place at which it sees the map's observer, `lam` counted from the central meridian. -/
noncomputable def Ortho.z6Sky (o : Ortho ℝ) (lam phi : ℝ) : ℝ := o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam

/-- Two places of the visible side that are drawn near each other are near each other: seen with the observer at a height of sine `k` or more, they are
at most `e √(1 + 1 / k²)` apart when their images are at most `e` apart. -/
theorem Ortho.z6_apart (o : Ortho ℝ) (h0 : 0 ≤ o.es) (h1 : o.es ≤ 1 / 10) (one : o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1)
    (lam phi lam' phi' e k : ℝ) (e0 : 0 ≤ e) (k0 : 0 < k) (s1 : k ≤ o.z6Sky lam phi) (s2 : k ≤ o.z6Sky lam' phi')
    (near : (o.z6X lam' phi' - o.z6X lam phi) ^ 2 + (o.z6Y lam' phi' - o.z6Y lam phi) ^ 2 ≤ e ^ 2) :
    z6Gap o.es lam phi lam' phi' ≤ e ^ 2 * (1 + 1 / k ^ 2) := by
  have support : ∀ l p l' p' : ℝ, z6N o.es p' * (cos p * cos p' * cos (l' - l) + (1 - o.es) * (sin p * sin p')) ≤
      z6N o.es p * (cos p ^ 2 + (1 - o.es) * sin p ^ 2) := by
    intro l p l' p'
    obtain ⟨v0, v2, -⟩ := root (phi := p) h0 h1
    obtain ⟨w0, w2, -⟩ := root (phi := p') h0 h1
    unfold z6N
    generalize √(1 - o.es * sin p * sin p) = v at *
    generalize √(1 - o.es * sin p' * sin p') = w at *
    have hv : cos p ^ 2 + (1 - o.es) * sin p ^ 2 = v ^ 2 := by rw [v2]; linear_combination sin_sq_add_cos_sq p
    have hw : cos p' ^ 2 + (1 - o.es) * sin p' ^ 2 = w ^ 2 := by rw [w2]; linear_combination sin_sq_add_cos_sq p'
    rw [hv, show 1 / v * v ^ 2 = v by field_simp, one_div, inv_mul_le_iff₀ w0]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← hv, ← hw]
    have cb : cos (l' - l) ^ 2 ≤ 1 := cos_sq_le_one _
    have es' : 0 ≤ 1 - o.es := by linarith
    nlinarith [mul_nonneg es' (sq_nonneg (cos p * sin p' * cos (l' - l) - cos p' * sin p)), mul_nonneg (sq_nonneg (cos p * cos p')) (sub_nonneg.mpr cb),
      mul_nonneg es' (mul_nonneg (sq_nonneg (cos p * sin p')) (sub_nonneg.mpr cb))]
  obtain ⟨n, hn⟩ : ∃ n, n = z6N o.es phi := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = z6N o.es phi' := ⟨_, rfl⟩
  have a1 := support lam phi lam' phi'
  have a2 := support lam' phi' lam phi
  rw [← hn, ← hn'] at a1 a2
  rw [show lam - lam' = -(lam' - lam) by ring, cos_neg] at a2
  have hX : o.z6X lam' phi' - o.z6X lam phi = n' * cos phi' * sin lam' - n * cos phi * sin lam := by rw [hn, hn']; rfl
  have hY : o.z6Y lam' phi' - o.z6Y lam phi = n' * ((1 - o.es) * sin phi' * o.cosph0 - cos phi' * o.sinph0 * cos lam') -
      n * ((1 - o.es) * sin phi * o.cosph0 - cos phi * o.sinph0 * cos lam) := by rw [hn, hn']; unfold Ortho.z6Y; ring
  rw [hX, hY] at near
  unfold Ortho.z6Sky at s1 s2
  unfold z6Gap
  rw [← hn, ← hn']
  have cd : cos (lam' - lam) = cos lam' * cos lam + sin lam' * sin lam := cos_sub _ _
  have l1 := sin_sq_add_cos_sq lam
  have l2 := sin_sq_add_cos_sq lam'
  have p1 := sin_sq_add_cos_sq phi
  have p2 := sin_sq_add_cos_sq phi'
  rw [cd] at a1 a2 ⊢
  generalize sin lam = sl at *
  generalize cos lam = cl at *
  generalize sin lam' = sl' at *
  generalize cos lam' = cl' at *
  generalize sin phi = sp at *
  generalize cos phi = cp at *
  generalize sin phi' = sp' at *
  generalize cos phi' = cp' at *
  generalize o.sinph0 = s0 at *
  generalize o.cosph0 = c0 at *
  generalize o.es = es at *
  obtain ⟨U, hU⟩ : ∃ U, U = n' * cp' * sl' - n * cp * sl := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = n' * ((1 - es) * sp' * c0 - cp' * s0 * cl') - n * ((1 - es) * sp * c0 - cp * s0 * cl) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = n' * ((1 - es) * sp' * s0 + cp' * c0 * cl') - n * ((1 - es) * sp * s0 + cp * c0 * cl) := ⟨_, rfl⟩
  rw [← hU, ← hW] at near
  have gap : (n * cp) ^ 2 + (n' * cp') ^ 2 - 2 * (n * cp) * (n' * cp') * (cl' * cl + sl' * sl) + (1 - es) ^ 2 * (n' * sp' - n * sp) ^ 2 =
      U ^ 2 + W ^ 2 + D ^ 2 := by
    rw [hU, hW, hD]
    linear_combination (-(n * cp) ^ 2) * l1 - (n' * cp') ^ 2 * l2 -
      ((1 - es) ^ 2 * (n' * sp' - n * sp) ^ 2 + (n' * cp' * cl' - n * cp * cl) ^ 2) * one
  rw [gap]
  have b1 : U * (cp * sl) + W * (c0 * sp - s0 * cp * cl) + D * (s0 * sp + c0 * cp * cl) ≤ 0 := by
    have : U * (cp * sl) + W * (c0 * sp - s0 * cp * cl) + D * (s0 * sp + c0 * cp * cl) =
        n' * (cp * cp' * (cl' * cl + sl' * sl) + (1 - es) * (sp * sp')) - n * (cp ^ 2 + (1 - es) * sp ^ 2) := by
      rw [hU, hW, hD]
      linear_combination (-n * cp ^ 2) * l1 + ((n' * cp' * cl' - n * cp * cl) * cp * cl + (1 - es) * (n' * sp' - n * sp) * sp) * one
    rw [this]; linarith
  have b2 : 0 ≤ U * (cp' * sl') + W * (c0 * sp' - s0 * cp' * cl') + D * (s0 * sp' + c0 * cp' * cl') := by
    have : U * (cp' * sl') + W * (c0 * sp' - s0 * cp' * cl') + D * (s0 * sp' + c0 * cp' * cl') =
        n' * (cp' ^ 2 + (1 - es) * sp' ^ 2) - n * (cp' * cp * (cl' * cl + sl' * sl) + (1 - es) * (sp' * sp)) := by
      rw [hU, hW, hD]
      linear_combination (n' * cp' ^ 2) * l2 + ((n' * cp' * cl' - n * cp * cl) * cp' * cl' + (1 - es) * (n' * sp' - n * sp) * sp') * one
    rw [this]; linarith
  have flat : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 → |U * a + W * b| ≤ e := by
    intro a b c h
    refine abs_le_of_sq_le_sq ?_ e0
    have : (U * a + W * b) ^ 2 ≤ (U ^ 2 + W ^ 2) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (U * b - W * a)]
    have : (U ^ 2 + W ^ 2) * (a ^ 2 + b ^ 2) ≤ e ^ 2 * 1 :=
      mul_le_mul near (by nlinarith [sq_nonneg c]) (by positivity) (sq_nonneg e)
    linarith
  have f1 := abs_le.mp (flat (cp * sl) (c0 * sp - s0 * cp * cl) (s0 * sp + c0 * cp * cl) (by
    linear_combination cp ^ 2 * l1 + p1 + (sp ^ 2 + cp ^ 2 * cl ^ 2) * one))
  have f2 := abs_le.mp (flat (cp' * sl') (c0 * sp' - s0 * cp' * cl') (s0 * sp' + c0 * cp' * cl') (by
    linear_combination cp' ^ 2 * l2 + p2 + (sp' ^ 2 + cp' ^ 2 * cl' ^ 2) * one))
  have d1 : k * |D| ≤ e := by
    rcases le_total 0 D with h | h
    · rw [abs_of_nonneg h]; linarith [mul_le_mul_of_nonneg_right s1 h]
    · rw [abs_of_nonpos h]; linarith [mul_le_mul_of_nonneg_right s2 (neg_nonneg.mpr h)]
  have d2 : D ^ 2 ≤ e ^ 2 * (1 / k ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), ← sq_abs D, ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) d1 2
  linarith

end ProjModel.Gen.projections.ortho
