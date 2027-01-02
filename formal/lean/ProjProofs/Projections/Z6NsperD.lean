import ProjProofs.Projections.Z6NsperC

/-! # `nsper +ellipsoidal`: the inverse always answers -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.X3Eye

open Real LemmasB X3Bowring ProjModel.Gen.projections

/-- What `cart` loses on a height `H`. -/
noncomputable def blur (e : Gen.ellipsoid.Ellipsoid ℝ) (H : ℝ) : ℝ := 4 * e.es ^ 3 * H ^ 2 * e.a / (e.a + H) ^ 2 + 1e-12 * (e.a + H)

/-- What the inverse of `nsper +ellipsoidal` loses on the height `z` that is asked, in metres. -/
noncomputable def slack (e : Gen.ellipsoid.Ellipsoid ℝ) (z : ℝ) : ℝ :=
  1e-7 + 1.1e-12 * (e.a + z) + 5 * e.es ^ 3 * z ^ 2 * e.a / (e.a + z) ^ 2

theorem z6_cube {e : Gen.ellipsoid.Ellipsoid ℝ} (hs : Earthlike e) : 0 ≤ e.es ^ 3 ∧ e.es ^ 3 ≤ 1 / 1000000 :=
  ⟨pow_nonneg hs.es0 3, (pow_le_pow_left₀ hs.es0 hs.es1 3).trans (by norm_num)⟩

theorem z6_blur_first {e : Gen.ellipsoid.Ellipsoid ℝ} (hs : Earthlike e) {z H : ℝ} (hz : 0 ≤ z) (hH : 0 ≤ H) (h : H ≤ z + 1e-7 + blur e H) :
    H ≤ z + 1.1e-7 + 1.1e-6 * (e.a + z) := by
  obtain ⟨K0, K1⟩ := z6_cube hs
  have a0 := hs.a
  unfold blur at h
  have k : 4 * e.es ^ 3 * H ^ 2 * e.a / (e.a + H) ^ 2 ≤ 1 / 1000000 * H := by
    rw [div_le_iff₀ (by positivity)]
    have k1 : 4 * H * e.a ≤ (e.a + H) ^ 2 := by nlinarith [sq_nonneg (e.a - H)]
    have k2 := mul_le_mul K1 (mul_le_mul_of_nonneg_left k1 hH) (by positivity) (by norm_num)
    linarith
  norm_num at h ⊢
  linarith

theorem z6_blur_last {e : Gen.ellipsoid.Ellipsoid ℝ} (hs : Earthlike e) (a1 : 1 ≤ e.a) {z H : ℝ} (hz : 0 ≤ z) (hH : 0 ≤ H)
    (h : H ≤ z + 2.1e-7 + 1.1e-6 * (e.a + z)) : blur e H ≤ slack e z - 1e-7 := by
  obtain ⟨K0, K1⟩ := z6_cube hs
  have a0 := hs.a
  have A0 : 0 < e.a + z := by linarith
  have H0 : 0 < e.a + H := by linarith
  have h' : H ≤ z + 14 / 10000000 * (e.a + z) := by norm_num at h ⊢; linarith
  have g : H / (e.a + H) ≤ z / (e.a + z) + 14 / 10000000 := by
    rw [div_add' _ _ _ A0.ne', div_le_div_iff₀ H0 A0]
    nlinarith [mul_nonneg hH A0.le]
  have g0 : 0 ≤ H / (e.a + H) := by positivity
  have gz : 0 ≤ z / (e.a + z) := by positivity
  have f1 : 4 * e.es ^ 3 * H ^ 2 * e.a / (e.a + H) ^ 2 = 4 * (e.es ^ 3 * e.a) * (H / (e.a + H)) ^ 2 := by rw [div_pow]; ring
  have f2 : 5 * e.es ^ 3 * z ^ 2 * e.a / (e.a + z) ^ 2 = 5 * (e.es ^ 3 * e.a) * (z / (e.a + z)) ^ 2 := by rw [div_pow]; ring
  unfold blur slack
  rw [f1, f2]
  generalize H / (e.a + H) = p at *
  generalize z / (e.a + z) = q at *
  have sq : 4 * p ^ 2 ≤ 5 * q ^ 2 + 20 * (14 / 10000000) ^ 2 := by
    have := pow_le_pow_left₀ g0 g 2
    nlinarith [sq_nonneg (q - 4 * (14 / 10000000))]
  have Ka0 : 0 ≤ e.es ^ 3 * e.a := by positivity
  have Ka : e.es ^ 3 * e.a ≤ 1 / 1000000 * e.a := mul_le_mul_of_nonneg_right K1 a0.le
  have := mul_le_mul_of_nonneg_left sq Ka0
  norm_num at h ⊢
  linarith

theorem z6_slack_pos {e : Gen.ellipsoid.Ellipsoid ℝ} (hs : Earthlike e) {z : ℝ} (hz : 0 ≤ z) : 1e-7 ≤ slack e z := by
  have K0 := (z6_cube hs).1
  have a0 := hs.a
  unfold slack
  have : 0 ≤ 1.1e-12 * (e.a + z) := by positivity
  have : 0 ≤ 5 * e.es ^ 3 * z ^ 2 * e.a / (e.a + z) ^ 2 := by positivity
  linarith

theorem z6_size_smul (x : ℝ) (r : V) : size (x • r) = x ^ 2 * size r := by
  unfold size; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- What `meet` leaves of the height: at the point answered, the height is the one asked within `slack`. -/
theorem z6_settle (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (a1 : 1 ≤ e.a) {z len low top r t : ℝ} {eye ray : V} (hz : 0 ≤ z) (l0 : 0 ≤ len)
    (hl : size ray = len ^ 2) {F : ℝ → ℝ} (hF : ∀ t, F t = (Gen.engine.cartesian_to_geodetic e (eye + t • ray).1 (eye + t • ray).2.1 (eye +
        t • ray).2.2).2.2)
    (out : ¬ Inside e (eye + r • ray)) (out' : ¬ Inside e (eye + t • ray))
    (hlow : ∀ l psi H, eye + low • ray = above e l psi H → H ≤ z) (htop : ∀ l psi H, 0 ≤ H → eye + top • ray = above e l psi H → z ≤ H)
    (near : |F r - z| < 1e-7 ∨ |r - t| * len < 1e-7 ∧ (F r ≤ z ∧ (t = top ∨ z < F t) ∨ z < F r ∧ (t = low ∨ F t ≤ z))) :
    let g := Gen.engine.cartesian_to_geodetic e (eye + r • ray).1 (eye + r • ray).2.1 (eye + r • ray).2.2
    ∃ psi H, |psi| ≤ π / 2 ∧ 0 ≤ H ∧ eye + r • ray = above e g.1 psi H ∧ |g.2.1 - psi| ≤ e.es ^ 3 * H ^ 2 * e.a / (e.a + H) ^ 3 ∧
      |H - z| ≤ slack e z ∧ blur e H ≤ slack e z - 1e-7 := by
  intro g
  have E1 := hs.es1
  have f1 : e.es < 1 := by linarith
  obtain ⟨psi, H, p1, H0, foot, b2, b3⟩ := z6_read e hs _ out
  obtain ⟨psi', H', p1', H0', foot', b2', b3'⟩ := z6_read e hs _ out'
  rw [← hF] at b3 b3'
  obtain ⟨m, hm⟩ : ∃ m, m = (Gen.engine.cartesian_to_geodetic e (eye + r • ray).1 (eye + r • ray).2.1 (eye + r • ray).2.2).1 := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m, m = (Gen.engine.cartesian_to_geodetic e (eye + t • ray).1 (eye + t • ray).2.1 (eye + t • ray).2.2).1 := ⟨_, rfl⟩
  rw [show g.1 = m from hm.symm]
  rw [← hm] at foot
  rw [← hm'] at foot'
  have b3 := abs_le.mp (show |F r - H| ≤ blur e H from b3)
  have b3' := abs_le.mp (show |F t - H'| ≤ blur e H' from b3')
  refine ⟨psi, H, p1, H0, foot, b2, ?_⟩
  rcases near with n | ⟨d, n⟩
  · have n := abs_lt.mp n
    have k := z6_blur_last hs a1 hz H0 ((z6_blur_first hs hz H0 (by linarith)).trans (by norm_num))
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, k⟩
  have d0 : 0 ≤ |r - t| * len := by positivity
  have c1 : H ≤ H' + |r - t| * len := by
    refine z6_climb e hs.a hs.es0 f1 m' psi' H' m psi H H0' d0 ?_
    rw [← foot, ← foot', show eye + r • ray - (eye + t • ray) = (r - t) • ray by rw [sub_smul]; abel, z6_size_smul, hl, mul_pow, sq_abs]
  have c2 : H' ≤ H + |r - t| * len := by
    refine z6_climb e hs.a hs.es0 f1 m psi H m' psi' H' H0 d0 ?_
    rw [← foot, ← foot', show eye + t • ray - (eye + r • ray) = (t - r) • ray by rw [sub_smul]; abel, z6_size_smul, hl, mul_pow, sq_abs,
        ← neg_sub r t, neg_sq]
  rcases n with ⟨n1, n2⟩ | ⟨n1, n2⟩
  · have f := z6_blur_first hs hz H0 (by linarith)
    have k := z6_blur_last hs a1 hz H0 (f.trans (by norm_num))
    have k' := z6_blur_last hs a1 hz H0' (by norm_num at f c2 d ⊢; linarith)
    have : z - (slack e z - 1e-7) ≤ H' := by
      rcases n2 with rfl | n2
      · linarith [htop _ _ _ H0' foot', z6_slack_pos hs hz]
      · linarith
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, k⟩
  · have top' : H' ≤ z + 1e-7 + blur e H' := by
      rcases n2 with rfl | n2
      · have : 0 ≤ blur e H' := by linarith
        linarith [hlow _ _ _ foot']
      · linarith
    have f := z6_blur_first hs hz H0' top'
    have k' := z6_blur_last hs a1 hz H0' (f.trans (by norm_num))
    have k := z6_blur_last hs a1 hz H0 (by norm_num at f c1 d ⊢; linarith)
    have : H' ≤ z + (slack e z - 1e-7) := by
      rcases n2 with rfl | n2
      · linarith [hlow _ _ _ foot', z6_slack_pos hs hz]
      · linarith
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, k⟩

/-- No point of height `H` is further than `a + H` from the centre. -/
theorem z6_far (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi H : ℝ) (hH : 0 ≤ H) :
    size (above e lam phi H) ≤ (e.a + H) ^ 2 := by
  have g := x3_e_ground e ha h0 h1 lam phi
  have l := x3_e_level e h0 h1 lam phi 0
  have u := z6_unit lam phi
  have w : √(1 - e.es * sin phi ^ 2) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [sq_sqrt (x3_e_w h0 h1 phi).le]
    linarith [mul_nonneg h0 (sq_nonneg (sin phi))]
  rw [z6_up]
  unfold size
  simp only
  generalize above e lam phi 0 = G at *
  have s : G.2.2 ^ 2 ≤ G.2.2 ^ 2 / (1 - e.es) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg h0 (sq_nonneg G.2.2)]
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w ha.le) hH
  have x : (G.1 + H * (cos phi * cos lam)) ^ 2 + (G.2.1 + H * (cos phi * sin lam)) ^ 2 + (G.2.2 + H * sin phi) ^ 2 = G.1 ^ 2 + G.2.1 ^ 2 + G.2.2 ^ 2 +
      2 * H * (cos phi * cos lam * G.1 + cos phi * sin lam * G.2.1 + sin phi * G.2.2) +
      H ^ 2 * ((cos phi * cos lam) ^ 2 + (cos phi * sin lam) ^ 2 + sin phi ^ 2) := by ring
  rw [x, l, u]
  linarith

/-- A little turn of the vertical moves a place of height `H` by `3 / 2 (a + H)` times the angle at most. -/
theorem z6_slide (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (lam phi phi' H : ℝ) (hH : 0 ≤ H) :
    size (above e lam phi' H - above e lam phi H) ≤ (3 / 2 * (e.a + H) * |phi' - phi|) ^ 2 := by
  have a0 := hs.a
  have E0 := hs.es0
  have E1 := hs.es1
  have f1 : e.es < 1 := by linarith
  have low : ∀ t, 99 / 100 ≤ √(1 - e.es * sin t ^ 2) := fun t => by
    apply le_sqrt_of_sq_le
    nlinarith [sin_sq_le_one t, sq_nonneg (sin t)]
  have w2 := fun t => sq_sqrt (x3_e_w E0 f1 t).le
  have dc := abs_cos_sub_cos_le phi' phi
  have ds := abs_sin_sub_sin_le phi' phi
  obtain ⟨d, hd⟩ : ∃ d, d = |phi' - phi| := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ abs_nonneg _
  rw [← hd] at dc ds ⊢
  have s1 := abs_sin_le_one phi
  have s1' := abs_sin_le_one phi'
  have c1 := abs_cos_le_one phi
  have dw : |1 / √(1 - e.es * sin phi' ^ 2) - 1 / √(1 - e.es * sin phi ^ 2)| ≤ 11 / 1000 * d := by
    have l := low phi
    have l' := low phi'
    have v := w2 phi
    have v' := w2 phi'
    generalize √(1 - e.es * sin phi ^ 2) = w at *
    generalize √(1 - e.es * sin phi' ^ 2) = w' at *
    have p0 : 0 < w' * w * (w + w') := by positivity
    have k : 1 / w' - 1 / w = e.es * ((sin phi' - sin phi) * (sin phi' + sin phi)) / (w' * w * (w + w')) := by
      have : w ^ 2 - w' ^ 2 = e.es * ((sin phi' - sin phi) * (sin phi' + sin phi)) := by rw [v, v']; ring
      rw [← this]; field_simp; ring
    have p1 : 194 / 100 ≤ w' * w * (w + w') := by
      have : 9801 / 10000 ≤ w' * w := by nlinarith
      nlinarith
    rw [k, abs_div, abs_of_pos p0, div_le_iff₀ p0, abs_mul, abs_mul, abs_of_nonneg E0]
    have q1 : |sin phi' + sin phi| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have q2 : |sin phi' - sin phi| * |sin phi' + sin phi| ≤ d * 2 := mul_le_mul ds q1 (abs_nonneg _) d0
    have q3 := mul_le_mul E1 q2 (by positivity) (by norm_num)
    have q4 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 11 / 1000 * d)
    linarith
  have iw : |1 / √(1 - e.es * sin phi' ^ 2)| ≤ 102 / 100 := by
    have l' := low phi'
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; linarith
  rw [x3_e_above, x3_e_above]
  unfold size
  simp only [Prod.mk_sub_mk]
  generalize √(1 - e.es * sin phi' ^ 2) = w' at *
  generalize √(1 - e.es * sin phi ^ 2) = w at *
  have gen : ∀ f f' : ℝ, |f| ≤ 1 → |f' - f| ≤ d → |f' / w' - f / w| ≤ 104 / 100 * d := fun f f' h1 h2 => by
    rw [show f' / w' - f / w = (f' - f) * (1 / w') + f * (1 / w' - 1 / w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h2 iw (abs_nonneg _) d0
    have := mul_le_mul h1 dw (abs_nonneg _) zero_le_one
    linarith
  have gc := gen _ _ c1 dc
  have gs := gen _ _ s1 ds
  have all : ∀ g D f f' : ℝ, 0 ≤ g → g ≤ 1 → |f' - f| ≤ d → |D| ≤ 104 / 100 * d → (e.a * g * D + H * (f' - f)) ^ 2 ≤ (104 / 100 * (e.a +
      H) * d) ^ 2 :=
    fun g D f f' g0 g1 h1 h2 => by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 104 / 100 * (e.a + H) * d)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos a0, abs_of_nonneg g0, abs_of_nonneg hH]
      have k1 := mul_le_mul_of_nonneg_left h1 hH
      have k2 : e.a * g * |D| ≤ e.a * 1 * (104 / 100 * d) := mul_le_mul (mul_le_mul_of_nonneg_left g1 a0.le) h2 (abs_nonneg _) (by positivity)
      have : 0 ≤ H * d := by positivity
      linarith
  have x1 := all 1 _ _ _ zero_le_one le_rfl dc gc
  have x2 := all (1 - e.es) _ _ _ (by linarith) (by linarith) ds gs
  have f : ((e.a / w' + H) * cos phi' * cos lam - (e.a / w + H) * cos phi * cos lam) ^ 2 +
      ((e.a / w' + H) * cos phi' * sin lam - (e.a / w + H) * cos phi * sin lam) ^ 2 +
      ((e.a / w' * (1 - e.es) + H) * sin phi' - (e.a / w * (1 - e.es) + H) * sin phi) ^ 2 =
      (e.a * 1 * (cos phi' / w' - cos phi / w) + H * (cos phi' - cos phi)) ^ 2 +
      (e.a * (1 - e.es) * (sin phi' / w' - sin phi / w) + H * (sin phi' - sin phi)) ^ 2 := by
    linear_combination ((e.a / w' + H) * cos phi' - (e.a / w + H) * cos phi) ^ 2 * sin_sq_add_cos_sq lam
  rw [f]
  have : 0 ≤ ((e.a + H) * d) ^ 2 := sq_nonneg _
  linarith

theorem z6_sc_line (A B : ℝ) (p r : V) (t : ℝ) : sc A B (p + t • r) (p + t • r) = sc A B r r * t ^ 2 + 2 * sc A B p r * t + sc A B p p := by
  unfold sc; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem z6_sc_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (r : V) (h : 0 < size r) : 0 < sc A B r r := by
  unfold size at h
  unfold sc
  have h1 := mul_self_nonneg r.1
  have h2 := mul_self_nonneg r.2.1
  have h3 := mul_self_nonneg r.2.2
  by_contra n
  push_neg at n
  have g1 : 0 ≤ (r.1 * r.1 + r.2.1 * r.2.1) / A ^ 2 := by positivity
  have g3 : 0 ≤ r.2.2 * r.2.2 / B ^ 2 := by positivity
  have f1 : (r.1 * r.1 + r.2.1 * r.2.1) / A ^ 2 = 0 := by linarith
  have f3 : r.2.2 * r.2.2 / B ^ 2 = 0 := by linarith
  rw [div_eq_zero_iff, or_iff_left (by positivity)] at f1 f3
  nlinarith

/-- Out of the surface of half-axes `a + z`, `b + z`, or on it, one is not inside the ellipsoid. -/
theorem z6_out (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) {z B : ℝ} (hz : 0 ≤ z) (hB : B = e.a * √(1 - e.es) + z) (p : V)
    (h : 1 ≤ sc (e.a + z) B p p) : ¬ Inside e p := by
  have a0 := hs.a
  have f : 0 < 1 - e.es := by linarith [hs.es1]
  have b0 : 0 < √(1 - e.es) := sqrt_pos.mpr f
  have b2 : √(1 - e.es) ^ 2 = 1 - e.es := sq_sqrt f.le
  intro i
  unfold Inside at i
  unfold sc at h
  generalize √(1 - e.es) = b at *
  have g1 : (p.1 * p.1 + p.2.1 * p.2.1) / (e.a + z) ^ 2 ≤ (p.1 * p.1 + p.2.1 * p.2.1) / e.a ^ 2 :=
    div_le_div_of_nonneg_left (by nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2.1]) (by positivity) (pow_le_pow_left₀ a0.le (by linarith) 2)
  have g2 : p.2.2 * p.2.2 / B ^ 2 ≤ p.2.2 * p.2.2 / (e.a * b) ^ 2 :=
    div_le_div_of_nonneg_left (mul_self_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have g3 : (p.1 * p.1 + p.2.1 * p.2.1) / e.a ^ 2 + p.2.2 * p.2.2 / (e.a * b) ^ 2 = (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / (1 - e.es)) / e.a ^ 2 := by
    rw [← b2]; field_simp
  rw [← div_lt_one (by positivity : 0 < e.a ^ 2), ← g3] at i
  linarith

/-- Everything that the inverse needs to know of the line of sight of a place seen at a sine of `k` or more: the eye is above the height of the place,
the line gets to the surface of half-axes `a + z`, `b + z`, at most `7 / 10 es (b + z)` behind the place, and from the eye to there it does not go
through the ellipsoid. -/
theorem z6_descent (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) {lam phi z phi0 he m k B : ℝ} {eye ray : V} (hz : 0 ≤ z) (h0 : 0 ≤ he)
    (heye : eye = above e 0 phi0 he) (m0 : 0 < m) (hr : ray = m • (above e lam phi z - eye)) (k0 : 0 < k) (k2 : 2 * e.es ≤ k)
    (hB : B = e.a * √(1 - e.es) + z) (seen : k * √(apart (above e lam phi z) eye) < rise lam phi eye (above e lam phi z)) :
    let low := (-sc (e.a + z) B eye ray - √(sc (e.a + z) B eye ray * sc (e.a + z) B eye ray - sc (e.a + z) B ray ray * (sc (e.a +
        z) B eye eye - 1))) /
      sc (e.a + z) B ray ray
    z < he ∧ 0 < √(size ray) ∧ k * √(size ray) ≤ -slope lam phi ray ∧
      0 ≤ sc (e.a + z) B eye ray * sc (e.a + z) B eye ray - sc (e.a + z) B ray ray * (sc (e.a + z) B eye eye - 1) ∧ 0 < low ∧
      (∀ t, t ≤ low → ¬ Inside e (eye + t • ray)) ∧ (∀ l psi H, eye + low • ray = above e l psi H → H ≤ z) ∧
      ∀ t, t ≤ low → eye + t • ray - above e lam phi z = (t - 1 / m) • ray ∧ (t - 1 / m) * √(size ray) ≤ 7 / 10 * e.es * B := by
  intro low
  have a0 := hs.a
  have E0 := hs.es0
  have E1 := hs.es1
  have f1 : e.es < 1 := by linarith
  have b0 : 0 < √(1 - e.es) := sqrt_pos.mpr (by linarith)
  have hA : 0 < e.a + z := by linarith
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨len, hlen⟩ : ∃ len, len = √(size ray) := ⟨_, rfl⟩
  have size0 : ∀ r : V, 0 ≤ size r := fun r => by unfold size; positivity
  have sm : ∀ l p (t : ℝ) (r : V), slope l p (t • r) = t * slope l p r := fun l p t r => by
    unfold slope; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have len2 : size ray = len ^ 2 := by rw [hlen, sq_sqrt (size0 _)]
  have lenm : len = m * √(apart (above e lam phi z) eye) := by
    have : size ray = m ^ 2 * apart (above e lam phi z) eye := by
      rw [hr, z6_size_smul]; unfold size apart; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [hlen, this, sqrt_mul (sq_nonneg m), sqrt_sq m0.le]
  have down : k * len < -slope lam phi ray := by
    have : slope lam phi ray = -(m * rise lam phi eye (above e lam phi z)) := by
      rw [hr, sm]; unfold slope rise; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [this, lenm]
    have := mul_lt_mul_of_pos_left seen m0
    linarith
  have l0 : 0 < len := by
    have : 0 ≤ len := hlen ▸ sqrt_nonneg _
    refine this.lt_of_ne fun h => ?_
    have s := z6_slope_le lam phi ((-1 : ℝ) • ray) le_rfl (by rw [z6_size_smul, len2, ← h]; norm_num)
    rw [sm] at s
    rw [← h] at down
    linarith
  have hh : z < he := by
    have r0 : 0 < rise lam phi eye (above e lam phi z) := lt_of_le_of_lt (mul_nonneg k0.le (sqrt_nonneg _)) seen
    have s1 := x3_e_support e a0 E0 f1 lam phi _ (x3_e_ground e a0 E0 f1 0 phi0)
    have l1 := x3_e_level e E0 f1 lam phi z
    have t := mul_le_mul_of_nonneg_left (z6_turn_le lam phi 0 phi0) h0
    rw [heye, z6_up e 0 phi0 he] at r0
    unfold turn at t
    unfold rise at r0
    simp only at r0
    linarith
  have beyond : 1 < sc (e.a + z) B eye eye := by
    by_contra n
    push_neg at n
    rw [heye] at n
    have := z6_contained e a0 E0 f1 0 phi0 he z B hz hB (by unfold sc at n; simpa only [sq] using n)
    linarith
  have tp : eye + (1 / m) • ray = above e lam phi z := by
    rw [hr, smul_smul, one_div_mul_cancel m0.ne', one_smul, add_sub_cancel]
  obtain ⟨n1, n2, n3⟩ := z6_near_surface e hs lam phi z len k B ray hz l0 len2 hB down.le
  have pos := z6_sc_pos hA hB0 ray (by rw [len2]; positivity)
  obtain ⟨x, x0, x1, x2⟩ : ∃ x, 0 ≤ x ∧ x * len ≤ 7 / 10 * e.es * B ∧
      sc (e.a + z) B (above e lam phi z + x • ray) (above e lam phi z + x • ray) ≤ 1 := by
    simp only [z6_sc_line]
    generalize sc (e.a + z) B (above e lam phi z) (above e lam phi z) = q at *
    generalize sc (e.a + z) B (above e lam phi z) ray = β at *
    generalize sc (e.a + z) B ray ray = α at *
    rcases le_or_gt q 1 with h | h
    · exact ⟨0, le_rfl, by rw [zero_mul]; positivity, by linarith⟩
    · have E : 0 < e.es := E0.lt_of_ne fun h' => by rw [← h'] at n1; norm_num at n1; linarith
      have n4 : 147 / 100 * e.es * len ≤ -β * B := by
        have := mul_le_mul_of_nonneg_right (by linarith : 147 / 100 * e.es ≤ k - 53 / 100 * e.es) l0.le
        linarith
      have β0 : 0 < -β := by
        by_contra n; push_neg at n
        linarith [mul_nonneg_of_nonpos_of_nonpos n (neg_nonpos.mpr hB0.le), mul_pos E l0, mul_nonneg (neg_nonneg.mpr n) hB0.le]
      refine ⟨(q - 1) / -β, div_nonneg (by linarith) β0.le, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_le_iff₀ β0]
        have k1 := mul_le_mul_of_nonneg_right n1 l0.le
        have k2 := mul_le_mul_of_nonneg_left n4 (by positivity : 0 ≤ 7 / 10 * e.es)
        have k3 : 0 ≤ e.es ^ 2 * len := by positivity
        linarith
      · have k1 : (q - 1) * α ≤ β ^ 2 := by
          refine le_of_mul_le_mul_right ?_ (pow_pos hB0 2)
          have g1 : (q - 1) * (α * B ^ 2) ≤ e.es ^ 2 * len ^ 2 := mul_le_mul n1 n3 (by positivity) (by positivity)
          have g2 := pow_le_pow_left₀ (by positivity) n4 2
          have g3 : 0 ≤ e.es ^ 2 * len ^ 2 := by positivity
          linarith [show (-β * B) ^ 2 = β ^ 2 * B ^ 2 by ring]
        have k2 : α * ((q - 1) / -β) ^ 2 ≤ q - 1 := by
          rw [div_pow, neg_sq, mul_div_assoc', div_le_iff₀ (by nlinarith)]
          have := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ q - 1)
          linarith
        have k3 : 2 * β * ((q - 1) / -β) = -2 * (q - 1) := by
          have : β ≠ 0 := (neg_pos.mp β0).ne
          field_simp
        linarith
  have tx : above e lam phi z + x • ray = eye + (1 / m + x) • ray := by rw [← tp, add_smul]; abel
  rw [tx, z6_sc_line] at x2
  obtain ⟨r0, r1, r2, r3⟩ := z6_near_root (t₁ := 1 / m + x) (b := sc (e.a + z) B eye ray) pos (sub_pos.mpr beyond) (by positivity) (by linarith)
  refine ⟨hh, hlen ▸ l0, hlen ▸ down.le, r0, r1, fun t ht => ?_, fun l psi H hq => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · refine z6_out e hs hz hB _ ?_
    rw [z6_sc_line]
    linarith [r3 t ht]
  · refine z6_contained e a0 E0 f1 l psi H z B hz hB ?_
    rw [← hq]
    have : sc (e.a + z) B (eye + low • ray) (eye + low • ray) = 1 := by
      rw [z6_sc_line]
      have s := mul_self_sqrt r0
      have : sc (e.a + z) B ray ray * low = -sc (e.a + z) B eye ray -
          √(sc (e.a + z) B eye ray * sc (e.a + z) B eye ray - sc (e.a + z) B ray ray * (sc (e.a + z) B eye eye - 1)) := mul_div_cancel₀ _ pos.ne'
      refine mul_left_cancel₀ pos.ne' ?_
      have sw : √(sc (e.a + z) B eye ray * sc (e.a + z) B eye ray - sc (e.a + z) B ray ray * (sc (e.a + z) B eye eye - 1)) =
          -sc (e.a + z) B eye ray - sc (e.a + z) B ray ray * low := by linarith
      rw [sw] at s
      linear_combination s
    unfold sc at this
    simpa only [sq] using this.le
  · rw [← tp, sub_smul]; abel
  · rw [← hlen]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ l0.le) x1
    have : low ≤ 1 / m + x := r2
    linarith

theorem z6_triangle {u v : V} {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hu : size u ≤ x ^ 2) (hv : size v ≤ y ^ 2) : size (u + v) ≤ (x + y) ^ 2 := by
  have c := z6_cauchy u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2
  have d : u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 ≤ x * y := by
    refine le_of_sq_le_sq (c.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  unfold size at *
  simp only [Prod.fst_add, Prod.snd_add]
  linarith

theorem z6_slope_slide (lam phi phi' : ℝ) (r : V) {len : ℝ} (l0 : 0 ≤ len) (hl : size r = len ^ 2) :
    slope lam phi' r ≤ slope lam phi r + 2 * |phi' - phi| * len := by
  have dc := abs_cos_sub_cos_le phi' phi
  have ds := abs_sin_sub_sin_le phi' phi
  have x1 : |cos lam * r.1 + sin lam * r.2.1| ≤ len := by
    refine abs_le_of_sq_le_sq ?_ l0
    rw [← hl]
    have := z6_cauchy (cos lam) (sin lam) 0 r.1 r.2.1 0
    have := sin_sq_add_cos_sq lam
    unfold size
    nlinarith [sq_nonneg r.2.2]
  have x2 : |r.2.2| ≤ len := by
    refine abs_le_of_sq_le_sq ?_ l0
    rw [← hl]; unfold size; nlinarith [sq_nonneg r.1, sq_nonneg r.2.1]
  have k1 := (le_abs_self _).trans ((abs_mul (cos phi' - cos phi) (cos lam * r.1 +
      sin lam * r.2.1)).le.trans (mul_le_mul dc x1 (abs_nonneg _) (abs_nonneg _)))
  have k2 := (le_abs_self _).trans ((abs_mul (sin phi' - sin phi) r.2.2).le.trans (mul_le_mul ds x2 (abs_nonneg _) (abs_nonneg _)))
  unfold slope
  linarith

end ProjModel.X3Eye
