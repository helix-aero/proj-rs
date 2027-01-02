import ProjProofs.Projections.Z6GeodInverseR

/-! # `geodesic`: how much longitude is missed when the solver gives up -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_series_size {f ca : ℝ} (hf : |f| ≤ 1 / 100) (c0 : 0 < ca) (c1 : ca ≤ 1) (e : ℝ) (he : e = third (ca ^ 2 * (f * (2 - f) / (1 - f) ^ 2))) :
    |A3 e (f / (2 - f))| ≤ 102 / 100 ∧ ∀ t, |series5 (C3 e (f / (2 - f))) t| ≤ 1 / 100 := by
  obtain ⟨f1, f2⟩ := abs_le.mp hf
  obtain ⟨M, hM⟩ : ∃ M, M = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  have M1 : |M| ≤ 3 / 100 := by
    have q : 0 < (1 - f) ^ 2 := pow_pos (by linarith only [f2]) 2
    rw [hM, abs_div, abs_mul, abs_of_pos (show 0 < 2 - f by linarith only [f2]), abs_of_pos q, div_le_iff₀ q]
    have q1 := mul_le_mul hf (show 2 - f ≤ 201 / 100 by linarith only [f1]) (by linarith only [f2]) (by norm_num)
    have q2 : (99 / 100) ^ 2 ≤ (1 - f) ^ 2 := by gcongr; linarith only [f2]
    norm_num at q1 q2 ⊢
    linarith only [q1, q2]
  have n1 : |f / (2 - f)| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]; linarith
  have hz : |ca ^ 2 * M| ≤ 3 / 100 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ca)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ c0.le c1)).trans M1
  rw [← hM] at he
  have E : |e| ≤ 1 / 100 := by
    rw [he]
    obtain ⟨z, hzz⟩ : ∃ z, z = ca ^ 2 * M := ⟨_, rfl⟩
    rw [← hzz] at hz ⊢
    obtain ⟨z1, z2⟩ := abs_le.mp hz
    have r : 98 / 100 ≤ √(1 + z) := le_sqrt_of_sq_le (by linarith)
    unfold third
    rw [abs_div, abs_of_pos (show 0 < 2 * (1 + √(1 + z)) + z by linarith), div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨g1, g2⟩ := z6_lon_coefs E n1
  refine ⟨g1, fun t => le_trans ?_ g2⟩
  unfold series5
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sin_le_one _).trans ?_) (abs_nonneg _)
  push_cast; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith

set_option maxHeartbeats 2000000 in
/-- **Along a meridian the residual has its sign**: for an azimuth whose sine is `t`, `1e-100` or less, the longitude reached is not past the one
asked by more than `10 t` when the line goes up, and not short of it by more than `10 t` when it goes down. -/
theorem z6_residual_hair (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (hf : |f| ≤ 1 / 100) (s1 c1 s2 c2 d1 d2 x y lam : ℝ)
    (slope : Slope) (c : Array ℝ) (hc : c.size = 7) (neg : s1 < 0) (c10 : 0 < c1) (c20 : 0 < c2)
    (u1 : c1 ^ 2 + s1 ^ 2 = 1) (u2 : c2 ^ 2 + s2 ^ 2 = 1) (le : |s2| ≤ -s1) (x0 : 0 < x) (ua : x ^ 2 + y ^ 2 = 1) (hx : x ≤ 1e-100)
    (l0 : 0 ≤ lam) (l1 : lam < π) :
    (0 < y → (g.lambda12 s1 c1 d1 s2 c2 d2 x y (sin lam) (cos lam) slope c).1.lam12 ≤ 10 * x) ∧
      (y < 0 → -(10 * x) ≤ (g.lambda12 s1 c1 d1 s2 c2 d2 x y (sin lam) (cos lam) slope c).1.lam12) := by
  have pp := pi_pos
  obtain ⟨ca, Q, t1, t2, w, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7⟩ :=
    z6_lambda_value g a f hg hf s1 c1 s2 c2 d1 d2 x y lam slope c hc neg.le (Or.inl neg.ne) c10 c20 u1 u2 le x0 ua l0 l1.le
  rw [b7, if_neg (fun q => l1.ne q.2)]
  clear b7
  have c11 : c1 ≤ 1 := by nlinarith only [sq_nonneg s1, u1, c10]
  have s1a : |s1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith only [sq_nonneg c1, u1]
  have s2a : |s2| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith only [sq_nonneg c2, u2]
  have c12 : c1 ≤ c2 := by
    refine (abs_le_of_sq_le_sq' ?_ c20.le).2
    have : s2 ^ 2 ≤ s1 ^ 2 := by rw [← sq_abs s2, ← neg_sq s1]; gcongr
    linarith only [this, u1, u2]
  have cq : c1 / c2 ≤ 1 := (div_le_one c20).mpr c12
  have cq0 : 0 < c1 / c2 := by positivity
  have ca1 : ca ^ 2 = 1 - (x * c1) ^ 2 := by rw [a2]; linear_combination ua + x ^ 2 * u1
  have xs : x ^ 2 ≤ 1e-100 := by nlinarith only [hx, x0]
  have xc2 : (x * c1) ^ 2 ≤ x ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ c10.le c11)
  have c1a : ca ≤ 1 := by
    refine (abs_le_of_sq_le_sq' ?_ one_pos.le).2
    linarith only [ca1, sq_nonneg (x * c1)]
  have cab : 99 / 100 ≤ ca ^ 2 := by rw [ca1]; norm_num at xs; linarith only [xs, xc2]
  have q1 : 99 / 100 ≤ Q / c2 ∧ Q / c2 ≤ 1 := by
    have h : (Q / c2) ^ 2 = 1 - (x * (c1 / c2)) ^ 2 := by
      rw [div_pow, a4]; field_simp
    have h2 : (x * (c1 / c2)) ^ 2 ≤ x ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ cq0.le cq)
    constructor
    · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [h]; norm_num at xs ⊢; linarith only [xs, h2]
    · refine (abs_le_of_sq_le_sq' ?_ one_pos.le).2
      rw [h]; linarith only [sq_nonneg (x * (c1 / c2))]
  have cc : c1 * c2 ≠ 0 := by positivity
  have r1 : ca ^ 2 * cos w = y * (Q / c2) + x * (x * (c1 / c2) * s1 * s2) := by
    refine mul_left_cancel₀ cc ?_
    rw [show c1 * c2 * (ca ^ 2 * cos w) = ca ^ 2 * c1 * c2 * cos w by ring, b5]; field_simp
  have r2 : ca ^ 2 * sin w = x * (y * (c1 / c2) * s2 - s1 * (Q / c2)) := by
    refine mul_left_cancel₀ cc ?_
    rw [show c1 * c2 * (ca ^ 2 * sin w) = ca ^ 2 * c1 * c2 * sin w by ring, b6]; field_simp
  have y1 : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith only [sq_nonneg x, ua]
  have y99 : 99 / 100 ≤ |y| := by
    refine (abs_le_of_sq_le_sq' ?_ (abs_nonneg _)).2
    rw [sq_abs]; norm_num at xs ⊢; linarith only [xs, ua]
  have k1 : |x * (x * (c1 / c2) * s1 * s2)| ≤ 1 / 100 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos x0, abs_of_pos cq0]
    have : x * (c1 / c2) * |s1| * |s2| ≤ 1 := by
      refine mul_le_one₀ (mul_le_one₀ (mul_le_one₀ ?_ cq0.le cq) (abs_nonneg _) s1a) (abs_nonneg _) s2a
      norm_num at hx; linarith only [hx]
    refine (mul_le_of_le_one_right x0.le this).trans ?_
    norm_num at hx; linarith only [hx]
  have sw : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi b3 b4
  have k2 : sin w ≤ 3 * x := by
    have h1 : |y * (c1 / c2) * s2 - s1 * (Q / c2)| ≤ 1 + 1 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos cq0]; exact mul_le_one₀ (mul_le_one₀ y1 cq0.le cq) (abs_nonneg _) s2a
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ Q / c2 by positivity)]; exact mul_le_one₀ s1a (by positivity) q1.2
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) x0.le
    rw [← r2] at h2
    have h3 := mul_le_mul_of_nonneg_right cab sw
    linarith only [h2, h3, x0]
  have k3 : 97 / 100 ≤ |y * (Q / c2)| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ Q / c2 by positivity)]
    have := mul_le_mul y99 q1.1 (by norm_num) (abs_nonneg _)
    linarith only [this]
  obtain ⟨k4, k5⟩ := abs_le.mp k1
  have ca0 : 0 < ca ^ 2 := by positivity
  have Qp : 0 < Q / c2 := by linarith only [q1.1]
  obtain ⟨z1, z2⟩ := z6_series_size hf a1 c1a e a5
  obtain ⟨S, hS⟩ : ∃ S, S = t2 - t1 + (series5 (C3 e (f / (2 - f))) t2 - series5 (C3 e (f / (2 - f))) t1) := ⟨_, rfl⟩
  have S1 : |S| ≤ 3.2 := by
    rw [hS]
    have q1 := z2 t1
    have q2 := z2 t2
    rw [abs_le] at q1 q2 ⊢
    have := pi_lt_d2
    constructor <;> linarith
  rw [← hS]
  have k6 : |f * A3 e (f / (2 - f)) * (x * c1) * S| ≤ x := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < x * c1 by positivity)]
    have h1 := mul_le_mul hf z1 (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul h1 (mul_le_of_le_one_right x0.le c11) (by positivity) (by norm_num)
    have h3 := mul_le_mul h2 S1 (abs_nonneg _) (by positivity)
    norm_num at h3
    linarith only [h3, x0]
  obtain ⟨k7, k8⟩ := abs_le.mp k6
  have pl := pi_lt_d2
  have jordan (v : ℝ) (v0 : 0 ≤ v) (v1 : v ≤ π / 2) (v2 : sin v ≤ 3 * x) : v ≤ 5 * x := by
    have h1 := mul_le_sin v0 v1
    have h2 := mul_le_mul_of_nonneg_left (h1.trans v2) pp.le
    rw [show π * (2 / π * v) = 2 * v by field_simp] at h2
    have h3 := mul_le_mul_of_nonneg_right pl.le x0.le
    linarith only [h2, h3, x0]
  constructor <;> intro hy
  · rw [abs_of_pos (mul_pos hy Qp)] at k3
    have cw : 0 < cos w := by
      have : 0 < ca ^ 2 * cos w := by rw [r1]; linarith only [k3, k4]
      exact pos_of_mul_pos_right this ca0.le
    have w2 : w ≤ π / 2 := by
      by_contra q
      exact absurd cw (not_lt.mpr (cos_nonpos_of_pi_div_two_le_of_le (not_le.mp q).le (by linarith only [b4, pp])))
    have := jordan w b3 w2 k2
    linarith only [this, k7, l0, x0]
  · rw [abs_of_neg (mul_neg_of_neg_of_pos hy Qp)] at k3
    have cw : cos w < 0 := by
      have : ca ^ 2 * cos w < 0 := by rw [r1]; linarith only [k3, k5]
      exact neg_of_mul_neg_right this ca0.le
    have w2 : π / 2 ≤ w := by
      by_contra q
      exact absurd cw (not_lt.mpr (cos_nonneg_of_mem_Icc ⟨by linarith only [b3, pp], (not_le.mp q).le⟩))
    have := jordan (π - w) (by linarith only [b4]) (by linarith only [w2]) (by rw [sin_pi_sub]; exact k2)
    linarith only [this, k8, l1, x0]

/-- The residual of `lambda12` at an azimuth. -/
noncomputable def residual (g : Geodesic ℝ) (s1 c1 s2 c2 lam p q : ℝ) : ℝ :=
  (g.lambda12 s1 c1 1 s2 c2 1 p q (sin lam) (cos lam) Slope.Skip #[0, 0, 0, 0, 0, 0, 0]).1.lam12

theorem z6_near_one {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1e-100) : ∃ r, 0 < r ∧ t ^ 2 + r ^ 2 = 1 ∧ |r - 1| ≤ 1e-100 := by
  have t2 : t ^ 2 ≤ 1e-100 := by
    have := mul_le_mul t1 t1 t0.le (by norm_num)
    norm_num at this ⊢; linarith
  have h : 0 < 1 - t ^ 2 := by norm_num at t2; linarith
  have r2 := sq_sqrt h.le
  have r0 := sqrt_pos.mpr h
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - t ^ 2) := ⟨_, rfl⟩
  rw [← hr] at r2 r0
  have r1 : r ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg t]) one_pos.le).2
  refine ⟨r, r0, by linarith, ?_⟩
  rw [abs_of_nonpos (by linarith)]
  nlinarith only [r2, r0, r1, t2]

set_option maxHeartbeats 1000000 in
/-- **When the solver gives up, it is near**: the last residual is under `7.4e-8 / √|s1|` rad, whatever
the rounds did, when `s1`, the sine of the reduced latitude farther from the equator, is `1e-12` or more in size. -/
theorem z6_gave_up (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (hf : |f| ≤ 1 / 100) (s1 c1 s2 c2 d1 d2 sa ca lam : ℝ)
    (c : Array ℝ) (hc : c.size = 7) (far : s1 ≤ -1e-12) (c10 : 0 < c1) (c20 : 0 < c2) (u1 : c1 ^ 2 + s1 ^ 2 = 1) (u2 : c2 ^ 2 + s2 ^ 2 = 1)
    (le : |s2| ≤ -s1) (l0 : 0 ≤ lam) (l1 : lam < π) (hs : 0 < sa) (one : sa ^ 2 + ca ^ 2 = 1) :
    let R := rounds g s1 c1 d1 s2 c2 d2 (sin lam) (cos lam) sa ca c
    |R.lam.lam12| ≤ 7.4e-8 / √(-s1) := by
  intro R
  have neg : s1 < 0 := by linarith
  obtain ⟨t0, t1⟩ := z6_tiny
  have c7 : (#[0, 0, 0, 0, 0, 0, 0] : Array ℝ).size = 7 := rfl
  have same (x y : ℝ) (sl : Slope) (c' : Array ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (h : c'.size = 7) :
      (g.lambda12 s1 c1 d1 s2 c2 d2 x y (sin lam) (cos lam) sl c').1.lam12 = residual g s1 c1 s2 c2 lam x y :=
    (z6_lambda_link g a f hg hf s1 c1 s2 c2 d1 d2 x y lam sl c' h neg.le (Or.inl neg.ne) c10 c20 u1 u2 le x0 o).2.1
  have key := z6_rounds_bracket g (residual g s1 c1 s2 c2 lam) s1 c1 d1 s2 c2 d2 (sin lam) (cos lam) sa ca hc hs one
    fun x y sl c' x0 o h => ⟨z6_lambda_size g a f hg _ _ _ _ _ _ _ _ _ _ sl h, same x y sl c' x0 o h⟩
  have fin := z6_rounds_end g s1 c1 d1 s2 c2 d2 (sin lam) (cos lam) sa ca hc hs one fun x y sl c' x0 o h =>
      z6_lambda_size g a f hg _ _ _ _ _ _ _ _ _ _ sl h
  have hR : R = rounds g s1 c1 d1 s2 c2 d2 (sin lam) (cos lam) sa ca c := rfl
  simp only [← hR] at key fin
  clear_value R
  obtain ⟨r1, r2, -⟩ := fin
  obtain ⟨k1, k2⟩ := key
  have rt0 : 0 < √(-s1) := sqrt_pos.mpr (by linarith)
  have c11 : -s1 ≤ 1 := (abs_le_of_sq_le_sq' (by rw [neg_sq]; linarith only [sq_nonneg c1, u1]) one_pos.le).2
  have rt1 : √(-s1) ≤ 1 := sqrt_le_one.mpr c11
  have room : 7.3e-8 / √(-s1) + 1e-99 ≤ 7.4e-8 / √(-s1) := by
    rw [← sub_nonneg, show (7.4e-8 : ℝ) / √(-s1) - (7.3e-8 / √(-s1) + 1e-99) = 1e-9 / √(-s1) - 1e-99 by ring, sub_nonneg, le_div_iff₀ rt0]
    exact (mul_le_of_le_one_right (by norm_num) rt1).trans (by norm_num)
  have B0 : 1e-9 ≤ 7.4e-8 / √(-s1) := by
    rw [le_div_iff₀ rt0]; exact (mul_le_of_le_one_right (by norm_num) rt1).trans (by norm_num)
  rcases k2 with k2 | ⟨L, H, -, b1, b2, b3, b4⟩
  · refine k2.le.trans (le_trans ?_ B0); norm_num
  have near (x y : ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (h1 : |x - R.salp1| ≤ 2.4e-16) (h2 : |y - R.calp1| ≤ 2.4e-16) :=
    z6_residual_near g a f hg hf s1 c1 s2 c2 1 1 R.salp1 R.calp1 x y lam Slope.Skip Slope.Skip _ _ c7 c7 far c10 c20 u1 u2 le r1 x0 r2 o l0 l1
      (by rw [abs_sub_comm]; exact h1) (by rw [abs_sub_comm]; exact h2)
  have hair (x y : ℝ) (x0 : 0 < x) (o : x ^ 2 + y ^ 2 = 1) (h : x ≤ 1e-100) :=
    z6_residual_hair g a f hg hf s1 c1 s2 c2 1 1 x y lam Slope.Skip _ c7 neg c10 c20 u1 u2 le x0 o h l0 l1
  have tt : tiny ≤ (1e-100 : ℝ) := by norm_num at t1 ⊢; linarith
  obtain ⟨ρ, ρ0, ρ1, ρ2⟩ := z6_near_one t0 tt
  rw [k1, abs_le]
  constructor
  · obtain ⟨x, y, x0, o, h1, h2, h3⟩ : ∃ x y, 0 < x ∧ x ^ 2 + y ^ 2 = 1 ∧ |x - R.salp1| ≤ 2.4e-16 ∧ |y - R.calp1| ≤ 2.4e-16 ∧
        -(1e-99 : ℝ) ≤ residual g s1 c1 s2 c2 lam x y := by
      rcases H with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · refine ⟨tiny, -ρ, t0, by rw [neg_sq]; exact ρ1, by rw [← e1]; exact b3.trans (by norm_num), ?_, ?_⟩
        · rw [e2] at b4
          rw [show -ρ - R.calp1 = -(ρ - 1) + (-1 - R.calp1) by ring]
          have q : |-(ρ - 1)| ≤ 1e-100 := by rw [abs_neg]; exact ρ2
          exact (abs_add_le _ _).trans ((add_le_add q b4).trans (by norm_num))
        · refine le_trans ?_ ((hair tiny (-ρ) t0 (by rw [neg_sq]; exact ρ1) tt).2 (by linarith))
          norm_num at t1 ⊢; linarith
      · exact ⟨_, _, e1, e2, b3.trans (by norm_num), b4.trans (by norm_num), le_trans (by norm_num) e3.le⟩
    have := (abs_le.mp (near x y x0 o h1 h2)).1
    unfold residual at h3 ⊢
    linarith
  · obtain ⟨x, y, x0, o, h1, h2, h3⟩ : ∃ x y, 0 < x ∧ x ^ 2 + y ^ 2 = 1 ∧ |x - R.salp1| ≤ 2.4e-16 ∧ |y - R.calp1| ≤ 2.4e-16 ∧
        residual g s1 c1 s2 c2 lam x y ≤ 1e-99 := by
      rcases L with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · refine ⟨tiny, ρ, t0, ρ1, by rw [← e1]; exact b1.trans (by norm_num), ?_, ?_⟩
        · rw [e2] at b2
          rw [show ρ - R.calp1 = (ρ - 1) + (1 - R.calp1) by ring]
          refine (abs_add_le _ _).trans ((add_le_add ρ2 b2).trans (by norm_num))
        · refine le_trans ((hair tiny ρ t0 ρ1 tt).1 ρ0) ?_
          norm_num at t1 ⊢; linarith
      · exact ⟨_, _, e1, e2, b1.trans (by norm_num), b2.trans (by norm_num), e3.le.trans (by norm_num)⟩
    have := (abs_le.mp (near x y x0 o h1 h2)).2
    unfold residual at h3 ⊢
    linarith

end ProjModel.Z6Geod
