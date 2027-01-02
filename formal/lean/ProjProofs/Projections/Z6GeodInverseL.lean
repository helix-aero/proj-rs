import ProjProofs.Projections.Z6GeodInverseK

/-! # `geodesic`: the direct problem along a meridian, in the azimuth north or south or a hair from it -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

/-- Two angles of the right half plane are as near as the cross product of their vectors says. -/
theorem z6_angle_near {x y x' y' D : ℝ} (hx : 0 < x) (hx' : 0 < x') (hD : 0 < D) (h : D ≤ √(x ^ 2 + y ^ 2) * √(x' ^ 2 + y' ^ 2))
    (front : 0 ≤ x * x' + y * y') :
    |arctan (y / x) - arctan (y' / x')| ≤ π / 2 * (|y * x' - y' * x| / D) := by
  obtain ⟨A, hA⟩ : ∃ A, A = arctan (y / x) - arctan (y' / x') := ⟨_, rfl⟩
  rw [← hA]
  have b1 := arctan_mem_Ioo (y / x)
  have b2 := arctan_mem_Ioo (y' / x')
  have r1 : 0 < √(x ^ 2 + y ^ 2) := sqrt_pos.mpr (by positivity)
  have r2 : 0 < √(x' ^ 2 + y' ^ 2) := sqrt_pos.mpr (by positivity)
  have e (u v : ℝ) (hu : 0 < u) : cos (arctan (v / u)) = u / √(u ^ 2 + v ^ 2) ∧ sin (arctan (v / u)) = v / √(u ^ 2 + v ^ 2) := by
    have q : √(1 + (v / u) ^ 2) = √(u ^ 2 + v ^ 2) / u := by
      rw [show 1 + (v / u) ^ 2 = (u ^ 2 + v ^ 2) / u ^ 2 by field_simp, sqrt_div' _ (sq_nonneg u), sqrt_sq hu.le]
    have p : 0 < √(u ^ 2 + v ^ 2) := sqrt_pos.mpr (by positivity)
    rw [cos_arctan, sin_arctan, q]
    constructor <;> field_simp
  obtain ⟨c1, s1⟩ := e x y hx
  obtain ⟨c2, s2⟩ := e x' y' hx'
  have sA : sin A = (y * x' - y' * x) / (√(x ^ 2 + y ^ 2) * √(x' ^ 2 + y' ^ 2)) := by
    rw [hA, sin_sub, c1, s1, c2, s2]; field_simp
  have sb : |sin A| ≤ |y * x' - y' * x| / D := by
    rw [sA, abs_div, abs_of_pos (mul_pos r1 r2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hD h
  have range : |A| < π := abs_lt.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
  have half : |A| ≤ π / 2 := by
    have cA : 0 ≤ cos A := by
      have : cos A = (x * x' + y * y') / (√(x ^ 2 + y ^ 2) * √(x' ^ 2 + y' ^ 2)) := by
        rw [hA, cos_sub, c1, s1, c2, s2]; field_simp
      rw [this]; positivity
    by_contra z
    have := cos_neg_of_pi_div_two_lt_of_lt (not_le.mp z) (by linarith [pi_pos])
    rw [cos_abs] at this
    linarith
  have key : |A| ≤ π / 2 → |A| ≤ π / 2 * |sin A| := by
    intro h
    have := mul_le_sin (abs_nonneg A) h
    have q : sin |A| = |sin A| := by
      rcases abs_choice A with w | w
      · rw [w, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (abs_eq_self.mp w) (by rw [← w]; exact range.le))]
      · have : A ≤ 0 := abs_eq_neg_self.mp w
        rw [w, sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le this (by linarith [(abs_lt.mp range).1]))]
    rw [q] at this
    have h2 := mul_le_mul_of_nonneg_left this (show 0 ≤ π / 2 by positivity)
    rwa [show π / 2 * (2 / π * |A|) = |A| by field_simp] at h2
  exact (key half).trans (mul_le_mul_of_nonneg_left sb (by positivity))

/-- The latitude answered near a meridian: `r` is the side of the globe where the arc ends. -/
theorem z6_meridian_lat {g sa ca u t2 cb2 r K : ℝ} (g1 : 99 / 100 ≤ g) (g2 : g ≤ 101 / 100) (one : sa ^ 2 + ca ^ 2 = 1) (ca9 : 99 / 100 ≤ ca)
    (hr : r = 1 ∨ r = -1) (c2 : 0 < cb2) (h2 : cos t2 = cb2 * r) (near : |u - t2| ≤ K) (small : K ≤ cb2 / 100) :
    |arctan (ca * sin u / (g * cosB sa ca u)) - arctan (sin t2 / (g * cb2))| ≤ 163 / 100 * (K + |sa|) ∧ 99 / 100 * cb2 ≤ cos u * r := by
  have rr : r * r = 1 := by rcases hr with h | h <;> rw [h] <;> norm_num
  have ra : |r| = 1 := by rcases hr with h | h <;> rw [h] <;> norm_num
  have cb1 : cb2 ≤ 1 := by
    have : cb2 = cos t2 * r := by rw [h2]; linear_combination -cb2 * rr
    rw [this]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ra, mul_one]; exact abs_cos_le_one _
  have cu : 99 / 100 * cb2 ≤ cos u * r := by
    have q : cos u * r - cb2 = (cos u - cos t2) * r := by rw [h2]; linear_combination cb2 * rr
    have : |cos u * r - cb2| ≤ K := by rw [q, abs_mul, ra, mul_one]; exact (abs_cos_sub_cos_le u t2).trans near
    linarith [(abs_le.mp this).1]
  refine ⟨?_, cu⟩
  have ca1 : ca ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg sa]) one_pos.le).2
  have ca0 : 0 < ca := by linarith
  have cu0 : 0 < cos u * r := by linarith [mul_pos (show (0 : ℝ) < 99 / 100 by norm_num) c2]
  have absu : |cos u| = cos u * r := by
    rw [← abs_of_pos cu0, abs_mul, ra, mul_one]
  have inner : 0 < sa ^ 2 + (ca * cos u) ^ 2 := by
    have : 0 < (ca * (cos u * r)) ^ 2 := by positivity
    have e : (ca * (cos u * r)) ^ 2 = (ca * cos u) ^ 2 := by linear_combination (ca * cos u) ^ 2 * rr
    rw [e] at this; linarith [sq_nonneg sa]
  have B0 : 0 < cosB sa ca u := sqrt_pos.mpr inner
  have B2 : cosB sa ca u ^ 2 = sa ^ 2 + (ca * cos u) ^ 2 := sq_sqrt inner.le
  have B3 : ca * (cos u * r) ≤ cosB sa ca u := by
    refine (abs_le_of_sq_le_sq' ?_ B0.le).2
    rw [B2]
    have e : (ca * (cos u * r)) ^ 2 = (ca * cos u) ^ 2 := by linear_combination (ca * cos u) ^ 2 * rr
    rw [e]; linarith [sq_nonneg sa]
  have B4 : cosB sa ca u ≤ ca * (cos u * r) + |sa| := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [B2]
    have e : (ca * cos u) ^ 2 = (ca * (cos u * r)) ^ 2 := by linear_combination -(ca * cos u) ^ 2 * rr
    rw [e, ← sq_abs sa]
    have : 0 ≤ ca * (cos u * r) * |sa| := by positivity
    linarith
  have g0 : 0 < g := by linarith
  have front : 0 ≤ g * cosB sa ca u * (g * cb2) + ca * sin u * sin t2 := by
    have c1 : 0 ≤ cos (u - t2) - 2 / 100 := by
      have := one_sub_sq_div_two_le_cos (x := u - t2)
      have q : (u - t2) ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; gcongr; linarith
      linarith
    have e1 : cb2 * (cos u * r) = cos u * cos t2 := by rw [h2]; ring
    have q1 : g ^ 2 * (ca * (cos u * r)) * cb2 ≤ g ^ 2 * cosB sa ca u * cb2 := by gcongr
    have q2 : (98 / 100) * (cb2 * (cos u * r)) ≤ g ^ 2 * (cb2 * (cos u * r)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (99 / 100) ^ 2 ≤ g ^ 2 := by gcongr
      linarith
    have q3 : cb2 * (cos u * r) ≤ 1 := by rw [e1]; linarith [abs_le.mp (show |cos u * cos t2| ≤ 1 by
        rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _))]
    have q4 : 0 ≤ g ^ 2 * (cb2 * (cos u * r)) + sin u * sin t2 := by rw [cos_sub] at c1; linarith
    have q5 := mul_nonneg ca0.le q4
    linarith
  have D : (98 / 100 : ℝ) ≤ √((g * cosB sa ca u) ^ 2 + (ca * sin u) ^ 2) * √((g * cb2) ^ 2 + sin t2 ^ 2) := by
    have gg : (99 / 100) ^ 2 ≤ g ^ 2 := by gcongr
    have d1 : 99 / 100 ≤ √((g * cosB sa ca u) ^ 2 + (ca * sin u) ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have e : cosB sa ca u ^ 2 + (ca * sin u) ^ 2 = 1 := by rw [B2]; linear_combination ca ^ 2 * sin_sq_add_cos_sq u + one
      have := mul_le_mul_of_nonneg_right gg (sq_nonneg (cosB sa ca u))
      rw [mul_pow]
      linarith [sq_nonneg (ca * sin u)]
    have d2 : 99 / 100 ≤ √((g * cb2) ^ 2 + sin t2 ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have e : cb2 ^ 2 + sin t2 ^ 2 = 1 := by
        have : cb2 ^ 2 = cos t2 ^ 2 := by rw [h2]; linear_combination -(cb2 ^ 2) * rr
        rw [this]; exact cos_sq_add_sin_sq t2
      have := mul_le_mul_of_nonneg_right gg (sq_nonneg cb2)
      rw [mul_pow]
      linarith [sq_nonneg (sin t2)]
    have := mul_le_mul d1 d2 (by norm_num) (sqrt_nonneg _)
    linarith
  refine (z6_angle_near (mul_pos g0 B0) (mul_pos g0 c2) (by norm_num) D front).trans ?_
  have cross : |ca * sin u * (g * cb2) - sin t2 * (g * cosB sa ca u)| ≤ 101 / 100 * (K + |sa|) := by
    have e : ca * sin u * (g * cb2) - sin t2 * (g * cosB sa ca u) =
        g * (ca * (r * sin (u - t2)) - sin t2 * (cosB sa ca u - ca * (cos u * r))) := by
      have c : cb2 = cos t2 * r := by rw [h2]; linear_combination -cb2 * rr
      rw [sin_sub, c]; ring
    have a1 : |ca * (r * sin (u - t2))| ≤ K := by
      rw [abs_mul, abs_mul, ra, one_mul, abs_of_pos ca0]
      calc _ ≤ 1 * |u - t2| := mul_le_mul ca1 abs_sin_le_abs (abs_nonneg _) one_pos.le
        _ ≤ K := by rw [one_mul]; exact near
    have a2 : |sin t2 * (cosB sa ca u - ca * (cos u * r))| ≤ |sa| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ cosB sa ca u - ca * (cos u * r) by linarith)]
      calc _ ≤ 1 * (cosB sa ca u - ca * (cos u * r)) := mul_le_mul_of_nonneg_right (abs_sin_le_one _) (by linarith)
        _ ≤ |sa| := by linarith
    rw [e, abs_mul, abs_of_pos g0]
    exact mul_le_mul g2 ((abs_sub _ _).trans (add_le_add a1 a2)) (abs_nonneg _) (by norm_num)
  have KS : 0 ≤ K + |sa| := add_nonneg ((abs_nonneg _).trans near) (abs_nonneg _)
  have q : |ca * sin u * (g * cb2) - sin t2 * (g * cosB sa ca u)| / (98 / 100) ≤ 101 / 98 * (K + |sa|) := by rw [div_le_iff₀ (by norm_num)]; linarith
  calc _ ≤ 315 / 200 * (101 / 98 * (K + |sa|)) := mul_le_mul (by linarith [pi_lt_d2]) q (by positivity) (by norm_num)
    _ ≤ _ := by linarith

/-- The latitude answered near a pole, on a meridian: `x0` is the cosine that the program takes, `cb2` the cosine of the place. -/
theorem z6_meridian_lat_any {g u t2 x0 K : ℝ} (g1 : 99 / 100 ≤ g) (g2 : g ≤ 101 / 100) (hx : 0 < x0) (ht : 0 < |cos t2|)
    (x0u : |(x0 - |cos u|)| ≤ 1e-99)
    (near : |u - t2| ≤ K) (small : K ≤ 1 / 100) :
    |arctan (sin u / (g * x0)) - arctan (sin t2 / (g * |cos t2|))| ≤ 331 / 100 * K + 1e-98 := by
  have g0 : 0 < g := by linarith
  have K0 := (abs_nonneg _).trans near
  have cb := abs_cos_le_one t2
  have cu := abs_cos_le_one u
  have xu := abs_le.mp x0u
  have cc := (abs_abs_sub_abs_le_abs_sub (cos u) (cos t2)).trans ((abs_cos_sub_cos_le u t2).trans near)
  have ss := (abs_sin_sub_sin_le u t2).trans near
  have c1 : 999 / 1000 ≤ cos (u - t2) := by
    have := one_sub_sq_div_two_le_cos (x := u - t2)
    have q : (u - t2) ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; gcongr; linarith
    linarith
  have dot : 999 / 1000 ≤ |cos u| * |cos t2| + sin u * sin t2 := by
    rw [cos_sub] at c1
    rw [← abs_mul]; linarith [le_abs_self (cos u * cos t2)]
  have prod : |cos u| * |cos t2| ≤ 1 := by
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul cu cb (abs_nonneg _) one_pos.le
      _ = 1 := one_mul 1
  have gg : (99 / 100) ^ 2 ≤ g ^ 2 := by gcongr
  have front : 0 ≤ g * x0 * (g * |cos t2|) + sin u * sin t2 := by
    have q0 : |cos u| * |cos t2| - 1e-99 ≤ x0 * |cos t2| := by
      have := mul_le_mul_of_nonneg_right (show |cos u| - 1e-99 ≤ x0 by linarith [xu.1]) ht.le
      have := mul_le_mul_of_nonneg_left cb (show (0 : ℝ) ≤ 1e-99 by norm_num)
      linarith
    have q1 := mul_le_mul_of_nonneg_right gg (mul_pos hx ht).le
    have q2 : 0 ≤ x0 * |cos t2| := (mul_pos hx ht).le
    norm_num at q0 q1
    linarith
  have D : (97 / 100 : ℝ) ≤ √((g * x0) ^ 2 + sin u ^ 2) * √((g * |cos t2|) ^ 2 + sin t2 ^ 2) := by
    have d1 : 989 / 1000 ≤ √((g * x0) ^ 2 + sin u ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have a1 : |cos u| ^ 2 - 2e-99 ≤ x0 ^ 2 := by
        rcases le_or_gt |cos u| 1e-99 with w | w
        · have h1 : |cos u| ^ 2 ≤ 1 * 1e-99 := by rw [pow_two]; exact mul_le_mul cu w (abs_nonneg _) one_pos.le
          linarith [sq_nonneg x0]
        · have : (|cos u| - 1e-99) ^ 2 ≤ x0 ^ 2 := by
            refine pow_le_pow_left₀ (by linarith) (by linarith [xu.1]) 2
          linarith
      have := mul_le_mul_of_nonneg_right gg (sq_nonneg x0)
      rw [mul_pow]
      rw [sq_abs] at a1
      norm_num at a1
      linarith [sin_sq_add_cos_sq u, sq_nonneg (sin u)]
    have d2 : 99 / 100 ≤ √((g * |cos t2|) ^ 2 + sin t2 ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have := mul_le_mul_of_nonneg_right gg (sq_nonneg |cos t2|)
      rw [mul_pow]
      rw [sq_abs] at this ⊢
      linarith [sin_sq_add_cos_sq t2, sq_nonneg (sin t2)]
    have := mul_le_mul d1 d2 (by norm_num) (sqrt_nonneg _)
    linarith
  refine (z6_angle_near (mul_pos g0 hx) (mul_pos g0 ht) (by norm_num) D front).trans ?_
  have cross : |sin u * (g * |cos t2|) - sin t2 * (g * x0)| ≤ 101 / 100 * (2 * K + 1e-99) := by
    have e : sin u * (g * |cos t2|) - sin t2 * (g * x0) =
        g * (-(sin u * (|cos u| - |cos t2|)) + |cos u| * (sin u - sin t2) - sin t2 * (x0 - |cos u|)) := by ring
    have a1 : |-(sin u * (|cos u| - |cos t2|))| ≤ K := by
      rw [abs_neg, abs_mul]
      calc _ ≤ 1 * K := mul_le_mul (abs_sin_le_one _) cc (abs_nonneg _) one_pos.le
        _ = K := one_mul K
    have a2 : |(|cos u|) * (sin u - sin t2)| ≤ K := by
      rw [abs_mul, abs_abs]
      calc _ ≤ 1 * K := mul_le_mul cu ss (abs_nonneg _) one_pos.le
        _ = K := one_mul K
    have a3 : |sin t2 * (x0 - |cos u|)| ≤ 1e-99 := by
      rw [abs_mul]
      calc _ ≤ 1 * 1e-99 := mul_le_mul (abs_sin_le_one _) x0u (abs_nonneg _) one_pos.le
        _ = _ := one_mul _
    rw [e, abs_mul, abs_of_pos g0]
    exact mul_le_mul g2 ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3) |>.trans (by linarith)) (abs_nonneg _)
        (by norm_num)
  have q : |sin u * (g * |cos t2|) - sin t2 * (g * x0)| / (97 / 100) ≤ 101 / 97 * (2 * K + 1e-99) := by rw [div_le_iff₀ (by norm_num)]; linarith
  calc _ ≤ 315 / 200 * (101 / 97 * (2 * K + 1e-99)) := mul_le_mul (by linarith [pi_lt_d2]) q (by positivity) (by norm_num)
    _ ≤ _ := by norm_num; linarith

/-- `direct` along an arc of meridian, the latitude alone, wherever the arc ends, up to the pole. -/
theorem z6_meridian_direct_lat (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 lat2 q κ s δ : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hl2 : |lat2| ≤ 90) (hc2 : 0 < cosReduced (1 - f) lat2)
    (hz : sin (azi1 * (π / 180)) = 0) (hq : cos (azi1 * (π / 180)) = q) (q1 : q = 1 ∨ q = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Mer f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) q (sinReduced (1 - f) lat2) (cosReduced (1 - f) lat2) κ s δ) (δ1 : δ ≤ 1 / 1000) :
    |((g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 - lat2) * (π / 180)| ≤ 795 * |f / (2 - f)| ^ 7 + 4 * δ + 1e-98 := by
  obtain ⟨t1, t2, e1, e2, e3, e4, e5, e6⟩ := h
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have small := z6_third_small hf
  have t0 : (0 : ℝ) < tiny ∧ (tiny : ℝ) ≤ 1e-100 := by
    unfold tiny
    refine ⟨sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]), ?_⟩
    exact sqrt_le_iff.mpr ⟨by norm_num, by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]⟩
  obtain ⟨e, he⟩ : ∃ e, e = f / (2 - f) := ⟨_, rfl⟩
  have key := z6_direct_meridian g a f hg ha hf lat1 lon1 azi1 s t1 hl hc hz e1.symm (by rw [hq, e2])
  simp only [z6_third_flat hf] at key
  rw [← he] at key e6 small ⊢
  have A2 := (x3_j_size le_rfl small t1).2.2.1
  have A0 : 0 < A1 e := by linarith
  have δ0 := (abs_nonneg _).trans e6
  have tau : |t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2)| ≤ 100 / 99 * δ := by
    have : t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2) = (s - (seriesLength e t2 - seriesLength e t1)) / A1 e := by
      unfold seriesLength; field_simp; ring
    rw [this, abs_div, abs_of_pos A0, div_le_iff₀ A0]
    nlinarith
  have back := z6_arc_back le_rfl small tau
  obtain ⟨u, hu⟩ : ∃ u, u = t1 + series (C1 e) t1 + s / A1 e + series (C1p e) (t1 + series (C1 e) t1 + s / A1 e) := ⟨_, rfl⟩
  rw [← hu] at back key
  have n0 : 0 ≤ |e| ^ 7 := by positivity
  have n1 : |e| ^ 7 ≤ (1 / 100) ^ 7 := by gcongr
  have cb : |cos t2| = cosReduced (1 - f) lat2 := by
    rw [e4, abs_mul, abs_of_pos hc2, abs_mul]
    rcases q1 with h | h <;> rcases hκ with h' | h' <;> rw [h, h'] <;> norm_num
  have out : ∃ x0, 0 < x0 ∧ |(x0 - |cos u|)| ≤ 1e-99 ∧ (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 = atan2dx (sin u) ((1 - f) * x0) := by
    by_cases cu : cos u = 0
    · refine ⟨tiny, t0.1, ?_, key.1 cu⟩
      rw [cu, abs_zero, sub_zero, abs_of_pos t0.1]; exact t0.2.trans (by norm_num)
    · exact ⟨|cos u|, abs_pos.mpr cu, by rw [sub_self, abs_zero]; norm_num, (key.2 cu).1⟩
  obtain ⟨x0, x1, x2, x3⟩ := out
  have la : lat2 * (π / 180) = arctan (sin t2 / ((1 - f) * cosReduced (1 - f) lat2)) := by
    have u2 := x3_d_reduced_one (lat := lat2) g0.ne'
    have hB : cosReduced (1 - f) lat2 = cosB 0 1 (arcsin (sinReduced (1 - f) lat2)) := by
      unfold cosB
      rw [one_mul, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs, cos_arcsin, abs_of_nonneg (sqrt_nonneg _),
        show 1 - sinReduced (1 - f) lat2 ^ 2 = cosReduced (1 - f) lat2 ^ 2 by linarith, sqrt_sq hc2.le]
    have sb : -1 ≤ sinReduced (1 - f) lat2 ∧ sinReduced (1 - f) lat2 ≤ 1 :=
      abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg (cosReduced (1 - f) lat2)]) one_pos.le)
    have := (z6_lat_back (sa := 0) (ca := 1) g0 hl2 hc2 (by rw [sin_arcsin sb.1 sb.2, one_mul]) hB).1
    rw [this]; unfold latAt
    rw [← hB, sin_arcsin sb.1 sb.2, one_mul, e3]
  rw [sub_mul, x3, z6_atan2dx_right (mul_pos g0 x1), la, ← cb]
  refine (z6_meridian_lat_any (by linarith) (by linarith) x1 (by rw [cb]; exact hc2) x2 back (by linarith)).trans ?_
  linarith

/-- `direct` along an arc of meridian, over a length that is its length within `δ`: the latitude within `395 |n|^7 + 175/100 δ` rad, and the
longitude of the start, or the opposite one over a pole, exactly. -/
theorem z6_meridian_direct (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 lat2 q κ s δ : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hl2 : |lat2| ≤ 90) (hc2 : 0 < cosReduced (1 - f) lat2)
    (hz : sin (azi1 * (π / 180)) = 0) (hq : cos (azi1 * (π / 180)) = q) (q1 : q = 1 ∨ q = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Mer f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) q (sinReduced (1 - f) lat2) (cosReduced (1 - f) lat2) κ s δ)
    (wide : 25000 * |f / (2 - f)| ^ 7 + 110 * δ ≤ cos (lat2 * (π / 180))) :
    |((g.direct lat1 lon1 azi1 (a * (1 - f) * s)).1 - lat2) * (π / 180)| ≤ 395 * |f / (2 - f)| ^ 7 + 175 / 100 * δ ∧
      ∃ k : ℤ, (g.direct lat1 lon1 azi1 (a * (1 - f) * s)).2 * (π / 180) = lon1 * (π / 180) + (if κ = 1 then 0 else π) + 2 * π * k := by
  obtain ⟨t1, t2, e1, e2, e3, e4, e5, e6⟩ := h
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have small := z6_third_small hf
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  obtain ⟨e, he⟩ : ∃ e, e = f / (2 - f) := ⟨_, rfl⟩
  have key := z6_direct_meridian g a f hg ha hf lat1 lon1 azi1 s t1 hl hc hz e1.symm (by rw [hq, e2])
  simp only [z6_third_flat hf] at key
  rw [← he] at key e6 small wide ⊢
  have A2 := (x3_j_size le_rfl small t1).2.2.1
  have A0 : 0 < A1 e := by linarith
  have δ0 := (abs_nonneg _).trans e6
  have tau : |t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2)| ≤ 100 / 99 * δ := by
    have : t1 + series (C1 e) t1 + s / A1 e - (t2 + series (C1 e) t2) = (s - (seriesLength e t2 - seriesLength e t1)) / A1 e := by
      unfold seriesLength; field_simp; ring
    rw [this, abs_div, abs_of_pos A0, div_le_iff₀ A0]
    nlinarith
  have back := z6_arc_back le_rfl small tau
  obtain ⟨u, hu⟩ : ∃ u, u = t1 + series (C1 e) t1 + s / A1 e + series (C1p e) (t1 + series (C1 e) t1 + s / A1 e) := ⟨_, rfl⟩
  rw [← hu] at back key
  have n0 : 0 ≤ |e| ^ 7 := by positivity
  have hp : (0 : ℝ) < π / 180 := by positivity
  have c0 : 0 < cos (lat2 * (π / 180)) := by
    have := hc2
    unfold cosReduced at this
    by_contra z
    exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp z) (sqrt_nonneg _)))
  have low := z6_cos_reduced_low hf c0
  have hr : q * κ = 1 ∨ q * κ = -1 := by rcases q1 with h | h <;> rcases hκ with h' | h' <;> rw [h, h'] <;> norm_num
  have K1 : 240 * |e| ^ 7 + 105 / 100 * (100 / 99 * δ) ≤ cosReduced (1 - f) lat2 / 100 := by linarith
  obtain ⟨lt, cu⟩ := z6_meridian_lat (g := 1 - f) (sa := 0) (ca := 1) (by linarith) (by linarith) (by norm_num) (by norm_num) hr hc2 e4 back K1
  have qq : q * q = 1 := by rcases q1 with h | h <;> rw [h] <;> norm_num
  have cup : 0 < cos u * (q * κ) := by linarith
  have cu0 : cos u ≠ 0 := by intro z; rw [z, zero_mul] at cup; exact lt_irrefl _ cup
  obtain ⟨d1, k, d2⟩ := key.2 cu0
  have B : cosB 0 1 u = |cos u| := by unfold cosB; rw [one_mul, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs]
  constructor
  · have la : lat2 * (π / 180) = arctan (sin t2 / ((1 - f) * cosReduced (1 - f) lat2)) := by
      have u2 := x3_d_reduced_one (lat := lat2) g0.ne'
      have hB : cosReduced (1 - f) lat2 = cosB 0 1 (arcsin (sinReduced (1 - f) lat2)) := by
        unfold cosB
        rw [one_mul, zero_pow two_ne_zero, zero_add, sqrt_sq_eq_abs, cos_arcsin, abs_of_nonneg (sqrt_nonneg _), show 1 - sinReduced
            (1 - f) lat2 ^ 2 = cosReduced (1 - f) lat2 ^ 2 by linarith,
          sqrt_sq hc2.le]
      have sb : -1 ≤ sinReduced (1 - f) lat2 ∧ sinReduced (1 - f) lat2 ≤ 1 := abs_le.mp
          (abs_le_of_sq_le_sq (by linarith [sq_nonneg (cosReduced (1 - f) lat2)]) one_pos.le)
      have := (z6_lat_back (sa := 0) (ca := 1) g0 hl2 hc2 (by rw [sin_arcsin sb.1 sb.2, one_mul]) hB).1
      rw [this]; unfold latAt
      rw [← hB, sin_arcsin sb.1 sb.2, one_mul, e3]
    rw [sub_mul, d1, z6_atan2dx_right (mul_pos g0 (abs_pos.mpr cu0)), la]
    rw [B, one_mul, abs_zero, add_zero] at lt
    exact lt.trans (by linarith)
  · refine ⟨k, ?_⟩
    rw [d2]
    have sg : (0 < cos u * cos t1) ↔ κ = 1 := by
      have cb : 0 < cosReduced (1 - f) lat1 := lt_of_lt_of_le t0 hc
      have e : cos u * cos t1 = cosReduced (1 - f) lat1 * (cos u * (q * κ)) * κ := by
        have κκ : κ * κ = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
        rw [e2]; linear_combination -(cosReduced (1 - f) lat1 * cos u * q) * κκ
      have p := mul_pos cb cup
      rw [e]
      rcases hκ with h | h
      · rw [h] at p ⊢; simpa using p
      · rw [h] at p ⊢
        constructor
        · intro z; linarith
        · intro z; norm_num at z
    simp only [sg]

end ProjModel.Z6Geod
