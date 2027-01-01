import ProjProofs.Projections.Aeqd
import ProjModel.Gen.projections.aeqd.s02
import ProjProofs.Core.RoundTripBounds
import ProjProofs.Projections.Z6Kernel

/-! # `aeqd +guam`: how far three rounds of its inverse come back to the point drawn -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.aeqd

open Real LemmasB Gen.projmath

theorem z6_sin_mul_lipschitz {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) : |sin (k * a) - sin (k * b)| ≤ k * |a - b| := by
  refine (abs_sin_sub_sin_le _ _).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hk]

theorem z6_six_lipschitz (g1 g2 g3 g4 g5 g6 a b : ℝ) :
    |auxlat_convert a #[g1, g2, g3, g4, g5, g6] - auxlat_convert b #[g1, g2, g3, g4, g5, g6]| ≤
      (1 + (2 * |g1| + 4 * |g2| + 6 * |g3| + 8 * |g4| + 10 * |g5| + 12 * |g6|)) * |a - b| := by
  have t : ∀ g k : ℝ, 0 ≤ k → |g * sin (k * a) - g * sin (k * b)| ≤ k * |g| * |a - b| := by
    intro g k hk
    rw [← mul_sub, abs_mul, show k * |g| * |a - b| = |g| * (k * |a - b|) by ring]
    exact mul_le_mul_of_nonneg_left (z6_sin_mul_lipschitz hk a b) (abs_nonneg _)
  rw [convert_six, convert_six]
  have h1 := abs_le.mp (t g1 2 (by norm_num))
  have h2 := abs_le.mp (t g2 4 (by norm_num))
  have h3 := abs_le.mp (t g3 6 (by norm_num))
  have h4 := abs_le.mp (t g4 8 (by norm_num))
  have h5 := abs_le.mp (t g5 10 (by norm_num))
  have h6 := abs_le.mp (t g6 12 (by norm_num))
  have h0 := abs_le.mp (le_refl |a - b|)
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- The inverse of the meridian arc stretches a difference of arcs by at most `1.01`, for a third flattening up to `1/500`. -/
theorem z6_meridian_inverse_lipschitz {n : ℝ} (hn : |n| ≤ 1 / 500) (a b : ℝ) :
    |Meridian.inverse (Meridian.new n) a - Meridian.inverse (Meridian.new n) b| ≤ 1.01 * |a - b| := by
  have hn' : |n| ≤ 1 / 100 := hn.trans (by norm_num)
  have hb := abs_le.mp hn
  have g1 := coef_bound [(768, 0, 0), (-432, 2, 0), (269, 4, 0)] 512 (by norm_num) ((151 / 100)) (by decide +kernel) hn'
    (n ^ 1 * ((3 / 2) + n ^ 2 * ((-(27 / 32)) + n ^ 2 * (269 / 512)))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g2 := coef_bound [(5376, 0, 0), (-7040, 2, 0), (6759, 4, 0)] 4096 (by norm_num) ((33 / 25)) (by decide +kernel) hn'
    (n ^ 2 * ((21 / 16) + n ^ 2 * ((-(55 / 32)) + n ^ 2 * (6759 / 4096)))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g3 := coef_bound [(604, 0, 0), (-1251, 2, 0)] 384 (by norm_num) ((79 / 50)) (by decide +kernel) hn'
    (n ^ 3 * ((151 / 96) + n ^ 2 * (-(417 / 128)))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g4 := coef_bound [(5485, 0, 0), (-15543, 2, 0)] 2560 (by norm_num) ((43 / 20)) (by decide +kernel) hn'
    (n ^ 4 * ((1097 / 512) + n ^ 2 * (-(15543 / 2560)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g5 := coef_bound [(8011, 0, 0)] 2560 (by norm_num) ((313 / 100)) (by decide +kernel) hn' (n ^ 5 * (8011 / 2560)) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g6 := coef_bound [(293393, 0, 0)] 61440 (by norm_num) ((239 / 50)) (by decide +kernel) hn' (n ^ 6 * (293393 / 61440)) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have pw : ∀ k : ℕ, |n| ^ k ≤ (1 / 500) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg n) hn k
  push_cast at g1 g2 g3 g4 g5 g6
  have hr : (1 : ℝ) / 1.002 ≤ rectifying_radius n := by
    rw [rectifying_radius_eq, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [sq_nonneg n, pow_nonneg (sq_nonneg n) 2, pow_nonneg (sq_nonneg n) 3]
  have hr0 : 0 < rectifying_radius n := lt_of_lt_of_le (by norm_num) hr
  have hdiv : |a / rectifying_radius n - b / rectifying_radius n| ≤ 1.002 * |a - b| := by
    rw [← sub_div, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    have : 1 ≤ 1.002 * rectifying_radius n := by
      have := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 1.002 by norm_num)
      norm_num at this ⊢; linarith
    nlinarith [abs_nonneg (a - b)]
  unfold Meridian.inverse Meridian.new
  rw [mu_to_phi]
  simp only [Option.getD_some]
  num_goal
  refine (z6_six_lipschitz _ _ _ _ _ _ _ _).trans ?_
  have hs := mul_le_mul (c := |a / rectifying_radius n - b / rectifying_radius n|) (b := 1.0062)
    (show 1 + (2 * |n ^ 1 * ((3 / 2) + n ^ 2 * ((-(27 / 32)) + n ^ 2 * (269 / 512)))| +
      4 * |n ^ 2 * ((21 / 16) + n ^ 2 * ((-(55 / 32)) + n ^ 2 * (6759 / 4096)))| + 6 * |n ^ 3 * ((151 / 96) + n ^ 2 * (-(417 / 128)))| +
      8 * |n ^ 4 * ((1097 / 512) + n ^ 2 * (-(15543 / 2560)))| + 10 * |n ^ 5 * (8011 / 2560)| + 12 * |n ^ 6 * (293393 / 61440)|) ≤ 1.0062 by
        have p1 := pw 1
        have p2 := pw 2
        have p3 := pw 3
        have p4 := pw 4
        have p5 := pw 5
        have p6 := pw 6
        norm_num at p1 p2 p3 p4 p5 p6 ⊢
        norm_num at g1 g2 g3 g4 g5 g6
        linarith) hdiv (abs_nonneg _) (by norm_num)
  refine hs.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

theorem z6_root {e : ℝ} (he : e ^ 2 ≤ 1 / 100) (p : ℝ) :
    0.994 ≤ √(1 - (e * sin p) ^ 2) ∧ √(1 - (e * sin p) ^ 2) ≤ 1 ∧ √(1 - (e * sin p) ^ 2) ^ 2 = 1 - (e * sin p) ^ 2 ∧
      0.99 ≤ 1 - (e * sin p) ^ 2 := by
  have h : (e * sin p) ^ 2 ≤ 1 / 100 := by
    rw [mul_pow]; nlinarith [sin_sq_le_one p, sq_nonneg (sin p), sq_nonneg e]
  refine ⟨le_sqrt_of_sq_le (by norm_num; linarith), ?_, sq_sqrt (by linarith), by linarith⟩
  rw [sqrt_le_left zero_le_one]; nlinarith [sq_nonneg (e * sin p)]

theorem z6_root_lipschitz {e : ℝ} (he : e ^ 2 ≤ 1 / 100) (a b : ℝ) :
    |√(1 - (e * sin a) ^ 2) - √(1 - (e * sin b) ^ 2)| ≤ 0.0051 * |a - b| := by
  obtain ⟨a1, -, a3, -⟩ := z6_root he a
  obtain ⟨b1, -, b3, -⟩ := z6_root he b
  set u := √(1 - (e * sin a) ^ 2)
  set v := √(1 - (e * sin b) ^ 2)
  have key : (u - v) * (u + v) = -(e ^ 2 * (sin (a + b) * sin (a - b))) := by
    rw [sin_add, sin_sub]
    linear_combination a3 - b3 + e ^ 2 * sin a ^ 2 * sin_sq_add_cos_sq b - e ^ 2 * sin b ^ 2 * sin_sq_add_cos_sq a
  have h : |u - v| * (u + v) ≤ 1 / 100 * |a - b| := by
    rw [← abs_of_pos (show 0 < u + v by linarith), ← abs_mul, key, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg e), abs_mul]
    have s1 := abs_sin_le_one (a + b)
    have s2 : |sin (a - b)| ≤ |a - b| := abs_sin_le_abs
    have : |sin (a + b)| * |sin (a - b)| ≤ |a - b| := by nlinarith [abs_nonneg (sin (a - b)), abs_nonneg (sin (a + b))]
    exact mul_le_mul he this (by positivity) (by norm_num)
  nlinarith [abs_nonneg (u - v), abs_nonneg (a - b)]

/-- What the inverse subtracts, `tan p √(1 - e² sin² p)`, between two latitudes. -/
theorem z6_slope {e : ℝ} (he : e ^ 2 ≤ 1 / 100) {p q : ℝ} (hp : 0 < cos p) (hq : 0 < cos q) :
    |tan p * √(1 - (e * sin p) ^ 2) - tan q * √(1 - (e * sin q) ^ 2)| ≤
      (1 / (cos p * cos q) + 0.0051 * |tan q|) * |p - q| := by
  obtain ⟨a1, a2, -⟩ := z6_root he p
  have hl := z6_root_lipschitz he p q
  set u := √(1 - (e * sin p) ^ 2)
  set v := √(1 - (e * sin q) ^ 2)
  have t : tan p - tan q = sin (p - q) / (cos p * cos q) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub]; field_simp
  rw [show tan p * u - tan q * v = (tan p - tan q) * u + tan q * (u - v) by ring, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ u by linarith), t, abs_div, abs_of_pos (mul_pos hp hq), div_eq_mul_inv, one_div,
      mul_comm |sin (p - q)|, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : |sin (p - q)| ≤ |p - q| := abs_sin_le_abs
    nlinarith [abs_nonneg (sin (p - q))]
  · rw [abs_mul]
    calc |tan q| * |u - v| ≤ |tan q| * (0.0051 * |p - q|) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = _ := by ring

/-- One round of the inverse. -/
noncomputable def guamRound (n e s x p : ℝ) : ℝ :=
  Meridian.inverse (Meridian.new n) (s - 1 / 2 * x * x * tan p * √(1 - (e * sin p) ^ 2))

/-- One round brings a latitude closer to the one drawn by the factor `0.52 lam² cos phi / cos p`, up to what the meridian series lose. -/
theorem z6_guam_round {n e lam phi p : ℝ} (hn : |n| ≤ 1 / 500) (he : e ^ 2 ≤ 1 / 100) (hc : 1 / 5 ≤ cos phi) (hp : 0 < cos p) :
    |guamRound n e (Meridian.forward (Meridian.new n) phi + 1 / 2 * lam * lam * cos phi * sin phi * (1 / √(1 - (e * sin phi) ^ 2)))
        (lam * cos phi * (1 / √(1 - (e * sin phi) ^ 2))) p - phi| ≤
      0.52 * lam ^ 2 * (cos phi / cos p) * |p - phi| + 3500 * |n| ^ 7 := by
  have hc0 : 0 < cos phi := by linarith
  obtain ⟨w1, w2, w3, w4⟩ := z6_root he phi
  have hs := z6_slope he hp hc0
  set w := √(1 - (e * sin phi) ^ 2) with hw
  have w0 : 0 < w := by linarith
  have back := Meridian.round_trip (hn.trans (by norm_num)) phi
  have lip := z6_meridian_inverse_lipschitz hn
    (Meridian.forward (Meridian.new n) phi + 1 / 2 * lam * lam * cos phi * sin phi * (1 / w) -
      1 / 2 * (lam * cos phi * (1 / w)) * (lam * cos phi * (1 / w)) * tan p * √(1 - (e * sin p) ^ 2))
    (Meridian.forward (Meridian.new n) phi)
  have ex : Meridian.forward (Meridian.new n) phi + 1 / 2 * lam * lam * cos phi * sin phi * (1 / w) -
      1 / 2 * (lam * cos phi * (1 / w)) * (lam * cos phi * (1 / w)) * tan p * √(1 - (e * sin p) ^ 2) -
        Meridian.forward (Meridian.new n) phi =
      -(lam ^ 2 * cos phi ^ 2 / (2 * w ^ 2) * (tan p * √(1 - (e * sin p) ^ 2) - tan phi * w)) := by
    rw [tan_eq_sin_div_cos phi]; field_simp; ring
  rw [ex, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ lam ^ 2 * cos phi ^ 2 / (2 * w ^ 2) by positivity)] at lip
  have hK : lam ^ 2 * cos phi ^ 2 / (2 * w ^ 2) ≤ lam ^ 2 * cos phi ^ 2 / 1.98 := by
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    rw [w3]; linarith
  have hT : cos phi ^ 2 * (1 / (cos p * cos phi) + 0.0051 * |tan phi|) ≤ 1.0128 * (cos phi / cos p) := by
    have e1 : cos phi ^ 2 * (1 / (cos p * cos phi)) = cos phi / cos p := by field_simp
    have e2 : cos phi ^ 2 * |tan phi| = cos phi * |sin phi| := by
      rw [tan_eq_sin_div_cos, abs_div, abs_of_pos hc0]; field_simp
    have r : 1 / 5 ≤ cos phi / cos p := by
      rw [le_div_iff₀ hp]; nlinarith [cos_le_one p]
    have sc : cos phi * |sin phi| ≤ 1 / 2 := by
      nlinarith [sq_nonneg (cos phi - |sin phi|), sq_abs (sin phi), sin_sq_add_cos_sq phi]
    rw [mul_add, e1, show cos phi ^ 2 * (0.0051 * |tan phi|) = 0.0051 * (cos phi ^ 2 * |tan phi|) by ring, e2]
    nlinarith
  have hA : lam ^ 2 * cos phi ^ 2 / (2 * w ^ 2) * |tan p * √(1 - (e * sin p) ^ 2) - tan phi * w| ≤
      0.5116 * lam ^ 2 * (cos phi / cos p) * |p - phi| := by
    calc _ ≤ lam ^ 2 * cos phi ^ 2 / 1.98 * ((1 / (cos p * cos phi) + 0.0051 * |tan phi|) * |p - phi|) :=
          mul_le_mul hK hs (abs_nonneg _) (by positivity)
      _ = lam ^ 2 / 1.98 * (cos phi ^ 2 * (1 / (cos p * cos phi) + 0.0051 * |tan phi|)) * |p - phi| := by ring
      _ ≤ lam ^ 2 / 1.98 * (1.0128 * (cos phi / cos p)) * |p - phi| := by gcongr
      _ ≤ _ := by
        rw [show lam ^ 2 / 1.98 * (1.0128 * (cos phi / cos p)) * |p - phi| =
          1.0128 / 1.98 * (lam ^ 2 * (cos phi / cos p) * |p - phi|) by ring,
          show 0.5116 * lam ^ 2 * (cos phi / cos p) * |p - phi| = 0.5116 * (lam ^ 2 * (cos phi / cos p) * |p - phi|) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold guamRound
  have z : 0 ≤ lam ^ 2 * (cos phi / cos p) * |p - phi| := by positivity
  refine (abs_sub_le _ (Meridian.inverse (Meridian.new n) (Meridian.forward (Meridian.new n) phi)) _).trans (add_le_add ?_ back)
  refine lip.trans ((mul_le_mul_of_nonneg_left hA (by norm_num)).trans ?_)
  rw [show 1.01 * (0.5116 * lam ^ 2 * (cos phi / cos p) * |p - phi|) = 1.01 * 0.5116 * (lam ^ 2 * (cos phi / cos p) * |p - phi|) by ring,
    show 0.52 * lam ^ 2 * (cos phi / cos p) * |p - phi| = 0.52 * (lam ^ 2 * (cos phi / cos p) * |p - phi|) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) z

theorem z6_cos_near {phi p q : ℝ} (hc : 1 / 5 ≤ cos phi) (h : |p - phi| ≤ q) (hq : q ≤ 0.02601) :
    0.17399 ≤ cos p ∧ cos phi / cos p ≤ 1.1505 := by
  have a := abs_le.mp ((abs_cos_sub_cos_le p phi).trans (h.trans hq))
  have b : 0.17399 ≤ cos p := by linarith [a.1]
  refine ⟨b, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith [a.1]

set_option maxHeartbeats 1000000 in
/-- Three rounds from `p0`, and the longitude read from the last two. -/
theorem z6_guam_three {n e lam phi p0 p1 p2 p3 : ℝ} (hn : |n| ≤ 1 / 500) (he : e ^ 2 ≤ 1 / 100) (hl : |lam| ≤ 1 / 10)
    (hc : 1 / 5 ≤ cos phi) (h0 : 1 / 5 ≤ cos p0) (hd : |p0 - phi| ≤ 1)
    (r : ∀ p, 0 < cos p → ∀ q, (p = p0 ∧ q = p1) ∨ (p = p1 ∧ q = p2) ∨ (p = p2 ∧ q = p3) →
      |q - phi| ≤ 0.52 * lam ^ 2 * (cos phi / cos p) * |p - phi| + 3500 * |n| ^ 7) :
    |p3 - phi| ≤ 0.19 * lam ^ 6 * (cos phi / cos p0) * |p0 - phi| + 3600 * |n| ^ 7 ∧
      |lam * cos phi * (1 / √(1 - (e * sin phi) ^ 2)) * √(1 - (e * sin p2) ^ 2) / cos p3 - lam| ≤
        |lam| * ((0.002 * lam ^ 4 * cos phi + 0.23 * lam ^ 6) / cos p0 * |p0 - phi| + 4200 * |n| ^ 7 / cos phi) := by
  have hc0 : 0 < cos phi := by linarith
  have l2 : lam ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg lam]
  have l0 := sq_nonneg lam
  have n7 : |n| ^ 7 ≤ (1 / 500) ^ 7 := pow_le_pow_left₀ (abs_nonneg n) hn 7
  have n0 : 0 ≤ |n| ^ 7 := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = |n| ^ 7 := ⟨_, rfl⟩
  rw [← hN] at n7 n0 ⊢
  simp only [← hN] at r
  have k0 : 0 ≤ cos phi / cos p0 := by positivity
  have k5 : cos phi / cos p0 ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith [cos_le_one phi]
  obtain ⟨M, hM⟩ : ∃ M, M = cos phi / cos p0 * |p0 - phi| := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have M5 : M ≤ 5 := by rw [hM]; nlinarith [abs_nonneg (p0 - phi)]
  have s1 := r p0 (by linarith) p1 (Or.inl ⟨rfl, rfl⟩)
  rw [mul_assoc, ← hM] at s1
  have b1 : |p1 - phi| ≤ 0.02601 := by
    have : lam ^ 2 * M ≤ 1 / 100 * 5 := mul_le_mul l2 M5 M0 (by norm_num)
    norm_num at n7; linarith
  obtain ⟨c1, q1⟩ := z6_cos_near hc b1 le_rfl
  have st : ∀ E K : ℝ, 0 ≤ E → 0 ≤ K → K ≤ 1.1505 → 0.52 * lam ^ 2 * K * E ≤ 0.6 * lam ^ 2 * E := by
    intro E K hE hK0 hK
    have : 0.52 * K ≤ 0.6 := by linarith
    have z : 0 ≤ lam ^ 2 * E := by positivity
    nlinarith
  have s2 := (r p1 (by linarith) p2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans
    (add_le_add_left (st _ _ (abs_nonneg _) (div_nonneg hc0.le (by linarith)) q1) _)
  have s2' : |p2 - phi| ≤ 0.312 * lam ^ 4 * M + 3522 * N := by
    have : 0.6 * lam ^ 2 * |p1 - phi| ≤ 0.6 * lam ^ 2 * (0.52 * lam ^ 2 * M + 3500 * N) :=
      mul_le_mul_of_nonneg_left s1 (by positivity)
    have : lam ^ 2 * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right l2 n0
    nlinarith
  have l4 : lam ^ 4 ≤ 1 / 10000 := by nlinarith [show lam ^ 4 = lam ^ 2 * lam ^ 2 by ring]
  have b2 : |p2 - phi| ≤ 0.02601 := by
    have : lam ^ 4 * M ≤ 1 / 10000 * 5 := mul_le_mul l4 M5 M0 (by norm_num)
    norm_num at n7; linarith
  obtain ⟨c2, q2⟩ := z6_cos_near hc b2 le_rfl
  have s3 := (r p2 (by linarith) p3 (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans
    (add_le_add_left (st _ _ (abs_nonneg _) (div_nonneg hc0.le (by linarith)) q2) _)
  have s3' : |p3 - phi| ≤ 0.1872 * lam ^ 6 * M + 3522 * N := by
    have : 0.6 * lam ^ 2 * |p2 - phi| ≤ 0.6 * lam ^ 2 * (0.312 * lam ^ 4 * M + 3522 * N) :=
      mul_le_mul_of_nonneg_left s2' (by positivity)
    have : lam ^ 2 * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right l2 n0
    nlinarith
  have l6 : lam ^ 6 ≤ 1 / 1000000 := by nlinarith [show lam ^ 6 = lam ^ 4 * lam ^ 2 by ring, show 0 ≤ lam ^ 4 by positivity]
  have l60 : 0 ≤ lam ^ 6 := by positivity
  have l40 : 0 ≤ lam ^ 4 := by positivity
  have b3 : |p3 - phi| ≤ 0.02601 := by
    have : lam ^ 6 * M ≤ 1 / 1000000 * 5 := mul_le_mul l6 M5 M0 (by norm_num)
    norm_num at n7; linarith
  obtain ⟨c3, q3⟩ := z6_cos_near hc b3 le_rfl
  refine ⟨?_, ?_⟩
  · rw [mul_assoc, ← hM]
    have : 0 ≤ lam ^ 6 * M := by positivity
    linarith
  obtain ⟨w1, w2, -⟩ := z6_root he phi
  have hw := z6_root_lipschitz he p2 phi
  set w := √(1 - (e * sin phi) ^ 2)
  set v := √(1 - (e * sin p2) ^ 2)
  have w0 : 0 < w := by linarith
  have cp : 0 < cos p3 := by linarith
  have ex : lam * cos phi * (1 / w) * v / cos p3 - lam =
      lam * (cos phi / cos p3 * ((v - w) / w) + (cos phi - cos p3) / cos p3) := by field_simp; ring
  rw [ex, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have t1 : |cos phi / cos p3 * ((v - w) / w)| ≤ 0.00592 * |p2 - phi| := by
    rw [abs_mul, abs_of_pos (div_pos hc0 cp), abs_div, abs_of_pos w0]
    have : |v - w| / w ≤ 0.00514 * |p2 - phi| := by
      rw [div_le_iff₀ w0]; nlinarith [abs_nonneg (p2 - phi)]
    calc _ ≤ 1.1505 * (0.00514 * |p2 - phi|) := mul_le_mul q3 this (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith [abs_nonneg (p2 - phi)]
  have t2 : |(cos phi - cos p3) / cos p3| ≤ 1.1505 * |p3 - phi| / cos phi := by
    rw [abs_div, abs_of_pos cp, abs_sub_comm, div_le_div_iff₀ cp hc0]
    have a := abs_cos_sub_cos_le p3 phi
    have b : cos phi ≤ 1.1505 * cos p3 := by rwa [div_le_iff₀ cp] at q3
    calc _ ≤ |p3 - phi| * (1.1505 * cos p3) := mul_le_mul a b hc0.le (abs_nonneg _)
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have e3 : 1.1505 * |p3 - phi| / cos phi ≤ 1.1505 * (0.1872 * lam ^ 6 * M + 3522 * N) / cos phi := by gcongr
  have e4 : M / cos phi = |p0 - phi| / cos p0 := by rw [hM]; field_simp
  have e5 : 1.1505 * (0.1872 * lam ^ 6 * M + 3522 * N) / cos phi =
      1.1505 * 0.1872 * lam ^ 6 * (|p0 - phi| / cos p0) + 1.1505 * 3522 * (N / cos phi) := by rw [← e4]; ring
  have e6 : (0.002 * lam ^ 4 * cos phi + 0.23 * lam ^ 6) / cos p0 * |p0 - phi| + 4200 * N / cos phi =
      0.002 * (lam ^ 4 * M) + 0.23 * (lam ^ 6 * (|p0 - phi| / cos p0)) + 4200 * (N / cos phi) := by rw [hM]; ring
  rw [e6]
  rw [e5] at e3
  have z1 : 0 ≤ lam ^ 6 * (|p0 - phi| / cos p0) := by
    have : 0 ≤ cos p0 := by linarith
    positivity
  have z2 : 0 ≤ lam ^ 4 * M := by positivity
  have z3 : N ≤ N / cos phi := by rw [le_div_iff₀ hc0]; nlinarith [cos_le_one phi]
  nlinarith

/-- **`+guam`, the kernel.** Third flattening up to `1/500`, `e² ≤ 1/100`, both latitudes of cosine at least `1/5`, the longitude within `0.1`
rad of the central meridian and the latitude within 1 rad of `lat_0`. The inverse answers for the point drawn, with a latitude within
`0.19 lam⁶ (cos phi / cos phi0) |phi0 - phi| + 3600 |n|⁷` rad of the one received, and a longitude within
`|lam| ((0.002 lam⁴ cos phi + 0.23 lam⁶) / cos phi0 * |phi0 - phi| + 4200 |n|⁷ / cos phi)`. -/
theorem Aeqd.z6_guam_back (o : Aeqd ℝ) (n : ℝ) (hg : o.geodesic = none) (hgu : o.guam = true) (hm : o.meridian = some (Meridian.new n))
    (hes : o.es = o.e ^ 2) (hn : |n| ≤ 1 / 500) (he : o.e ^ 2 ≤ 1 / 100) (lam phi x y : ℝ) (hl : |lam| ≤ 1 / 10)
    (hc : 1 / 5 ≤ cos phi) (h0 : 1 / 5 ≤ cos o.phi0) (hd : |o.phi0 - phi| ≤ 1) (ok : Aeqd.forward o lam phi = .ok (x, y)) :
    ∃ lam' phi', Aeqd.inverse o x y = .ok (lam', phi') ∧
      |phi' - phi| ≤ 0.19 * lam ^ 6 * (cos phi / cos o.phi0) * |o.phi0 - phi| + 3600 * |n| ^ 7 ∧
      |lam' - lam| ≤ |lam| * ((0.002 * lam ^ 4 * cos phi + 0.23 * lam ^ 6) / cos o.phi0 * |o.phi0 - phi| + 4200 * |n| ^ 7 / cos phi) := by
  unfold Aeqd.forward at ok
  simp only [hg, hgu, hm, ite_true, Option.getD_some] at ok
  num_at ok
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  simp only [Except.ok.injEq, Prod.mk.injEq, half, hes] at ok
  obtain ⟨hx, hy⟩ := ok
  have q : 1 - o.e ^ 2 * sin phi * sin phi = 1 - (o.e * sin phi) ^ 2 := by ring
  rw [q] at hx hy
  obtain ⟨s, hs⟩ : ∃ s, s = Meridian.forward (Meridian.new n) phi +
    1 / 2 * lam * lam * cos phi * sin phi * (1 / √(1 - (o.e * sin phi) ^ 2)) := ⟨_, rfl⟩
  have sy : o.m1 + y = s := by rw [hs, ← hy]; ring
  have key := z6_guam_three (p0 := o.phi0) (p1 := guamRound n o.e s x o.phi0) (p2 := guamRound n o.e s x (guamRound n o.e s x o.phi0))
    (p3 := guamRound n o.e s x (guamRound n o.e s x (guamRound n o.e s x o.phi0))) hn he hl hc h0 hd (by
      intro p hp q h
      have t := z6_guam_round (lam := lam) hn he hc hp
      rw [← hs, hx] at t
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact t)
  rw [hx] at key
  refine ⟨_, _, ?_, key.1, key.2⟩
  have hr : (Rs.rangeI 0 3).toList = [0, 1, 2] := by simp [Rs.rangeI, List.range_succ]
  unfold Aeqd.inverse
  simp only [hg, hgu, hm, ite_true, Option.getD_some, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure,
    Except.pure]
  num_goal
  simp only [sy, half]
  unfold guamRound
  congr 2 <;> simp only [sq]

/-- The same in plain numbers: for a `lat_0` within 1 rad of the equator, a point within `0.02` rad (1.14 degrees) of the origin in longitude
and in latitude comes back within `4e-13` rad in both, under 3 micrometres on the Earth. Guam (`lat_0` at 13.47 degrees) is in this case. -/
theorem Aeqd.z6_guam_island (o : Aeqd ℝ) (n : ℝ) (hg : o.geodesic = none) (hgu : o.guam = true)
    (hm : o.meridian = some (Meridian.new n)) (hes : o.es = o.e ^ 2) (hn : |n| ≤ 1 / 500) (he : o.e ^ 2 ≤ 1 / 100) (lam phi x y : ℝ)
    (h0 : |o.phi0| ≤ 1) (hl : |lam| ≤ 0.02) (hd : |phi - o.phi0| ≤ 0.02) (ok : Aeqd.forward o lam phi = .ok (x, y)) :
    ∃ lam' phi', Aeqd.inverse o x y = .ok (lam', phi') ∧ |phi' - phi| ≤ 4e-13 ∧ |lam' - lam| ≤ 4e-13 := by
  have c0 : 0.539 ≤ cos o.phi0 := by
    have h := sin_gt_sub_cube (x := π / 2 - 1) (by linarith [pi_gt_three])
    rw [sin_pi_div_two_sub] at h
    have h5 : (π / 2 - 1) ^ 3 ≤ 0.571 ^ 3 := pow_le_pow_left₀ (by linarith [pi_gt_three]) (by linarith [pi_lt_d4]) 3
    have h6 := pi_gt_d4
    have : cos 1 ≤ cos o.phi0 := by
      rw [← cos_abs o.phi0]; exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three]) h0
    norm_num at h5 h6 ⊢
    linarith
  have cc := abs_le.mp ((abs_cos_sub_cos_le phi o.phi0).trans hd)
  obtain ⟨lam', phi', hI, e1, e2⟩ := Aeqd.z6_guam_back o n hg hgu hm hes hn he lam phi x y (hl.trans (by norm_num)) (by linarith [cc.1])
    (by linarith) (by rw [abs_sub_comm]; linarith) ok
  rw [abs_sub_comm o.phi0] at e1 e2
  have cp : 0.519 ≤ cos phi := by linarith [cc.1]
  have c00 : 0 < cos o.phi0 := by linarith
  have k : cos phi / cos o.phi0 ≤ 1.04 := by rw [div_le_iff₀ c00]; linarith [cc.2]
  have l2 : lam ^ 2 ≤ 0.02 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  have l4 : lam ^ 4 ≤ 0.02 ^ 4 := by rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring]; exact (pow_le_pow_left₀ (sq_nonneg _) l2 2).trans_eq (by norm_num)
  have l6 : lam ^ 6 ≤ 0.02 ^ 6 := by rw [show lam ^ 6 = (lam ^ 2) ^ 3 by ring]; exact (pow_le_pow_left₀ (sq_nonneg _) l2 3).trans_eq (by norm_num)
  have n7 : |n| ^ 7 ≤ (1 / 500) ^ 7 := pow_le_pow_left₀ (abs_nonneg n) hn 7
  refine ⟨lam', phi', hI, e1.trans ?_, e2.trans ?_⟩
  · exact le_trans (b := 0.19 * 0.02 ^ 6 * 1.04 * 0.02 + 3600 * (1 / 500) ^ 7) (by gcongr) (by norm_num)
  · exact le_trans (b := 0.02 * ((0.002 * 0.02 ^ 4 * 1 + 0.23 * 0.02 ^ 6) / 0.539 * 0.02 + 4200 * (1 / 500) ^ 7 / 0.519))
      (by gcongr; exact cos_le_one _) (by norm_num)

/-- What `build` stores for `+guam` on an ellipsoid. -/
theorem z6_build_guam (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (hg : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok true) (hes : frame.earth.es ≠ 0) :
    ∃ o : Aeqd ℝ, build "aeqd" params frame = .ok (some (Gen.engine.classic_step frame (Aeqd.toKernel o))) ∧ o.geodesic = none ∧
      o.guam = true ∧ o.meridian = some (Meridian.new frame.earth.n') ∧ o.es = frame.earth.es ∧ o.e = frame.earth.e ∧
      o.phi0 = frame.phi0 := by
  have z : ¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) frame.earth) (0.0 : ℝ) := by
    rw [num_eq]; show ¬ frame.earth.es = 0.0
    rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, hg, bind, Except.bind, pure, Except.pure, z, not_false_eq_true, decide_true,
    Bool.and_self, and_false, false_and]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A latitude up to `1.36` rad (77.9 degrees) has a cosine of at least `1/5`. -/
theorem z6_cos_fifth {p : ℝ} (h : |p| ≤ 1.36) : 1 / 5 ≤ cos p := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have h3 := sin_gt_sub_cube (x := π / 2 - 1.36) (by linarith)
  have h4 : cos 1.36 ≤ cos p := by
    rw [← cos_abs p]; exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
  rw [sin_pi_div_two_sub] at h3
  have h5 : (π / 2 - 1.36) ^ 3 ≤ 0.211 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  norm_num at h3 h4 h5 ⊢
  linarith

/-- The squared eccentricity of an ellipsoid of third flattening up to `1/500`. -/
theorem z6_es_small {b : Gen.ellipsoid.Ellipsoid ℝ} (v : b.Valid) (hn : |b.n'| ≤ 1 / 500) : b.e ^ 2 ≤ 1 / 100 := by
  have h : b.f / (2 - b.f) ≤ 1 / 500 := by rw [← v.n]; exact (le_abs_self _).trans hn
  have f0 := v.f0
  have f1 := v.f1
  rw [div_le_iff₀ (by linarith)] at h
  rw [← v.es, v.es_f]
  nlinarith

end ProjModel.Gen.projections.aeqd

namespace ProjModel.Gen.projections

open Real LemmasB LotC

/-- **`+proj=aeqd +guam` from its parameters**, on an ellipsoid of third flattening up to `1/500`, any `+lon_0`, `+pm`, `+lon_wrap`, with or
without `+over`, no `+geoc`. `lat_0` and the latitude are within `1.36` rad (77.9 degrees) of the equator and within 1 rad of each other, the
longitude within `0.1` rad of the central meridian. The height and the time come back exactly; the latitude within
`0.19 lam⁶ (cos phi / cos lat_0) |lat_0 - phi| + 3600 |n|⁷` rad; the longitude, up to `k` whole turns, within
`|lam| ((0.002 lam⁴ cos phi + 0.23 lam⁶) / cos lat_0 * |lat_0 - phi| + 4200 |n|⁷ / cos phi)`, where `lam` is the longitude from the central
meridian. With `+over`, `k = 0`; without it, what comes back is in the turn around 0. -/
theorem z6_aeqd_guam (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok true)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (hn : |f.earth.n'| ≤ 1 / 500) (hg : f.geoc = false)
    (h0 : |f.phi0| ≤ 1.36) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ 1.36) (hd : |f.phi0 - c.y| ≤ 1) (hl : |z3_lam f c.x| ≤ 1 / 10)
    (ok : st.forward c = .ok d) :
    ∃ (x' phi' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := phi' } ∧
      |phi' - c.y| ≤ 0.19 * z3_lam f c.x ^ 6 * (cos c.y / cos f.phi0) * |f.phi0 - c.y| + 3600 * |f.earth.n'| ^ 7 ∧
      |x' - (c.x + 2 * π * k)| ≤ |z3_lam f c.x| * ((0.002 * z3_lam f c.x ^ 4 * cos c.y + 0.23 * z3_lam f c.x ^ 6) / cos f.phi0 *
        |f.phi0 - c.y| + 4200 * |f.earth.n'| ^ 7 / cos c.y) ∧
      (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨o, hbo, o1, o2, o3, o4, o5, o6⟩ := aeqd.z6_build_guam params f hgu hes
  rw [hbo] at hb
  cases hb
  have hy' : |c.y| ≤ π / 2 := hy.trans (by linarith [pi_gt_three])
  have dr := z4_drawn f ha hu hr hg _ c d hy' ok
  obtain ⟨lam', phi', hI, e1, e2⟩ := aeqd.Aeqd.z6_guam_back o f.earth.n' o1 o2 o3 (by rw [o4, o5]; exact v.es) hn
    (by rw [o5]; exact aeqd.z6_es_small v hn) _ _ _ _ hl (aeqd.z6_cos_fifth hy) (by rw [o6]; exact aeqd.z6_cos_fifth h0) (by rw [o6]; exact hd) dr
  obtain ⟨x', k, inv, hx, k1, k2⟩ := z6_back f ha hu hv hr hg _ c d hy' ok lam' phi' (fun x y hF => by
    rw [dr] at hF
    simp only [Except.ok.injEq, Prod.mk.injEq] at hF
    rw [← hF.1, ← hF.2]; exact hI)
  rw [o6] at e1 e2
  exact ⟨x', phi', k, inv, e1, by rw [hx]; exact e2, k1, k2⟩

/-- **`+proj=aeqd +guam` around its origin, in plain numbers**: `lat_0` within 1 rad of the equator, the point within `0.02` rad (1.14 degrees)
of the origin in longitude and in latitude. Both angles come back within `4e-13` rad, under 3 micrometres on the Earth, the longitude up to `k`
whole turns. Guam (`+lat_0=13.47`) is in this case. -/
theorem z6_aeqd_guam_island (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok true)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (hn : |f.earth.n'| ≤ 1 / 500) (hg : f.geoc = false)
    (h0 : |f.phi0| ≤ 1) (c d : Gen.engine.Coord ℝ) (hd : |c.y - f.phi0| ≤ 0.02) (hl : |z3_lam f c.x| ≤ 0.02)
    (ok : st.forward c = .ok d) :
    ∃ (x' phi' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := phi' } ∧ |x' - (c.x + 2 * π * k)| ≤ 4e-13 ∧
      |phi' - c.y| ≤ 4e-13 ∧ (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨o, hbo, o1, o2, o3, o4, o5, o6⟩ := aeqd.z6_build_guam params f hgu hes
  rw [hbo] at hb
  cases hb
  have hy' : |c.y| ≤ π / 2 := by
    have := abs_sub_abs_le_abs_sub c.y f.phi0
    linarith [pi_gt_three]
  have dr := z4_drawn f ha hu hr hg _ c d hy' ok
  obtain ⟨lam', phi', hI, e1, e2⟩ := aeqd.Aeqd.z6_guam_island o f.earth.n' o1 o2 o3 (by rw [o4, o5]; exact v.es) hn
    (by rw [o5]; exact aeqd.z6_es_small v hn) _ _ _ _ (by rw [o6]; exact h0) hl (by rw [o6]; exact hd) dr
  obtain ⟨x', k, inv, hx, k1, k2⟩ := z6_back f ha hu hv hr hg _ c d hy' ok lam' phi' (fun x y hF => by
    rw [dr] at hF
    simp only [Except.ok.injEq, Prod.mk.injEq] at hF
    rw [← hF.1, ← hF.2]; exact hI)
  exact ⟨x', phi', k, inv, by rw [hx]; exact e2, e1, k1, k2⟩

end ProjModel.Gen.projections
