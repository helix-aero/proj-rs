import ProjProofs.LemmasB
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.projections.cass.s00
import ProjModel.Gen.projections.aeqd.s01

/-! # `webmerc`: a constant course is a straight line; `cass`, `aeqd +guam`: true around the central meridian -/

namespace ProjModel.X3Rhumb

noncomputable section

open Real LemmasB ProjModel.Gen.projections

theorem x3_h_mercator {phi : ℝ} (h1 : -(π / 2) < phi) (h2 : phi < π / 2) :
    HasDerivAt (fun p => arsinh (tan p)) (1 / cos phi) phi := by
  have hc : 0 < cos phi := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have h := (hasDerivAt_tan hc.ne').arsinh
  refine h.congr_deriv ?_
  have e : √(1 + tan phi ^ 2) = 1 / cos phi := by
    rw [show 1 + tan phi ^ 2 = (1 / cos phi) ^ 2 by
      rw [tan_eq_sin_div_cos]; field_simp; linear_combination sin_sq_add_cos_sq phi, sqrt_sq (by positivity)]
  rw [e, smul_eq_mul]
  field_simp

/-- `webmerc`: a ship that keeps the course `A` on the sphere, clockwise from the north, from any place and for the way
`L`, is drawn on a straight line that leaves the image of the start in the true direction `A`; `way` is the length drawn,
never less than `L`. The latitudes on the way are inside `±90` degrees. -/
theorem x3_webmerc_rhumb (o : Gen.engine.datum_ops.WebMerc) (A phi0 : ℝ) (lam : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (inside : ∀ s ∈ Set.Icc 0 L, -(π / 2) < phi0 + s * cos A ∧ phi0 + s * cos A < π / 2)
    (sail : ∀ s ∈ Set.Icc 0 L, HasDerivAt lam (sin A / cos (phi0 + s * cos A)) s) :
    ∃ x0 y0 way : ℝ, o.forward (lam 0) phi0 = .ok (x0, y0) ∧ L ≤ way ∧
      o.forward (lam L) (phi0 + L * cos A) = .ok (x0 + way * sin A, y0 + way * cos A) := by
  have fwd : ∀ l p : ℝ, o.forward l p = .ok (l, arsinh (tan p)) := by
    intro l p
    unfold Gen.engine.datum_ops.WebMerc.forward
    num_goal
  have zero : ∀ g : ℝ → ℝ, (∀ s ∈ Set.Icc 0 L, HasDerivAt g 0 s) → g L = g 0 := by
    intro g hg
    have := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs => (hg s hs).hasDerivWithinAt) (fun s _ => by simp) (Set.left_mem_Icc.mpr hL) (Set.right_mem_Icc.mpr hL)
    rw [zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have cpos : ∀ s ∈ Set.Icc 0 L, 0 < cos (phi0 + s * cos A) := fun s hs => cos_pos_of_mem_Ioo (inside s hs)
  have line : ∀ s : ℝ, HasDerivAt (fun s => phi0 + s * cos A) (cos A) s := by
    intro s; simpa using ((hasDerivAt_id s).mul_const (cos A)).const_add phi0
  have dy : ∀ s ∈ Set.Icc 0 L, HasDerivAt (fun s => arsinh (tan (phi0 + s * cos A)))
      (1 / cos (phi0 + s * cos A) * cos A) s := fun s hs =>
    HasDerivAt.comp (h₂ := fun p => arsinh (tan p)) s (x3_h_mercator (inside s hs).1 (inside s hs).2) (line s)
  set T : ℝ → ℝ := fun s => (lam s - lam 0) * sin A + (arsinh (tan (phi0 + s * cos A)) - arsinh (tan phi0)) * cos A with hT
  have one := sin_sq_add_cos_sq A
  have dT : ∀ s ∈ Set.Icc 0 L, HasDerivAt T (1 / cos (phi0 + s * cos A)) s := by
    intro s hs
    refine ((((sail s hs).sub_const (lam 0)).mul_const (sin A)).add
      (((dy s hs).sub_const (arsinh (tan phi0))).mul_const (cos A))).congr_deriv ?_
    have := cpos s hs
    field_simp
    linear_combination one
  have T0 : T 0 = 0 := by simp [hT]
  refine ⟨lam 0, arsinh (tan phi0), T L, fwd _ _, ?_, ?_⟩
  · have mono : MonotoneOn (fun s => T s - s) (Set.Icc 0 L) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L) (f' := fun s => 1 / cos (phi0 + s * cos A) - 1)
      · intro s hs; exact ((dT s hs).sub (hasDerivAt_id s)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact ((dT s ⟨hs.1.le, hs.2.le⟩).sub (hasDerivAt_id s)).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have := cpos s ⟨hs.1.le, hs.2.le⟩
        rw [sub_nonneg, le_div_iff₀ this, one_mul]
        exact cos_le_one _
    have := mono (Set.left_mem_Icc.mpr hL) (Set.right_mem_Icc.mpr hL) hL
    simp only [T0] at this
    linarith
  · rw [fwd]
    have ex := zero (fun s => lam s - lam 0 - T s * sin A) (fun s hs => by
      refine (((sail s hs).sub_const (lam 0)).sub ((dT s hs).mul_const (sin A))).congr_deriv ?_
      ring)
    have ey := zero (fun s => arsinh (tan (phi0 + s * cos A)) - arsinh (tan phi0) - T s * cos A) (fun s hs => by
      refine (((dy s hs).sub_const (arsinh (tan phi0))).sub ((dT s hs).mul_const (cos A))).congr_deriv ?_
      ring)
    simp only [T0, zero_mul, add_zero, sub_self] at ex ey
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor <;> linarith

theorem x3_h_angle {x y S C k : ℝ} (hy : x ≤ y) (one : S ^ 2 + C ^ 2 = 1) (hk : 0 ≤ k)
    (h : y - x ≤ k * (y + x)) : |x * S * C - y * C * S| ≤ k * √((x * S) ^ 2 + (y * C) ^ 2) := by
  have e1 : (x + y) ^ 2 * (S * C) ^ 2 ≤ (x * S) ^ 2 + (y * C) ^ 2 := by
    have : (x * S) ^ 2 + (y * C) ^ 2 - (x + y) ^ 2 * (S * C) ^ 2 = (x * S ^ 2 - y * C ^ 2) ^ 2 := by
      linear_combination (-(x * S) ^ 2 - (y * C) ^ 2) * one
    linarith [sq_nonneg (x * S ^ 2 - y * C ^ 2)]
  rw [show x * S * C - y * C * S = -((y - x) * (S * C)) by ring, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y - x)]
  have e2 : (x + y) * |S * C| ≤ √((x * S) ^ 2 + (y * C) ^ 2) := by
    apply le_sqrt_of_sq_le
    rwa [mul_pow, sq_abs]
  calc (y - x) * |S * C| ≤ k * (y + x) * |S * C| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = k * ((x + y) * |S * C|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 hk

/-- `webmerc` against the ellipsoid that it leaves out, `0 ≤ es < 1`, half-axis `1`: one who goes at the speed 1 in the
true azimuth `A`, from any place, is drawn at a speed between `√(1 - es sin²) / cos` and `√(1 - es sin²)³ / ((1 - es) cos)`,
in a direction that is wrong by an angle of sine `es / (2 - es)` at most: `0.19` degree on WGS 84, nothing on a sphere. -/
theorem x3_webmerc_on_the_ellipsoid (o : Gen.engine.datum_ops.WebMerc) (es A : ℝ) (h0 : 0 ≤ es) (h1 : es < 1)
    (lam phi : ℝ → ℝ) (hp : -(π / 2) < phi 0 ∧ phi 0 < π / 2)
    (north : HasDerivAt phi (cos A / ((1 - es) / √(1 - es * sin (phi 0) ^ 2) ^ 3)) 0)
    (east : HasDerivAt lam (sin A / (cos (phi 0) / √(1 - es * sin (phi 0) ^ 2))) 0) :
    ∃ (X : ℝ → ℝ × ℝ) (v : ℝ × ℝ), (∀ t, o.forward (lam t) (phi t) = .ok (X t)) ∧ HasDerivAt X v 0 ∧
      √(1 - es * sin (phi 0) ^ 2) / cos (phi 0) ≤ √(v.1 ^ 2 + v.2 ^ 2) ∧
      √(v.1 ^ 2 + v.2 ^ 2) ≤ √(1 - es * sin (phi 0) ^ 2) ^ 3 / ((1 - es) * cos (phi 0)) ∧
      |v.1 * cos A - v.2 * sin A| ≤ es / (2 - es) * √(v.1 ^ 2 + v.2 ^ 2) := by
  have hc : 0 < cos (phi 0) := cos_pos_of_mem_Ioo hp
  have hE : 0 < 1 - es := by linarith
  have hs := sin_sq_le_one (phi 0)
  have hwp : 0 < 1 - es * sin (phi 0) ^ 2 := by nlinarith [sq_nonneg (sin (phi 0))]
  have dy := HasDerivAt.comp (h₂ := fun p => arsinh (tan p)) 0 (x3_h_mercator hp.1 hp.2) north
  refine ⟨fun t => (lam t, arsinh (tan (phi t))), _, fun t => ?_, east.prodMk dy, ?_⟩
  · unfold Gen.engine.datum_ops.WebMerc.forward
    num_goal
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - es * sin (phi 0) ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr hwp
  have w2 : w ^ 2 = 1 - es * sin (phi 0) ^ 2 := by rw [hw]; exact sq_sqrt hwp.le
  rw [← hw]
  simp only
  obtain ⟨x, hx⟩ : ∃ x, x = w / cos (phi 0) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = w ^ 3 / ((1 - es) * cos (phi 0)) := ⟨_, rfl⟩
  have ex : sin A / (cos (phi 0) / w) = x * sin A := by rw [hx]; field_simp
  have ey : 1 / cos (phi 0) * (cos A / ((1 - es) / w ^ 3)) = y * cos A := by rw [hy]; field_simp
  rw [ex, ey, ← hx, ← hy]
  have x0 : 0 < x := by rw [hx]; positivity
  have yx : y = x * (w ^ 2 / (1 - es)) := by rw [hy, hx]; field_simp
  have q1 : 1 ≤ w ^ 2 / (1 - es) := by rw [le_div_iff₀ hE, w2]; nlinarith
  have q2 : w ^ 2 / (1 - es) ≤ 1 / (1 - es) := by
    apply div_le_div_of_nonneg_right _ hE.le
    rw [w2]; linarith [mul_nonneg h0 (sq_nonneg (sin (phi 0)))]
  have xy : x ≤ y := by rw [yx]; exact le_mul_of_one_le_right x0.le q1
  have one := sin_sq_add_cos_sq A
  have xy2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ x0.le xy 2
  refine ⟨?_, ?_, x3_h_angle xy one (div_nonneg h0 (by linarith)) ?_⟩
  · apply le_sqrt_of_sq_le
    calc x ^ 2 = x ^ 2 * sin A ^ 2 + x ^ 2 * cos A ^ 2 := by linear_combination -(x ^ 2) * one
      _ ≤ _ := by rw [mul_pow, mul_pow]; linarith [mul_le_mul_of_nonneg_right xy2 (sq_nonneg (cos A))]
  · rw [sqrt_le_left (by linarith)]
    calc _ ≤ y ^ 2 * sin A ^ 2 + y ^ 2 * cos A ^ 2 := by
          rw [mul_pow, mul_pow]; linarith [mul_le_mul_of_nonneg_right xy2 (sq_nonneg (sin A))]
      _ = y ^ 2 := by linear_combination y ^ 2 * one
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), yx]
    generalize w ^ 2 / (1 - es) = q at *
    have q3 : q * (1 - es) ≤ 1 := by rwa [le_div_iff₀ hE] at q2
    have : (x * q - x) * (2 - es) - es * (x * q + x) = 2 * x * (q * (1 - es) - 1) := by ring
    have := mul_nonneg x0.le (by linarith : 0 ≤ 1 - q * (1 - es))
    linarith

/-- The radius of the parallel of latitude `phi`, on the ellipsoid of half-axis `1`. -/
def parallelRadius (es phi : ℝ) : ℝ := cos phi / √(1 - es * sin phi ^ 2)

theorem x3_h_flat2 (m p q : ℝ) : HasDerivAt (fun l : ℝ => m + l ^ 2 * (p + q * l ^ 2)) 0 0 := by
  have s := (hasDerivAt_id (0 : ℝ)).pow 2
  exact ((s.mul ((s.const_mul q).const_add p)).const_add m).congr_deriv (by simp)

theorem x3_h_flat1 (k u v : ℝ) : HasDerivAt (fun l : ℝ => k * l * (1 - l ^ 2 * (u + v * l ^ 2))) k 0 := by
  have i := hasDerivAt_id (0 : ℝ)
  have s := i.pow 2
  exact ((i.const_mul k).mul ((s.mul ((s.const_mul v).const_add u)).const_sub 1)).congr_deriv (by simp)

theorem x3_h_flat (k u v m p q : ℝ) :
    HasDerivAt (fun l : ℝ => (k * l * (1 - l ^ 2 * (u + v * l ^ 2)), m + l ^ 2 * (p + q * l ^ 2))) (k, 0) 0 := by
  exact (x3_h_flat1 k u v).prodMk (x3_h_flat2 m p q)

/-- `cass` on the ellipsoid, with or without `+hyperbolic`, any latitude: across the central meridian the map is true. A
place that leaves this meridian along its parallel starts on the map due east, at its true speed. -/
theorem x3_cass_across_meridian (o : cass.Cass ℝ) (phi : ℝ) :
    HasDerivAt (fun lam => o.forward_ellipsoid lam phi) (parallelRadius o.es phi, 0) 0 := by
  have hr : √(1 / (1 - o.es * sin phi * sin phi)) * cos phi = parallelRadius o.es phi := by
    rw [show o.es * sin phi * sin phi = o.es * sin phi ^ 2 by ring, sqrt_div zero_le_one, sqrt_one, parallelRadius]
    ring
  unfold cass.Cass.forward_ellipsoid
  simp only [Id.run]
  num_goal
  generalize √(1 / (1 - o.es * sin phi * sin phi)) = nu at *
  generalize 1 / (1 - o.es * sin phi * sin phi) = nu2
  generalize o.es * cos phi * cos phi / (1 - o.es) = c
  generalize Gen.projmath.Meridian.forward (o.meridian.getD default) phi - o.m0 = m
  generalize tan phi = t
  generalize (cass.C1 : ℝ) = c1
  generalize (cass.C2 : ℝ) = c2
  generalize (cass.C3 : ℝ) = c3
  have flat := x3_h_flat (nu * cos phi) (cos phi ^ 2 * (t * t) * c1) (cos phi ^ 2 * (t * t) * (8 - t * t + 8 * c) *
    cos phi ^ 2 * c2) m (nu * t * cos phi ^ 2 * (1 / 2)) (nu * t * cos phi ^ 2 * (5 - t * t + 6 * c) * cos phi ^ 2 * c3)
  rw [hr] at flat
  by_cases hh : o.hyperbolic = true
  · simp only [hh, ite_true]
    generalize 6.0 * (nu2 * (1 - o.es) * nu) * nu = K
    have f1 := x3_h_flat1 (parallelRadius o.es phi) (cos phi ^ 2 * (t * t) * c1) (cos phi ^ 2 * (t * t) *
      (8 - t * t + 8 * c) * cos phi ^ 2 * c2)
    have f2 := x3_h_flat2 m (nu * t * cos phi ^ 2 * (1 / 2)) (nu * t * cos phi ^ 2 * (5 - t * t + 6 * c) * cos phi ^ 2 * c3)
    have f3 := f2.sub (((f2.mul f2).mul f2).div_const K)
    refine (f1.prodMk (f3.congr_deriv (by simp))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun l => ?_)
    simp only [Prod.mk.injEq, Pi.sub_apply, Pi.mul_apply]
    constructor
    · rw [← hr]; norm_num; ring
    · norm_num; ring
  · simp only [hh, Bool.false_eq_true, ite_false]
    refine flat.congr_of_eventuallyEq (Filter.Eventually.of_forall fun l => ?_)
    simp only [Prod.mk.injEq]
    constructor
    · rw [← hr]; norm_num; ring
    · norm_num; ring

/-- `aeqd +guam`, any latitude: the same. -/
theorem x3_guam_across_meridian (o : aeqd.Aeqd ℝ) (hg : o.geodesic = none) (hs : o.guam = true) (phi : ℝ) :
    ∃ X : ℝ → ℝ × ℝ, (∀ lam, o.forward lam phi = .ok (X lam)) ∧ HasDerivAt X (parallelRadius o.es phi, 0) 0 := by
  have flat := x3_h_flat (parallelRadius o.es phi) 0 0 ((o.meridian.getD default).forward phi - o.m1)
    (1 / 2 * sin phi * parallelRadius o.es phi) 0
  refine ⟨_, fun lam => ?_, flat⟩
  unfold aeqd.Aeqd.forward
  simp only [hg, hs]
  num_goal
  rw [show o.es * sin phi * sin phi = o.es * sin phi ^ 2 by ring, parallelRadius]
  congr 2 <;> ring

end

end ProjModel.X3Rhumb
