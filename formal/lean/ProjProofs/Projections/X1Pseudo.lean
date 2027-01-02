import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.simple.s01
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.sphere_ops.s01
import ProjModel.Gen.projections.more.s01
import ProjModel.Gen.projections.more.s02

/-! # Pseudocylindrical maps: every region of the sphere keeps its area

`Keeps f D c`: on `D` (longitude, latitude) the map `f` answers, puts no two points at the same place, and the
image of every measurable region has `c` times the area of the region on the sphere of radius 1. `Nearly f D d`: the
two areas differ by `d` times the extent of the region in longitude and latitude at most. -/

namespace ProjModel.X1Pseudo

open Real MeasureTheory Set ProjModel.LotA

/-- The area on the unit sphere of a region given in longitude and latitude. -/
noncomputable def sphereArea (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (cos p.2)

/-- `f` answers on `D`, is injective there and multiplies the area of every region by `c`. -/
def Keeps {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ D, f p.1 p.2 = .ok (F p)) ∧ InjOn F D ∧
    ∀ S ⊆ D, MeasurableSet S → volume (F '' S) = ENNReal.ofReal c * sphereArea S

/-- `f` answers on `D`, is injective there and changes the area of a region by `d` times its extent at most. -/
def Nearly {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (d : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ D, f p.1 p.2 = .ok (F p)) ∧ InjOn F D ∧
    ∀ S ⊆ D, MeasurableSet S → volume (F '' S) ≤ sphereArea S + ENNReal.ofReal d * volume S ∧
      sphereArea S ≤ volume (F '' S) + ENNReal.ofReal d * volume S

/-- Every point strictly between the poles. -/
def openGlobe : Set (ℝ × ℝ) := {p | |p.2| < π / 2}

theorem x1_det (a b c d : ℝ) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = a * d - b * c := by
  rw [← Matrix.toLin_finTwoProd_toContinuousLinearMap, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

/-- The change of variables: the area of an image is the integral of the Jacobian determinant. -/
theorem x1_image {D : Set (ℝ × ℝ)} (F : ℝ × ℝ → ℝ × ℝ) (xl xp yl yp J : ℝ × ℝ → ℝ) (inj : InjOn F D)
    (hF : ∀ p ∈ D, HasFDerivAt F
      ((xl p • ContinuousLinearMap.fst ℝ ℝ ℝ + xp p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl p • ContinuousLinearMap.fst ℝ ℝ ℝ + yp p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p)
    (hJ : ∀ p ∈ D, |xl p * yp p - xp p * yl p| = J p) {S : Set (ℝ × ℝ)} (hS : S ⊆ D) (mS : MeasurableSet S) :
    volume (F '' S) = ∫⁻ p in S, ENNReal.ofReal (J p) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume mS (fun p hp => (hF p (hS hp)).hasFDerivWithinAt)
    (inj.mono hS)]
  refine setLIntegral_congr_fun mS fun p hp => ?_
  simp only [x1_det, hJ p (hS hp)]

theorem x1_keeps {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {D : Set (ℝ × ℝ)} {c : ℝ} (F : ℝ × ℝ → ℝ × ℝ)
    (xl xp yl yp : ℝ × ℝ → ℝ) (hc : 0 ≤ c) (ok : ∀ p ∈ D, f p.1 p.2 = .ok (F p)) (inj : InjOn F D)
    (hF : ∀ p ∈ D, HasFDerivAt F
      ((xl p • ContinuousLinearMap.fst ℝ ℝ ℝ + xp p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl p • ContinuousLinearMap.fst ℝ ℝ ℝ + yp p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p)
    (hJ : ∀ p ∈ D, |xl p * yp p - xp p * yl p| = c * cos p.2) : Keeps f D c := by
  refine ⟨F, ok, inj, fun S hS mS => ?_⟩
  rw [x1_image F xl xp yl yp _ inj hF hJ hS mS, sphereArea, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul hc]

theorem x1_nearly {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {D : Set (ℝ × ℝ)} {d : ℝ} (F : ℝ × ℝ → ℝ × ℝ)
    (xl xp yl yp : ℝ × ℝ → ℝ) (hd : 0 ≤ d) (hD : ∀ p ∈ D, 0 ≤ cos p.2) (ok : ∀ p ∈ D, f p.1 p.2 = .ok (F p))
    (inj : InjOn F D)
    (hF : ∀ p ∈ D, HasFDerivAt F
      ((xl p • ContinuousLinearMap.fst ℝ ℝ ℝ + xp p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl p • ContinuousLinearMap.fst ℝ ℝ ℝ + yp p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p)
    (hJ : ∀ p ∈ D, |(|xl p * yp p - xp p * yl p| - cos p.2)| ≤ d) : Nearly f D d := by
  refine ⟨F, ok, inj, fun S hS mS => ?_⟩
  rw [x1_image F xl xp yl yp _ inj hF (fun _ _ => rfl) hS mS, sphereArea]
  have both : ∀ a b : ℝ × ℝ → ℝ, (∀ p ∈ D, 0 ≤ b p) → (∀ p ∈ D, a p ≤ b p + d) →
      ∫⁻ p in S, ENNReal.ofReal (a p) ≤ (∫⁻ p in S, ENNReal.ofReal (b p)) + ENNReal.ofReal d * volume S := by
    intro a b hb hab
    rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
    refine setLIntegral_mono' mS fun p hp => ?_
    rw [← ENNReal.ofReal_add (hb p (hS hp)) hd]
    exact ENNReal.ofReal_le_ofReal (hab p (hS hp))
  refine ⟨both _ _ hD fun p hp => ?_, both (fun p => cos p.2) (fun p => |xl p * yp p - xp p * yl p|)
    (fun p _ => abs_nonneg (xl p * yp p - xp p * yl p)) fun p hp => ?_⟩
  · have := (abs_le.mp (hJ p hp)).2; linarith
  · have := (abs_le.mp (hJ p hp)).1; linarith

theorem x1_fderiv {g h : ℝ → ℝ} {g' h' : ℝ} {p : ℝ × ℝ} (hg : HasDerivAt g g' p.2) (hh : HasDerivAt h h' p.2) :
    HasFDerivAt (fun p : ℝ × ℝ => (p.1 * g p.2, h p.2))
      ((g p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + (p.1 * g') • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + h' • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have a := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have b := hh.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  refine (a.prodMk b).congr_fderiv ?_
  ext <;> simp

theorem x1_inj {g h : ℝ → ℝ} {I : Set ℝ} (hh : InjOn h I) (g0 : ∀ p ∈ I, g p ≠ 0) :
    InjOn (fun p : ℝ × ℝ => (p.1 * g p.2, h p.2)) {p | p.2 ∈ I} := by
  intro p hp q hq hpq
  simp only [Prod.mk.injEq] at hpq
  have h2 := hh hp hq hpq.2
  refine Prod.ext ?_ h2
  have := hpq.1
  rw [h2] at this
  exact mul_right_cancel₀ (g0 _ hq) this

theorem x1_mono {h h' : ℝ → ℝ} (hh : ∀ p, |p| < π / 2 → HasDerivAt h (h' p) p) (h0 : ∀ p, |p| < π / 2 → 0 < h' p) :
    InjOn h {p | |p| < π / 2} := by
  have e : {p : ℝ | |p| < π / 2} = Ioo (-(π / 2)) (π / 2) := by
    ext p; simp only [mem_ofPred_eq, mem_Ioo, abs_lt]
  rw [e]
  refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun p hp => (hh p (abs_lt.mpr hp)).continuousAt.continuousWithinAt) fun p hp => ?_).injOn
  rw [interior_Ioo] at hp
  rw [(hh p (abs_lt.mpr hp)).deriv]
  exact h0 p (abs_lt.mpr hp)

theorem x1_cos {p : ℝ} (hp : |p| < π / 2) : 0 < cos p := cos_pos_of_mem_Ioo (abs_lt.mp hp)

theorem x1_pseudo {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {c : ℝ} (g h g' h' : ℝ → ℝ) (hc : 0 < c)
    (ok : ∀ l p, |p| < π / 2 → f l p = .ok (l * g p, h p))
    (hg : ∀ p, |p| < π / 2 → HasDerivAt g (g' p) p) (hh : ∀ p, |p| < π / 2 → HasDerivAt h (h' p) p)
    (g0 : ∀ p, |p| < π / 2 → 0 < g p) (e : ∀ p, |p| < π / 2 → g p * h' p = c * cos p) : Keeps f openGlobe c := by
  refine x1_keeps (fun p => (p.1 * g p.2, h p.2)) (fun p => g p.2) (fun p => p.1 * g' p.2) (fun _ => 0) (fun p => h' p.2)
    hc.le (fun p hp => ok _ _ hp) (x1_inj (x1_mono hh fun p hp => ?_) fun p hp => (g0 p hp).ne')
    (fun p hp => x1_fderiv (hg _ hp) (hh _ hp)) fun p hp => ?_
  · have h2 := mul_pos hc (x1_cos hp)
    rw [← e p hp] at h2
    exact pos_of_mul_pos_right h2 (g0 p hp).le
  · simp only [mul_zero, sub_zero]
    rw [e _ hp, abs_of_pos (mul_pos hc (x1_cos hp))]

end ProjModel.X1Pseudo

namespace ProjModel.Gen.projections.sphere2

open Real ProjModel.LotA ProjModel.X1Pseudo

theorem x1_asin_or {v : ℝ} (h : |v| ≤ 1) : asin_or v = .ok (arcsin v) := by
  unfold asin_or; rw [aasin_of_le_one h]; rfl

theorem x1_abs_mul_sin {n p : ℝ} (h0 : 0 < n) (h1 : n ≤ 1) (hp : |p| < π / 2) : |n * sin p| < 1 := by
  rw [abs_mul, abs_of_pos h0]
  nlinarith [abs_sin_lt_one hp, abs_nonneg (sin p)]

theorem x1_reduced {n p : ℝ} (h : |n * sin p| < 1) :
    HasDerivAt (fun p => arcsin (n * sin p)) (n * cos p / cos (arcsin (n * sin p))) p ∧
      0 < cos (arcsin (n * sin p)) := by
  have ha := abs_lt.mp h
  have d := HasDerivAt.comp (h₂ := arcsin) p (hasDerivAt_arcsin ha.1.ne' ha.2.ne) ((hasDerivAt_sin p).const_mul n)
  refine ⟨HasDerivAt.congr_deriv (f := fun p => arcsin (n * sin p)) d ?_,
    cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arcsin.mpr ha.1, arcsin_lt_pi_div_two.mpr ha.2⟩⟩
  rw [cos_arcsin]; ring

/-- The sinusoidal map of the sphere (`sinu`), and every `gn_sinu` with `m = 0` and `0 < n ≤ 1`: no two points of the
globe share a place, and every region keeps its area. -/
theorem x1_sinu_sphere (n : ℝ) (h0 : 0 < n) (h1 : n ≤ 1) :
    Keeps (GnSinu.forward (⟨gn_sphere 0 n⟩ : GnSinu ℝ)) openGlobe 1 := by
  have hr : √(1 / n) * √(1 / n) = 1 / n := mul_self_sqrt (by positivity)
  have h2 : 0 < √(1 / n) := sqrt_pos.mpr (by positivity)
  refine x1_pseudo (fun p => √(1 / n) * cos (arcsin (n * sin p))) (fun p => √(1 / n) * arcsin (n * sin p)) _ _ one_pos
    (fun l p hp => ?_) (fun p hp => (x1_reduced (x1_abs_mul_sin h0 h1 hp)).1.cos.const_mul _)
    (fun p hp => (x1_reduced (x1_abs_mul_sin h0 h1 hp)).1.const_mul _)
    (fun p hp' => mul_pos h2 (x1_reduced (x1_abs_mul_sin h0 h1 hp')).2) (fun p hp' => ?_)
  · unfold GnSinu.forward gn_sphere
    simp only [num_eq, lit0, lit1, ite_true, num_cos, num_sin, num_sqrt, pure_ok, zero_add, div_one]
    by_cases hn : n = 1
    · subst hn
      simp only [not_true_eq_false, ite_false, div_one, sqrt_one, one_mul, arcsin_sin_abs hp.le]
    · simp only [hn, not_false_eq_true, ite_true, x1_asin_or (x1_abs_mul_sin h0 h1 hp).le, ok_bind]
      congr 2; ring
  · have := (x1_reduced (x1_abs_mul_sin h0 h1 hp')).2
    generalize cos (arcsin (n * sin p)) = c at *
    have e : √(1 / n) * c * (√(1 / n) * (n * cos p / c)) = √(1 / n) * √(1 / n) * (n * cos p) := by field_simp
    rw [e, hr]; field_simp

/-- `urmfps` for every `0 < n ≤ 1`, and `wag1`: no two points of the globe share a place, and every region keeps its area up to
one scale that is 1 to `1e-9`. -/
theorem x1_urmfps (n : ℝ) (h0 : 0 < n) (h1 : n ≤ 1) :
    ∃ c, |c - 1| < 1e-9 ∧ Keeps (Urmfps.forward (⟨n, URMFPS_CY / n⟩ : Urmfps ℝ)) openGlobe c := by
  refine ⟨0.8773826753 * 1.139753528477, by norm_num [abs_lt], ?_⟩
  refine x1_pseudo (fun p => 0.8773826753 * cos (arcsin (n * sin p))) (fun p => 1.139753528477 / n * arcsin (n * sin p)) _ _
    (by norm_num)
    (fun l p hp => ?_) (fun p hp => (x1_reduced (x1_abs_mul_sin h0 h1 hp)).1.cos.const_mul _)
    (fun p hp => (x1_reduced (x1_abs_mul_sin h0 h1 hp)).1.const_mul _)
    (fun p hp' => mul_pos (by norm_num) (x1_reduced (x1_abs_mul_sin h0 h1 hp')).2) (fun p hp' => ?_)
  · unfold Urmfps.forward URMFPS_CX URMFPS_CY
    simp only [num_cos, num_sin, x1_asin_or (x1_abs_mul_sin h0 h1 hp).le, ok_bind, pure_ok]
    congr 2; ring
  · have := (x1_reduced (x1_abs_mul_sin h0 h1 hp')).2
    generalize cos (arcsin (n * sin p)) = c at *
    field_simp

theorem x1_cos_three (a : ℝ) : (2 * cos (2 * a) - 1) * cos a = cos (3 * a) := by
  rw [cos_three_mul, cos_two_mul]; ring

theorem x1_width {a : ℝ} (h : |3 * a| < π / 2) : 0 < 2 * cos (2 * a) - 1 := by
  have h2 := abs_lt.mp h
  have h3 : cos (π / 3) < cos (2 * a) := by
    rw [← cos_abs (2 * a)]
    refine cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
    rw [abs_lt]; constructor <;> linarith
  rw [cos_pi_div_three] at h3
  linarith

/-- McBryde-Thomas flat-polar parabolic (`mbtfpp`): injective between the poles, area scale 1 to `1e-18`. -/
theorem x1_mbtfpp (self : Mbtfpp) : ∃ c, |c - 1| < 1e-18 ∧ Keeps (Mbtfpp.forward self (α := ℝ)) openGlobe c := by
  refine ⟨0.92582009977255146156 * 3.40168025708304504493 * 0.95257934441568037152 / 3, by norm_num [abs_lt], ?_⟩
  have b : ∀ p, |p| < π / 2 → |0.95257934441568037152 * sin p| < 1 := fun p hp =>
    x1_abs_mul_sin (by norm_num) (by norm_num) hp
  refine x1_pseudo (fun p => 0.92582009977255146156 * (2 * cos (2 / 3 * arcsin (0.95257934441568037152 * sin p)) - 1))
    (fun p => 3.40168025708304504493 * sin (arcsin (0.95257934441568037152 * sin p) / 3)) _ _ (by norm_num)
    (fun l p hp => ?_)
    (fun p hp => ((((x1_reduced (b p hp)).1.const_mul (2 / 3)).cos.const_mul 2).sub_const 1).const_mul _)
    (fun p hp => (((x1_reduced (b p hp)).1.div_const 3).sin.const_mul _))
    (fun p hp => mul_pos (by norm_num) ?_) (fun p hp => ?_)
  · unfold Mbtfpp.forward
    simp only [num_cos, num_sin, num_asin, lit1, lit2, lit3]
    congr 2; ring
  · have ha := abs_lt.mp (b p hp)
    have := x1_width (a := arcsin (0.95257934441568037152 * sin p) / 3) (by
      rw [mul_div_cancel₀ _ (by norm_num), abs_lt]
      exact ⟨neg_pi_div_two_lt_arcsin.mpr ha.1, arcsin_lt_pi_div_two.mpr ha.2⟩)
    rwa [show 2 * (arcsin (0.95257934441568037152 * sin p) / 3) = 2 / 3 * arcsin (0.95257934441568037152 * sin p) by ring]
      at this
  · have h0 := (x1_reduced (b p hp)).2
    have h3 := x1_cos_three (arcsin (0.95257934441568037152 * sin p) / 3)
    rw [show 2 * (arcsin (0.95257934441568037152 * sin p) / 3) = 2 / 3 * arcsin (0.95257934441568037152 * sin p) by ring,
      mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at h3
    generalize cos (arcsin (0.95257934441568037152 * sin p)) = c at *
    generalize cos (2 / 3 * arcsin (0.95257934441568037152 * sin p)) = c2 at *
    generalize cos (arcsin (0.95257934441568037152 * sin p) / 3) = c3 at *
    have e : 0.92582009977255146156 * (2 * c2 - 1) * (3.40168025708304504493 * (c3 * (0.95257934441568037152 * cos p / c / 3))) =
      0.92582009977255146156 * 3.40168025708304504493 * 0.95257934441568037152 / 3 * cos p * ((2 * c2 - 1) * c3) / c := by
      field_simp
    rw [e, h3]; field_simp

/-- The family of `kav5`, `qua_aut`, `mbt_s` and `fouc`, for every `p > 0` and `q ≥ 1`: no two points of the globe share a place,
and every region keeps its area. -/
theorem x1_sts (a q : ℝ) (t : Bool) (ha : 0 < a) (hq : 1 ≤ q) :
    Keeps (Sts.forward (⟨q / a, a, 1 / q, t⟩ : Sts ℝ)) openGlobe 1 := by
  have q0 : 0 < q := by linarith
  have cp : ∀ p, |p| < π / 2 → 0 < cos (p * (1 / q)) := fun p hp => x1_cos (by
    rw [mul_one_div, abs_div, abs_of_pos q0]
    exact (div_le_self (abs_nonneg _) hq).trans_lt hp)
  have hd : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p * (1 / q)) (1 / q) p := fun p => by
    simpa using (hasDerivAt_id p).mul_const (1 / q)
  cases t
  · refine x1_pseudo (fun p => q / a * cos p / cos (p * (1 / q))) (fun p => a * sin (p * (1 / q))) _ _ one_pos
      (fun l p hp => ?_) (fun p hp => ((hasDerivAt_cos p).const_mul _).div (hd p).cos (cp p hp).ne')
      (fun p hp => (hd p).sin.const_mul _)
      (fun p hp => div_pos (mul_pos (div_pos q0 ha) (x1_cos hp)) (cp p hp)) (fun p hp => ?_)
    · unfold Sts.forward
      simp only [Bool.false_eq_true, ite_false, num_cos, num_sin, pure_ok]; congr 2; ring
    · have := cp p hp
      generalize cos (p * (1 / q)) = c at *
      field_simp
  · refine x1_pseudo (fun p => q / a * cos p * (cos (p * (1 / q)) * cos (p * (1 / q)))) (fun p => a * tan (p * (1 / q))) _ _
      one_pos (fun l p hp => ?_) (fun p hp => ((hasDerivAt_cos p).const_mul _).mul ((hd p).cos.mul (hd p).cos))
      (fun p hp => ((hasDerivAt_tan (cp p hp).ne').comp p (hd p)).const_mul _)
      (fun p hp => mul_pos (mul_pos (div_pos q0 ha) (x1_cos hp)) (mul_pos (cp p hp) (cp p hp))) (fun p hp => ?_)
    · unfold Sts.forward
      simp only [ite_true, num_cos, num_tan, pure_ok]; congr 2; ring
    · have := cp p hp
      generalize cos (p * (1 / q)) = c at *
      field_simp

/-- `nell_h`: no two points of the globe share a place, and every region keeps its area. -/
theorem x1_nell_h (self : NellH) : Keeps (NellH.forward self (α := ℝ)) openGlobe 1 := by
  have hc : ∀ p, |p| < π / 2 → 0 < cos (1 / 2 * p) := fun p hp => x1_cos (by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith [abs_nonneg p])
  have hd : ∀ p : ℝ, HasDerivAt (fun p : ℝ => 1 / 2 * p) (1 / 2) p := fun p => by
    simpa using (hasDerivAt_id p).const_mul (1 / 2 : ℝ)
  refine x1_pseudo (fun p => 1 / 2 * (1 + cos p)) (fun p => 2 * (p - tan (1 / 2 * p))) _ _ one_pos (fun l p hp => ?_)
    (fun p hp => ((hasDerivAt_cos p).const_add _).const_mul _)
    (fun p hp => ((hasDerivAt_id p).sub ((hasDerivAt_tan (hc p hp).ne').comp p (hd p))).const_mul _)
    (fun p hp => by linarith [x1_cos hp]) (fun p hp => ?_)
  · unfold NellH.forward; simp only [num_cos, num_tan, lit1, lit2, litHalf]; congr 2; ring
  · have h1 := hc p hp
    have : cos p = 2 * cos (1 / 2 * p) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
    rw [this]; generalize cos (1 / 2 * p) = c at *; field_simp; ring

/-- Tobler-Mercator: equal-area, with the scale `k0²`. -/
theorem x1_tobmerc (k0 : ℝ) (hk : 0 < k0) : Keeps (Tobmerc.forward (⟨k0⟩ : Tobmerc ℝ)) openGlobe (k0 ^ 2) := by
  refine x1_pseudo (fun p => k0 * cos p * cos p) (fun p => k0 * arsinh (tan p)) _ _ (by positivity) (fun l p hp => ?_)
    (fun p hp => ((hasDerivAt_cos p).const_mul k0).mul (hasDerivAt_cos p))
    (fun p hp => ((hasDerivAt_tan (x1_cos hp).ne').arsinh).const_mul _)
    (fun p hp => mul_pos (mul_pos hk (x1_cos hp)) (x1_cos hp)) (fun p hp => ?_)
  · unfold Tobmerc.forward
    simp only [num_abs, fracPi2_real, ge_iff_le, not_le.mpr hp, ite_false, num_cos, num_tan, num_asinh, pure_ok]
    congr 2; ring
  · have h0 := x1_cos hp
    have h1 : (√(1 + tan p ^ 2))⁻¹ = cos p := inv_sqrt_one_add_tan_sq h0
    rw [smul_eq_mul, h1]; field_simp

/-- **The names.** `sinu` on a sphere, `kav5`, `qua_aut`, `fouc`, `mbt_s`, `wag1`, `nell_h` and `mbtfpp`: whatever the other
parameters, the map that is built puts no two points of the globe at the same place and keeps the area of every region, up to
one scale that is 1 to `1e-9`. -/
theorem x1_built (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (hn : name ∈ ["kav5", "qua_aut", "fouc", "mbt_s", "wag1", "nell_h", "mbtfpp"] ∨ (name = "sinu" ∧ frame.earth.es = 0)) :
    ∃ K : Gen.engine.Kernel ℝ, build name params frame = .ok (some (step frame K)) ∧
      ∃ c, |c - 1| < 1e-9 ∧ Keeps K.forward openGlobe c := by
  have one : |(1 : ℝ) - 1| < 1e-9 := by norm_num
  have q : ∀ a b : ℝ, (⟨b / a, a, 1.0 / b, false⟩ : Sts ℝ) = ⟨b / a, a, 1 / b, false⟩ := fun a b => by rw [lit1]
  have q' : ∀ a b : ℝ, (⟨b / a, a, 1.0 / b, true⟩ : Sts ℝ) = ⟨b / a, a, 1 / b, true⟩ := fun a b => by rw [lit1]
  rcases hn with hn | ⟨rfl, hs⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, rfl, 1, one, ?_⟩
      show Keeps (Sts.forward (⟨1.35439 / 1.50488, 1.50488, 1.0 / 1.35439, false⟩ : Sts ℝ)) _ _
      rw [q]; exact x1_sts _ _ _ (by norm_num) (by norm_num)
    · refine ⟨_, rfl, 1, one, ?_⟩
      show Keeps (Sts.forward (⟨2.0 / 2.0, 2.0, 1.0 / 2.0, false⟩ : Sts ℝ)) _ _
      rw [q]; exact x1_sts _ _ _ (by norm_num) (by norm_num)
    · refine ⟨_, rfl, 1, one, ?_⟩
      show Keeps (Sts.forward (⟨2.0 / 2.0, 2.0, 1.0 / 2.0, true⟩ : Sts ℝ)) _ _
      rw [q']; exact x1_sts _ _ _ (by norm_num) (by norm_num)
    · refine ⟨_, rfl, 1, one, ?_⟩
      show Keeps (Sts.forward (⟨1.36509 / 1.48875, 1.48875, 1.0 / 1.36509, false⟩ : Sts ℝ)) _ _
      rw [q]; exact x1_sts _ _ _ (by norm_num) (by norm_num)
    · obtain ⟨c, hc, h⟩ := x1_urmfps 0.8660254037844386467637231707 (by norm_num) (by norm_num)
      exact ⟨_, rfl, c, hc, h⟩
    · exact ⟨_, rfl, 1, one, x1_nell_h ⟨⟩⟩
    · obtain ⟨c, hc, h⟩ := x1_mbtfpp ⟨⟩
      exact ⟨_, rfl, c, hc.trans (by norm_num), h⟩
  · refine ⟨(⟨gn_sphere 0 1⟩ : GnSinu ℝ).toKernel, ?_, 1, one, x1_sinu_sphere 1 one_pos le_rfl⟩
    show Except.ok (some (step frame (GnSinu.toKernel _))) = _
    simp only [Gen.ellipsoid.Ellipsoid.es', hs, num_eq, lit0, lit1, ite_true]

end ProjModel.Gen.projections.sphere2

namespace ProjModel.Gen.projections.simple

open Real Set ProjModel.LotA ProjModel.X1Pseudo

/-- `collg`: no two points of the globe share a place, and every region keeps its area up to one scale that is 1 to `1e-18`. -/
theorem x1_collg (self : Collg) : ∃ c, |c - 1| < 1e-18 ∧ Keeps (Collg.forward self (α := ℝ)) openGlobe c := by
  have hw : ∀ p, |p| < π / 2 → 0 < 1 - sin p := fun p hp => by linarith [(abs_lt.mp (abs_sin_lt_one hp)).2]
  have hd := fun p hp => ((hasDerivAt_sin p).const_sub 1).sqrt (hw p hp).ne'
  refine ⟨1.12837916709551257390 * 1.77245385090551602729 / 2, by norm_num [abs_lt], ?_⟩
  refine x1_pseudo (fun p => 1.12837916709551257390 * √(1 - sin p)) (fun p => 1.77245385090551602729 * (1 - √(1 - sin p)))
    _ _ (by norm_num) (fun l p hp => ?_) (fun p hp => (hd p hp).const_mul _)
    (fun p hp => ((hd p hp).const_sub 1).const_mul _) (fun p hp => mul_pos (by norm_num) (sqrt_pos.mpr (hw p hp)))
    (fun p hp => ?_)
  · unfold Collg.forward
    simp only [num_sin, num_sqrt, lit0, lit1, not_le.mpr (hw p hp), ite_false, pure_ok]
    congr 2; ring
  · have := sqrt_pos.mpr (hw p hp)
    field_simp

/-- `fouc_s` for every `n` from 0 to 1: no two points of the globe share a place, and every region keeps its area. -/
theorem x1_fouc_s (n : ℝ) (h0 : 0 ≤ n) (h1 : n ≤ 1) : Keeps (FoucS.forward (⟨n, 1 - n⟩ : FoucS ℝ)) openGlobe 1 := by
  have hD : ∀ p, |p| < π / 2 → 0 < n + (1 - n) * cos p := fun p hp => by
    have := x1_cos hp
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - n) this.le]
  refine x1_pseudo (fun p => cos p / (n + (1 - n) * cos p)) (fun p => n * p + (1 - n) * sin p) _ _ one_pos (fun l p hp => ?_)
    (fun p hp => (hasDerivAt_cos p).div (((hasDerivAt_cos p).const_mul _).const_add _) (hD p hp).ne')
    (fun p hp => ((hasDerivAt_id p).const_mul _).add ((hasDerivAt_sin p).const_mul _))
    (fun p hp => div_pos (x1_cos hp) (hD p hp)) (fun p hp => ?_)
  · unfold FoucS.forward; simp only [num_cos, num_sin]; congr 2; ring
  · have := hD p hp
    rw [div_mul_eq_mul_div, one_mul, mul_one, mul_div_assoc, div_self this.ne', mul_one]

/-- `crast`: no two points of the globe share a place, and the area of a region on the map differs from its area on the sphere by
less than `1e-17` of the extent of the region in longitude and latitude. -/
theorem x1_crast (self : Crast) : Nearly (Crast.forward self (α := ℝ)) openGlobe 1e-17 := by
  have hp4 := pi_lt_d2
  have hw : ∀ p, |p| < π / 2 → 0 < 2 * cos (2 * (p * 0.333333333333333333)) - 1 := fun p hp => by
    refine sphere2.x1_width ?_
    rw [show 3 * (p * 0.333333333333333333) = p * (3 * 0.333333333333333333) by ring, abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (by norm_num [abs_le])) hp
  have hc : ∀ p, |p| < π / 2 → 0 < cos (p * 0.333333333333333333) := fun p hp => x1_cos (by
    rw [abs_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (by norm_num [abs_le])) hp)
  have hd : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p * 0.333333333333333333) 0.333333333333333333 p := fun p => by
    simpa using (hasDerivAt_id p).mul_const (0.333333333333333333 : ℝ)
  have hg : ∀ p : ℝ, HasDerivAt (fun p : ℝ => 0.97720502380583984317 * (2 * cos (2 * (p * 0.333333333333333333)) - 1)) _ p :=
    fun p => ((((hd p).const_mul 2).cos.const_mul 2).sub_const 1).const_mul _
  have hh : ∀ p : ℝ, HasDerivAt (fun p : ℝ => 3.06998012383946546542 * sin (p * 0.333333333333333333)) _ p :=
    fun p => (hd p).sin.const_mul _
  refine x1_nearly (fun p => (p.1 * (0.97720502380583984317 * (2 * cos (2 * (p.2 * 0.333333333333333333)) - 1)),
    3.06998012383946546542 * sin (p.2 * 0.333333333333333333))) _ _ _ _ (by norm_num) (fun p hp => (x1_cos hp).le)
    (fun p hp => ?_) (x1_inj (x1_mono (fun p _ => hh p) fun p hp => ?_) fun p hp => (mul_pos (by norm_num) (hw p hp)).ne')
    (fun p hp => x1_fderiv (hg _) (hh _)) fun p hp => ?_
  · unfold Crast.forward
    simp only [num_cos, num_sin, lit1, lit2]
    congr 2; rw [← two_mul]; ring
  · exact mul_pos (by norm_num) (mul_pos (hc p hp) (by norm_num))
  · have h1 := hw _ hp
    have h2 := hc _ hp
    have h3 := sphere2.x1_cos_three (p.2 * 0.333333333333333333)
    simp only [mul_zero, sub_zero]
    have e : 0.97720502380583984317 * (2 * cos (2 * (p.2 * 0.333333333333333333)) - 1) *
        (3.06998012383946546542 * (cos (p.2 * 0.333333333333333333) * 0.333333333333333333)) =
        0.97720502380583984317 * 3.06998012383946546542 * 0.333333333333333333 * cos (3 * (p.2 * 0.333333333333333333)) := by
      rw [← h3]; ring
    rw [abs_of_pos (a := _ * (_ * _)) (mul_pos (mul_pos (by norm_num) h1) (mul_pos (by norm_num) (mul_pos h2 (by norm_num)))), e]
    have h4 : |cos (3 * (p.2 * 0.333333333333333333)) - cos p.2| ≤ 2e-18 := by
      refine (abs_cos_sub_le _ _).trans ?_
      rw [show 3 * (p.2 * 0.333333333333333333) - p.2 = -(1e-18 * p.2) by ring, abs_neg, abs_mul, abs_of_pos (by norm_num)]
      have : |p.2| < π / 2 := hp
      norm_num at hp4 ⊢; linarith
    have h5 := abs_le.mp (abs_cos_le_one (3 * (p.2 * 0.333333333333333333)))
    have h4 := abs_le.mp h4
    rw [abs_le]
    constructor <;> norm_num at h4 h5 ⊢ <;> linarith

/-- `eck2` off the equator, where the meridians bend: no two points share a place, and every region keeps its area up to one scale
that is 1 to `1e-18`. -/
theorem x1_eck2 (self : Eck2) :
    ∃ c, |c - 1| < 1e-18 ∧ Keeps (Eck2.forward self (α := ℝ)) {p | |p.2| < π / 2 ∧ p.2 ≠ 0} c := by
  refine ⟨0.46065886596178063902 * 1.44720250911653531871 * 3 / 2, by norm_num [abs_lt], ?_⟩
  set A : ℝ := 0.46065886596178063902 with hA
  set B : ℝ := 1.44720250911653531871 with hB
  have wp : ∀ p : ℝ, 0 < 4 - 3 * sin p := fun p => by linarith [sin_le_one p]
  have dw : ∀ p : ℝ, HasDerivAt (fun p => √(4 - 3 * sin p)) (-(3 * cos p) / (2 * √(4 - 3 * sin p))) p :=
    fun p => (((hasDerivAt_sin p).const_mul 3).const_sub 4).sqrt (wp p).ne'
  have mono : StrictMonoOn (fun p => B * (2 - √(4 - 3 * sin p))) (Icc (-(π / 2)) (π / 2)) := by
    intro a ha b hb hab
    have h1 := strictMonoOn_sin ha hb hab
    have h2 : √(4 - 3 * sin b) < √(4 - 3 * sin a) := sqrt_lt_sqrt (wp b).le (by linarith)
    have : 0 < B := by norm_num [hB]
    beta_reduce
    nlinarith
  have hneg : ∀ p, 4 - 3 * sin (-p) = 4 + 3 * sin p := fun p => by rw [sin_neg]; ring
  have fwd : ∀ l p, Eck2.forward self l p = .ok (l * (A * √(4 - 3 * sin |p|)),
      if p < 0 then -(B * (2 - √(4 - 3 * sin |p|))) else B * (2 - √(4 - 3 * sin |p|))) := by
    intro l p
    unfold Eck2.forward
    simp only [num_sin, num_abs, num_sqrt, lit0, lit2, lit3, lit4, pure_ok, ← hA, ← hB]
    split <;> (congr 2; ring)
  have near : ∀ p : ℝ, p ≠ 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * p ∧ |p| = s * p ∧ (∀ᶠ q in nhds p, |q| = s * q) ∧
      ∀ᶠ q in nhds p, (if q < 0 then -(B * (2 - √(4 - 3 * sin |q|))) else B * (2 - √(4 - 3 * sin |q|))) =
        s * (B * (2 - √(4 - 3 * sin (s * q)))) := by
    intro p hp
    rcases lt_or_gt_of_ne hp with h | h
    · refine ⟨-1, .inr rfl, by linarith, by rw [abs_of_neg h]; ring, ?_, ?_⟩ <;> filter_upwards [gt_mem_nhds h] with q hq
      · rw [abs_of_neg hq]; ring
      · rw [ite_eq_left hq, abs_of_neg hq, neg_one_mul, neg_one_mul]
    · refine ⟨1, .inl rfl, by linarith, by rw [abs_of_pos h]; ring, ?_, ?_⟩ <;> filter_upwards [lt_mem_nhds h] with q hq
      · rw [abs_of_pos hq]; ring
      · rw [ite_eq_right (not_lt.mpr hq.le), abs_of_pos hq, one_mul, one_mul]
  have der : ∀ p : ℝ, p ≠ 0 → HasDerivAt (fun p => A * √(4 - 3 * sin |p|)) (deriv (fun p => A * √(4 - 3 * sin |p|)) p) p ∧
      HasDerivAt (fun p => if p < 0 then -(B * (2 - √(4 - 3 * sin |p|))) else B * (2 - √(4 - 3 * sin |p|)))
        (B * (3 * cos p / (2 * √(4 - 3 * sin |p|)))) p := by
    intro p hp
    obtain ⟨s, hs, -, e0, e1, e2⟩ := near p hp
    have ds : HasDerivAt (fun q : ℝ => s * q) s p := by simpa using (hasDerivAt_id p).const_mul s
    have d1 := (dw (s * p)).comp p ds
    constructor
    · refine DifferentiableAt.hasDerivAt ((d1.const_mul A).congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [e1] with q hq using by simp only [Function.comp_apply, hq]
    · refine (((d1.const_sub 2).const_mul B).const_mul s |>.congr_of_eventuallyEq e2).congr_deriv ?_
      rw [e0]
      have hc : cos (s * p) = cos p := by rcases hs with rfl | rfl <;> simp
      have h2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [hc]
      linear_combination (B * (3 * cos p / (2 * √(4 - 3 * sin (s * p))))) * h2
  refine x1_keeps (fun p => (p.1 * (A * √(4 - 3 * sin |p.2|)),
    if p.2 < 0 then -(B * (2 - √(4 - 3 * sin |p.2|))) else B * (2 - √(4 - 3 * sin |p.2|)))) _ _ _ _ (by norm_num [hA, hB])
    (fun p _ => fwd _ _) ?_ (fun p hp => x1_fderiv (der _ hp.2).1 (der _ hp.2).2) fun p hp => ?_
  · refine x1_inj (I := {p | |p| < π / 2 ∧ p ≠ 0}) (h := fun p => if p < 0 then -(B * (2 - √(4 - 3 * sin |p|))) else B * (2 - √(4 - 3 * sin |p|)))
      ?_ fun p _ => (mul_pos (by norm_num [hA]) (sqrt_pos.mpr (wp _))).ne'
    intro p hp q hq hpq
    have h0 : B * (2 - √(4 - 3 * sin 0)) = 0 := by
      rw [sin_zero, mul_zero, sub_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]; ring
    have pos : ∀ q, |q| < π / 2 ∧ q ≠ 0 → 0 < B * (2 - √(4 - 3 * sin |q|)) := fun q hq => by
      rw [← h0]
      exact mono ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [abs_nonneg q, pi_pos], hq.1.le⟩ (abs_pos.mpr hq.2)
    have h1 := pos p hp
    have h2 := pos q hq
    have inj : B * (2 - √(4 - 3 * sin |p|)) = B * (2 - √(4 - 3 * sin |q|)) → |p| = |q| := fun h =>
      mono.injOn ⟨by linarith [abs_nonneg p, pi_pos], hp.1.le⟩ ⟨by linarith [abs_nonneg q, pi_pos], hq.1.le⟩ h
    beta_reduce at hpq
    split at hpq <;> split at hpq
    · next a b => have := inj (neg_injective hpq); rwa [abs_of_neg a, abs_of_neg b, neg_inj] at this
    · linarith
    · linarith
    · next a b => have := inj hpq; rwa [abs_of_nonneg (not_lt.mp a), abs_of_nonneg (not_lt.mp b)] at this
  · have := x1_cos hp.1
    have h1 := sqrt_pos.mpr (wp |p.2|)
    simp only [mul_zero, sub_zero]
    have hA0 : 0 < A := by norm_num [hA]
    have hB0 : 0 < B := by norm_num [hB]
    rw [abs_of_pos (by positivity)]
    field_simp

end ProjModel.Gen.projections.simple

namespace ProjModel.Gen.projections.sphere_ops

open Real ProjModel.LotA ProjModel.X1Pseudo

/-- The ordinate of the Equal Earth map as a polynomial of the parametric angle, and its slope. -/
private noncomputable def P (t : ℝ) : ℝ := 1.340264 * t + -0.081106 * t ^ 3 + 0.000893 * t ^ 7 + 0.003796 * t ^ 9

private noncomputable def P' (t : ℝ) : ℝ := 1.340264 + -0.243318 * t ^ 2 + 0.006251 * t ^ 6 + 0.034164 * t ^ 8

private noncomputable def P'' (t : ℝ) : ℝ := -0.243318 * (2 * t) + 0.006251 * (6 * t ^ 5) + 0.034164 * (8 * t ^ 7)

private theorem x1_dP (t : ℝ) : HasDerivAt P (P' t) t := by
  refine HasDerivAt.congr_deriv (f := P) ((((hasDerivAt_id t).const_mul 1.340264).add ((hasDerivAt_pow 3 t).const_mul (-0.081106))).add
    ((hasDerivAt_pow 7 t).const_mul 0.000893) |>.add ((hasDerivAt_pow 9 t).const_mul 0.003796)) ?_
  unfold P'; norm_num; ring

private theorem x1_dP' (t : ℝ) : HasDerivAt P' (P'' t) t := by
  refine HasDerivAt.congr_deriv (f := P') ((((hasDerivAt_pow 2 t).const_mul (-0.243318)).const_add 1.340264).add
    ((hasDerivAt_pow 6 t).const_mul 0.006251) |>.add ((hasDerivAt_pow 8 t).const_mul 0.034164)) ?_
  unfold P''; norm_num

private theorem x1_P'_pos {t : ℝ} (h : |t| < π / 2) : 0 < P' t := by
  have hp := pi_lt_d2
  have h1 : t ^ 2 ≤ 2.5 := by
    have h3 : |t| ≤ 1.575 := by norm_num at hp ⊢; linarith
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans (by norm_num)
  have h2 : 0 ≤ 0.006251 * t ^ 6 + 0.034164 * t ^ 8 := by positivity
  unfold P'
  norm_num at h1 h2 ⊢; linarith

/-- `eqearth` on the sphere: no two points of the globe share a place, and every region keeps its area. -/
theorem x1_eqearth : Keeps (EqEarth.forward (⟨1, .Sphere⟩ : EqEarth ℝ)) openGlobe 1 := by
  have m0 : 0 < √(3 : ℝ) / 2 := by positivity
  have m1 : √(3 : ℝ) / 2 ≤ 1 := by
    rw [div_le_one (by norm_num), sqrt_le_left (by norm_num)]; norm_num
  have hr := fun p hp => sphere2.x1_reduced (sphere2.x1_abs_mul_sin (p := p) m0 m1 hp)
  have hb : ∀ v : ℝ, |v| < 1 → |arcsin v| < π / 2 := fun v hv =>
    abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hv).1, arcsin_lt_pi_div_two.mpr (abs_lt.mp hv).2⟩
  have pp := fun p hp => x1_P'_pos (hb _ (sphere2.x1_abs_mul_sin (p := p) m0 m1 hp))
  refine x1_pseudo (fun p => cos (arcsin (√3 / 2 * sin p)) / (√3 / 2 * P' (arcsin (√3 / 2 * sin p))))
    (fun p => P (arcsin (√3 / 2 * sin p))) _ _ one_pos (fun l p hp => ?_)
    (fun p hp => (hr p hp).1.cos.div (((x1_dP' _).comp p (hr p hp).1).const_mul _) (mul_pos m0 (pp p hp)).ne')
    (fun p hp => (x1_dP _).comp p (hr p hp).1) (fun p hp => div_pos (hr p hp).2 (mul_pos m0 (pp p hp))) (fun p hp => ?_)
  · unfold EqEarth.forward equal_earth_m A1 A2 A3 A4
    simp only [num_sin, num_asin, num_cos, num_sqrt, lit2, lit3, pure_ok, mul_one]
    unfold P P'
    congr 2
    · rw [mul_div_assoc]; congr 3; norm_num; ring
    · norm_num; ring
  · have h1 := (hr p hp).2
    have h2 := pp p hp
    generalize cos (arcsin (√3 / 2 * sin p)) = c at *
    generalize P' (arcsin (√3 / 2 * sin p)) = q at *
    field_simp

end ProjModel.Gen.projections.sphere_ops

namespace ProjModel.Gen.projections.more

open Real MeasureTheory Set ProjModel.LotA ProjModel.X1Pseudo

/-- `urm5` for every `0 < n ≤ 1`, `q ≥ 0` and any scale `m > 0`: no two points of the globe share a place, and areas are magnified by
`1 + q θ²` where `sin θ = n sin φ`. With `q = 0` the map keeps the area of every region; a positive `q` keeps it on the equator only. -/
theorem x1_urm5 (m n q : ℝ) (hm : 0 < m) (h0 : 0 < n) (h1 : n ≤ 1) (hq : 0 ≤ q) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ openGlobe, Urm5.forward (⟨m, 1 / (m * n), q / 3, n⟩ : Urm5 ℝ) p.1 p.2 = .ok (F p)) ∧ InjOn F openGlobe ∧
      ∀ S ⊆ openGlobe, MeasurableSet S → volume (F '' S) = ∫⁻ p in S, ENNReal.ofReal ((1 + q * arcsin (n * sin p.2) ^ 2) * cos p.2) := by
  have r := fun {p : ℝ} (hp : |p| < π / 2) => sphere2.x1_reduced (sphere2.x1_abs_mul_sin h0 h1 hp)
  have dg := fun {p : ℝ} (hp : |p| < π / 2) => (r hp).1.cos.const_mul m
  have dh : ∀ p, |p| < π / 2 → HasDerivAt (fun p => arcsin (n * sin p) * (1 + arcsin (n * sin p) ^ 2 * (q / 3)) * (1 / (m * n)))
      ((1 + q * arcsin (n * sin p) ^ 2) * (n * cos p / cos (arcsin (n * sin p))) / (m * n)) p := fun p hp =>
    (((r hp).1.mul ((((r hp).1.pow 2).mul_const (q / 3)).const_add 1)).mul_const (1 / (m * n))).congr_deriv (by
      push_cast; simp only [Pi.pow_apply]; ring)
  have inj : InjOn (fun p : ℝ × ℝ => (p.1 * (m * cos (arcsin (n * sin p.2))), arcsin (n * sin p.2) * (1 + arcsin (n * sin p.2) ^ 2 * (q / 3)) * (1 / (m * n)))) openGlobe :=
    x1_inj (x1_mono dh fun p hp => by have := (r hp).2; have := x1_cos hp; positivity) fun p hp => (mul_pos hm (r hp).2).ne'
  refine ⟨_, fun p hp => ?_, inj, fun S hS mS => x1_image _ (fun p => m * cos (arcsin (n * sin p.2))) _ (fun _ => 0) _ _ inj
    (fun p hp => x1_fderiv (dg hp) (dh _ hp)) (fun p hp => ?_) hS mS⟩
  · unfold Urm5.forward
    simp only [num_cos, num_sin, lit1, aasin_of_le_one (sphere2.x1_abs_mul_sin h0 h1 hp).le, mapError_ok, ok_bind, pure_ok]
    congr 2 <;> ring
  · have a := (r hp).2
    have b := x1_cos hp
    rw [mul_zero, sub_zero, abs_of_pos (by positivity)]
    field_simp

end ProjModel.Gen.projections.more
