import ProjProofs.Core.Projmath
import ProjProofs.Core.Lcc
import ProjModel.Gen.projections.stere.s01

/-! # `stere`, `ups` on the ellipsoid, polar aspects: conformality -/

namespace ProjModel.Gen.projections.stere

open Real LemmasB projmath Filter Topology

namespace FlatEllJ5

/-- Derivative of the series kept by `projmath.atanh` under `0.1`. -/
private theorem hasDerivAt_atanh {y : ℝ} (h : |y| < 1 / 10) :
    HasDerivAt (fun y : ℝ => Gen.projmath.atanh y) ((1 - y ^ 20) / (1 - y ^ 2)) y := by
  set P : ℝ → ℝ := fun x => x + x^3/3 + x^5/5 + x^7/7 + x^9/9 + x^11/11 + x^13/13 + x^15/15 + x^17/17 + x^19/19 with hP
  have hpoly : HasDerivAt P (1 + y^2 + y^4 + y^6 + y^8 + y^10 + y^12 + y^14 + y^16 + y^18) y := by
    have p : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (y ^ n) y := by
      intro n
      have := (hasDerivAt_pow (n + 1) y).div_const ((n : ℝ) + 1)
      refine this.congr_deriv ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    have := ((((((((((hasDerivAt_id y).add (p 2)).add (p 4)).add (p 6)).add (p 8)).add (p 10)).add (p 12)).add (p 14)).add (p 16)).add (p 18))
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv rfl
    simp only [hP, Pi.add_apply, id]
    norm_num
  have hev : (fun y : ℝ => Gen.projmath.atanh y) =ᶠ[𝓝 y] P := by
    have : ∀ᶠ z : ℝ in 𝓝 y, |z| < 1 / 10 :=
      (continuous_abs.tendsto y).eventually (gt_mem_nhds h)
    filter_upwards [this] with z hz
    have hs : Gen.projmath.atanh z =
        z * (z * z) * Gen.fmath.estrin9 (z * z) (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 9) + z := by
      unfold Gen.projmath.atanh Gen.fmath.atanh_small
      rw [limit_real]
      num_goal
      rw [ite_eq_left hz, Option.getD_some]
    rw [hs, estrin_atanh]
    simp only [hP]
    ring
  refine (hpoly.congr_of_eventuallyEq hev).congr_deriv ?_
  have : 1 - y ^ 2 ≠ 0 := by
    have := abs_lt.mp h
    nlinarith
  field_simp
  ring

/-- `d ln tsfn / dφ`. -/
private noncomputable def dlt (e φ : ℝ) : ℝ :=
  -(1 - e ^ 2 + e ^ 2 * cos φ ^ 2 * (e * sin φ) ^ 20) / (cos φ * (1 - (e * sin φ) ^ 2))

private theorem abs_es_lt {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) : |e * sin φ| < 1 / 10 := by
  rw [abs_mul, abs_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one φ)) h1

private theorem hasDerivAt_tsfn {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) (h : |φ| < π / 2) :
    HasDerivAt (fun p => Gen.projmath.tsfn p (sin p) e) (Gen.projmath.tsfn φ (sin φ) e * dlt e φ) φ := by
  have hc := cos_pos' h
  have hs := abs_lt.mp (abs_sin_lt_one h)
  have hx := abs_es_lt (φ := φ) h0 h1
  have hev : (fun p => Gen.projmath.tsfn p (sin p) e) =ᶠ[𝓝 φ]
      fun p => exp (e * Gen.projmath.atanh (e * sin p) - artanh (sin p)) := by
    have : ∀ᶠ z : ℝ in 𝓝 φ, |z| < π / 2 := (continuous_abs.tendsto φ).eventually (gt_mem_nhds h)
    filter_upwards [this] with z hz
    rw [tsfn_eq hz, tan_quarter hz, ← exp_add]
    ring_nf
  have hA := (hasDerivAt_atanh hx).comp φ ((hasDerivAt_sin φ).const_mul e)
  have hB := (hasDerivAt_artanh (abs_sin_lt_one h)).comp φ (hasDerivAt_sin φ)
  have := ((hA.const_mul e).sub hB).exp
  refine (this.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show Gen.projmath.tsfn φ (sin φ) e = exp (e * Gen.projmath.atanh (e * sin φ) - artanh (sin φ)) from
    hev.self_of_nhds]
  simp only [Function.comp_apply, Pi.sub_apply]
  congr 1
  unfold dlt
  have h2 : 1 - sin φ ^ 2 = cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  have h3 : 1 - (e * sin φ) ^ 2 ≠ 0 := by
    have := abs_lt.mp hx
    nlinarith
  have h4 : cos φ ≠ 0 := hc.ne'
  generalize hw : (e * sin φ) ^ 20 = w
  rw [h2]
  have h5 : 1 - e ^ 2 * sin φ ^ 2 ≠ 0 := by rwa [mul_pow] at h3
  rw [mul_pow]
  field_simp
  rw [show cos φ ^ 2 = 1 - sin φ ^ 2 by linarith [sin_sq_add_cos_sq φ]]
  ring

noncomputable def ex (o : Stere ℝ) (lam phi : ℝ) : ℝ := ((Stere.forward_ellipsoid o lam phi).toOption.getD (0, 0)).1
noncomputable def ey (o : Stere ℝ) (lam phi : ℝ) : ℝ := ((Stere.forward_ellipsoid o lam phi).toOption.getD (0, 0)).2

private theorem forward_north (o : Stere ℝ) (hm : o.mode = .North) (lam phi : ℝ) (h : |phi| < π / 2 - 1e-15) :
    ex o lam phi = o.akm1 * Gen.projmath.tsfn phi (sin phi) o.e * sin lam ∧
    ey o lam phi = -(o.akm1 * Gen.projmath.tsfn phi (sin phi) o.e * cos lam) := by
  have far : ¬ |phi - π / 2| < 1e-15 := by
    have := abs_lt.mp h
    rw [abs_of_nonpos (by linarith)]
    linarith
  have e : Stere.forward_ellipsoid o lam phi =
      .ok (o.akm1 * Gen.projmath.tsfn phi (sin phi) o.e * sin lam,
        -(o.akm1 * Gen.projmath.tsfn phi (sin phi) o.e) * cos lam) := by
    unfold Stere.forward_ellipsoid
    simp only [hm]
    num_goal
    try simp only [fracPi2_real, show (1.0e-15 : ℝ) = 1e-15 by norm_num, reduceCtorEq, ite_false, Bool.false_eq_true]
    rw [ite_eq_right far]
  unfold ex ey
  rw [e]
  exact ⟨rfl, by show -_ * cos lam = _; ring⟩

private theorem forward_south (o : Stere ℝ) (hm : o.mode = .South) (lam phi : ℝ) (h : |phi| < π / 2 - 1e-15) :
    ex o lam phi = o.akm1 * Gen.projmath.tsfn (-phi) (sin (-phi)) o.e * sin lam ∧
    ey o lam phi = o.akm1 * Gen.projmath.tsfn (-phi) (sin (-phi)) o.e * cos lam := by
  have far : ¬ |-phi - π / 2| < 1e-15 := by
    have := abs_lt.mp h
    rw [abs_of_nonpos (by linarith)]
    linarith
  have e : Stere.forward_ellipsoid o lam phi =
      .ok (o.akm1 * Gen.projmath.tsfn (-phi) (sin (-phi)) o.e * sin lam,
        -(o.akm1 * Gen.projmath.tsfn (-phi) (sin (-phi)) o.e) * -cos lam) := by
    rw [sin_neg]
    unfold Stere.forward_ellipsoid
    simp only [hm]
    num_goal
    try simp only [fracPi2_real, show (1.0e-15 : ℝ) = 1e-15 by norm_num, reduceCtorEq, ite_false, ite_true,
      Bool.false_eq_true]
    rw [ite_eq_right far]
  unfold ex ey
  rw [e]
  exact ⟨rfl, by show -_ * -cos lam = _; ring⟩

/-- The scales from the radius `r` and its derivative `r * dlt`. -/
private theorem scales (e phi r : ℝ) (h0 : 0 ≤ e) (h1 : e < 1 / 10) (h : |phi| < π / 2) (hr : 0 < r) :
    ∃ d, 0 ≤ d ∧ d ≤ e ^ 22 / (1 - e ^ 2) ∧ dlt e phi < 0 ∧
      r * -dlt e phi * (√(1 - (e * sin phi) ^ 2) ^ 3 / (1 - e ^ 2)) =
        r * (√(1 - (e * sin phi) ^ 2) / cos phi) * (1 + d) := by
  have hc := cos_pos' h
  have hx := abs_lt.mp (abs_es_lt (φ := phi) h0 h1)
  have hW : 0 < 1 - (e * sin phi) ^ 2 := by nlinarith
  have he : 0 < 1 - e ^ 2 := by nlinarith
  refine ⟨e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 / (1 - e ^ 2), div_nonneg (by positivity) he.le, ?_, ?_, ?_⟩
  · refine div_le_div_of_nonneg_right ?_ he.le
    have hs : (e * sin phi) ^ 20 ≤ e ^ 20 := by
      rw [mul_pow]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← (show Even 20 by decide).pow_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
    have hcc : cos phi ^ 2 ≤ 1 := cos_sq_le_one phi
    calc e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 ≤ e ^ 2 * 1 * e ^ 20 := by gcongr
      _ = e ^ 22 := by ring
  · have hnum : 0 < 1 - e ^ 2 + e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 := by
      have : 0 ≤ e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 := by positivity
      linarith
    unfold dlt
    rw [neg_div]
    exact neg_neg_of_pos (div_pos hnum (mul_pos hc hW))
  · have h3 : √(1 - (e * sin phi) ^ 2) ^ 3 = √(1 - (e * sin phi) ^ 2) * (1 - (e * sin phi) ^ 2) := by
      rw [pow_succ, sq_sqrt hW.le, mul_comm]
    rw [h3]
    unfold dlt
    generalize √(1 - (e * sin phi) ^ 2) = s
    generalize (e * sin phi) ^ 20 = w
    have h4 := hW.ne'
    have h5 := he.ne'
    have h6 := hc.ne'
    generalize (e * sin phi) ^ 2 = z at h4 ⊢
    field_simp

end FlatEllJ5

open FlatEllJ5

/-- **North polar stereographic on the ellipsoid: conformal.** `k` is the parallel scale; the meridian scale is
`k (1 + d)`, `0 ≤ d ≤ e^22 / (1 - e²)`. -/
theorem Stere.flat_ell_north_conformal (o : Stere ℝ) (hm : o.mode = .North) (hk : 0 < o.akm1) (h0 : 0 ≤ o.e)
    (h1 : o.e < 1 / 10) (lam phi : ℝ) (h : |phi| < π / 2 - 1e-15) :
    ∃ ux uy vx vy k d : ℝ,
      HasDerivAt (fun l => ex o l phi) ux lam ∧ HasDerivAt (fun l => ey o l phi) uy lam ∧
      HasDerivAt (fun p => ex o lam p) vx phi ∧ HasDerivAt (fun p => ey o lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧ 0 ≤ d ∧ d ≤ o.e ^ 22 / (1 - o.e ^ 2) ∧
      k = o.akm1 * Gen.projmath.tsfn phi (sin phi) o.e * (√(1 - (o.e * sin phi) ^ 2) / cos phi) ∧
      √(ux ^ 2 + uy ^ 2) = k * (cos phi / √(1 - (o.e * sin phi) ^ 2)) ∧
      √(vx ^ 2 + vy ^ 2) * (√(1 - (o.e * sin phi) ^ 2) ^ 3 / (1 - o.e ^ 2)) = k * (1 + d) := by
  have h' : |phi| < π / 2 := lt_trans h (by norm_num)
  have hc := cos_pos' h'
  have hx := abs_lt.mp (abs_es_lt (φ := phi) h0 h1)
  have hs : 0 < √(1 - (o.e * sin phi) ^ 2) := sqrt_pos.mpr (by nlinarith)
  have hsl := sin_sq_add_cos_sq lam
  have ht := lcc.tsfn_pos (e := o.e) h'
  set r := o.akm1 * Gen.projmath.tsfn phi (sin phi) o.e with hr
  have hr0 : 0 < r := mul_pos hk ht
  have dr : HasDerivAt (fun p => o.akm1 * Gen.projmath.tsfn p (sin p) o.e) (r * dlt o.e phi) phi := by
    refine ((hasDerivAt_tsfn h0 h1 h').const_mul o.akm1).congr_deriv ?_
    rw [hr]; ring
  obtain ⟨d, d0, d1, dneg, hsc⟩ := scales o.e phi r h0 h1 h' hr0
  have hev : ∀ᶠ p in 𝓝 phi, |p| < π / 2 - 1e-15 := (continuous_abs.tendsto phi).eventually (gt_mem_nhds h)
  have fx : (fun l => ex o l phi) = fun l => r * sin l := funext fun l => (forward_north o hm l phi h).1
  have fy : (fun l => ey o l phi) = fun l => -(r * cos l) := funext fun l => (forward_north o hm l phi h).2
  refine ⟨r * cos lam, r * sin lam, r * dlt o.e phi * sin lam, -(r * dlt o.e phi * cos lam), _, d,
    ?_, ?_, ?_, ?_, by ring, ?_, d0, d1, rfl, ?_, ?_⟩
  · rw [fx]; exact (hasDerivAt_sin lam).const_mul _
  · rw [fy]; exact (((hasDerivAt_cos lam).const_mul r).neg).congr_deriv (by ring)
  · refine (dr.mul_const (sin lam)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_north o hm lam p hp).1
  · refine ((dr.mul_const (cos lam)).neg).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_north o hm lam p hp).2
  · have : r * cos lam * -(r * dlt o.e phi * cos lam) - r * sin lam * (r * dlt o.e phi * sin lam) =
        r ^ 2 * -dlt o.e phi := by
      linear_combination (-(r ^ 2 * dlt o.e phi)) * hsl
    rw [this]
    exact mul_pos (pow_pos hr0 2) (neg_pos.mpr dneg)
  · rw [show (r * cos lam) ^ 2 + (r * sin lam) ^ 2 = r ^ 2 by linear_combination r ^ 2 * hsl, sqrt_sq hr0.le]
    field_simp
    exact (div_self (by rw [← mul_pow]; exact hs.ne')).symm
  · rw [show (r * dlt o.e phi * sin lam) ^ 2 + (-(r * dlt o.e phi * cos lam)) ^ 2 = (r * -dlt o.e phi) ^ 2 by
      linear_combination (r * dlt o.e phi) ^ 2 * hsl, sqrt_sq (mul_nonneg hr0.le (neg_pos.mpr dneg).le)]
    exact hsc

/-- **South polar stereographic on the ellipsoid: conformal**, the mirror of the north one. -/
theorem Stere.flat_ell_south_conformal (o : Stere ℝ) (hm : o.mode = .South) (hk : 0 < o.akm1) (h0 : 0 ≤ o.e)
    (h1 : o.e < 1 / 10) (lam phi : ℝ) (h : |phi| < π / 2 - 1e-15) :
    ∃ ux uy vx vy k d : ℝ,
      HasDerivAt (fun l => ex o l phi) ux lam ∧ HasDerivAt (fun l => ey o l phi) uy lam ∧
      HasDerivAt (fun p => ex o lam p) vx phi ∧ HasDerivAt (fun p => ey o lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧ 0 ≤ d ∧ d ≤ o.e ^ 22 / (1 - o.e ^ 2) ∧
      k = o.akm1 * Gen.projmath.tsfn (-phi) (sin (-phi)) o.e * (√(1 - (o.e * sin phi) ^ 2) / cos phi) ∧
      √(ux ^ 2 + uy ^ 2) = k * (cos phi / √(1 - (o.e * sin phi) ^ 2)) ∧
      √(vx ^ 2 + vy ^ 2) * (√(1 - (o.e * sin phi) ^ 2) ^ 3 / (1 - o.e ^ 2)) = k * (1 + d) := by
  have h' : |phi| < π / 2 := lt_trans h (by norm_num)
  have h'' : |-phi| < π / 2 := by rwa [abs_neg]
  have hc := cos_pos' h'
  have hx := abs_lt.mp (abs_es_lt (φ := phi) h0 h1)
  have hs : 0 < √(1 - (o.e * sin phi) ^ 2) := sqrt_pos.mpr (by nlinarith)
  have hsl := sin_sq_add_cos_sq lam
  have ht := lcc.tsfn_pos (e := o.e) h''
  set r := o.akm1 * Gen.projmath.tsfn (-phi) (sin (-phi)) o.e with hr
  have hr0 : 0 < r := mul_pos hk ht
  have hd : dlt o.e (-phi) = dlt o.e phi := by
    unfold dlt
    rw [cos_neg, sin_neg, mul_neg, neg_sq, (show Even 20 by decide).neg_pow]
  have dr : HasDerivAt (fun p => o.akm1 * Gen.projmath.tsfn (-p) (sin (-p)) o.e) (-(r * dlt o.e phi)) phi := by
    have := ((hasDerivAt_tsfn h0 h1 h'').comp phi (hasDerivAt_neg phi)).const_mul o.akm1
    refine this.congr_deriv ?_
    rw [hr, hd]; ring
  obtain ⟨d, d0, d1, dneg, hsc⟩ := scales o.e phi r h0 h1 h' hr0
  have hev : ∀ᶠ p in 𝓝 phi, |p| < π / 2 - 1e-15 := (continuous_abs.tendsto phi).eventually (gt_mem_nhds h)
  have fx : (fun l => ex o l phi) = fun l => r * sin l := funext fun l => (forward_south o hm l phi h).1
  have fy : (fun l => ey o l phi) = fun l => r * cos l := funext fun l => (forward_south o hm l phi h).2
  refine ⟨r * cos lam, -(r * sin lam), -(r * dlt o.e phi) * sin lam, -(r * dlt o.e phi) * cos lam, _, d,
    ?_, ?_, ?_, ?_, by ring, ?_, d0, d1, rfl, ?_, ?_⟩
  · rw [fx]; exact (hasDerivAt_sin lam).const_mul _
  · rw [fy]; exact ((hasDerivAt_cos lam).const_mul r).congr_deriv (by ring)
  · refine (dr.mul_const (sin lam)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_south o hm lam p hp).1
  · refine (dr.mul_const (cos lam)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (forward_south o hm lam p hp).2
  · have : r * cos lam * (-(r * dlt o.e phi) * cos lam) - -(r * sin lam) * (-(r * dlt o.e phi) * sin lam) =
        r ^ 2 * -dlt o.e phi := by
      linear_combination (-(r ^ 2 * dlt o.e phi)) * hsl
    rw [this]
    exact mul_pos (pow_pos hr0 2) (neg_pos.mpr dneg)
  · rw [show (r * cos lam) ^ 2 + (-(r * sin lam)) ^ 2 = r ^ 2 by linear_combination r ^ 2 * hsl, sqrt_sq hr0.le]
    field_simp
    exact (div_self (by rw [← mul_pow]; exact hs.ne')).symm
  · rw [show (-(r * dlt o.e phi) * sin lam) ^ 2 + (-(r * dlt o.e phi) * cos lam) ^ 2 = (r * -dlt o.e phi) ^ 2 by
      linear_combination (r * dlt o.e phi) ^ 2 * hsl, sqrt_sq (mul_nonneg hr0.le (neg_pos.mpr dneg).le)]
    exact hsc

end ProjModel.Gen.projections.stere
