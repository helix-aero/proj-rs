import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.cea.s02
import ProjModel.Gen.projections.eqc.s02

/-! # `cea` on the ellipsoid is equal-area; `cea` and `eqc` are true to scale on the standard parallel as built -/

namespace ProjModel.Gen.projections.cea

open Real LemmasB projmath Filter Topology

namespace FlatCeaJ5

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

/-- The area element of the ellipsoid of unit semi-major axis: `M N cos φ`. -/
private noncomputable def element (e phi : ℝ) : ℝ := (1 - e ^ 2) * cos phi / (1 - (e * sin phi) ^ 2) ^ 2

/-- The share of the area the cut series loses. -/
private noncomputable def loss (e phi : ℝ) : ℝ := (e * sin phi) ^ 20 * (1 - (e * sin phi) ^ 2) / 2

private theorem small {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) : |e * sin φ| < 1 / 10 := by
  rw [abs_mul, abs_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one φ)) h1

private theorem hasDerivAt_q {e phi : ℝ} (h0 : 1e-7 ≤ e) (h1 : e < 1 / 10) :
    HasDerivAt (fun p => Gen.projmath.authalic_q (sin p) e (1 - e ^ 2))
      (2 * (element e phi * (1 - loss e phi))) phi := by
  have he0 : (0 : ℝ) ≤ e := le_trans (by norm_num) h0
  have hepos : 0 < e := lt_of_lt_of_le (by norm_num) h0
  have pos : ∀ p, 0 < 1 - (e * sin p) ^ 2 := fun p => by
    have := abs_lt.mp (small (φ := p) he0 h1)
    nlinarith
  have formula : ∀ p, Gen.projmath.authalic_q (sin p) e (1 - e ^ 2) =
      (1 - e ^ 2) * (sin p / (1 - (e * sin p) ^ 2) + Gen.projmath.atanh (e * sin p) / e) := by
    intro p
    unfold Gen.projmath.authalic_q
    simp only [Id.run]
    num_goal
    have a : e ≥ (1.0e-7 : ℝ) := by
      rw [show (1.0e-7 : ℝ) = 1e-7 by norm_num]; exact h0
    have b : ¬ 1 - e * sin p * (e * sin p) = 0 := by
      rw [← sq]; exact (pos p).ne'
    rw [ite_eq_left a, ite_eq_right b, ← sq]
  rw [show (fun p => Gen.projmath.authalic_q (sin p) e (1 - e ^ 2)) =
    fun p => (1 - e ^ 2) * (sin p / (1 - (e * sin p) ^ 2) + Gen.projmath.atanh (e * sin p) / e) from
    funext formula]
  have hx := (hasDerivAt_sin phi).const_mul e
  have hA := (hasDerivAt_sin phi).div ((hx.pow 2).const_sub 1) (pos phi).ne'
  have hB := ((hasDerivAt_atanh (small (φ := phi) he0 h1)).comp phi hx).div_const e
  refine ((hA.add hB).const_mul (1 - e ^ 2)).congr_deriv ?_
  unfold element loss
  have h2 := (pos phi).ne'
  have h3 : e ≠ 0 := hepos.ne'
  have h4 : 1 - e ^ 2 * sin phi ^ 2 ≠ 0 := by rw [← mul_pow]; exact h2
  generalize hw : (e * sin phi) ^ 20 = w
  simp only [Pi.pow_apply]
  rw [mul_pow]
  field_simp
  ring

end FlatCeaJ5

open FlatCeaJ5

/-- **Cylindrical equal-area on the ellipsoid** (`1e-7 ≤ e < 0.1`, `k0 ≠ 0`): `x` depends on the longitude alone,
`y` on the latitude alone, and the product of the two derivatives is the area element of the ellipsoid times `1 - δ`,
`0 ≤ δ ≤ e^20 / 2`. -/
theorem Cea.flat_equal_area (o : Cea ℝ) (hs : o.ellips = true) (h0 : 1e-7 ≤ o.e) (h1 : o.e < 1 / 10)
    (hoe : o.one_es = 1 - o.e ^ 2) (hk : o.k0 ≠ 0) (lam phi : ℝ) :
    ∃ X Y : ℝ → ℝ, ∃ yp d : ℝ,
      (∀ l p, Cea.forward o l p = .ok (X l, Y p)) ∧ HasDerivAt X o.k0 lam ∧ HasDerivAt Y yp phi ∧
      0 ≤ d ∧ d ≤ o.e ^ 20 / 2 ∧ o.k0 * yp = element o.e phi * (1 - d) := by
  have he0 : (0 : ℝ) ≤ o.e := le_trans (by norm_num) h0
  refine ⟨fun l => o.k0 * l, fun p => 1 / 2 * Gen.projmath.authalic_q (sin p) o.e o.one_es / o.k0,
    element o.e phi * (1 - loss o.e phi) / o.k0, loss o.e phi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l p
    unfold Cea.forward
    simp only [hs, ite_true]
    num_goal
    try simp only [show (0.5 : ℝ) = 1 / 2 by norm_num]
  · simpa using (hasDerivAt_id lam).const_mul o.k0
  · rw [hoe]
    refine (((hasDerivAt_q (phi := phi) h0 h1).const_mul (1 / 2)).div_const o.k0).congr_deriv ?_
    ring
  · have := abs_lt.mp (small (φ := phi) he0 h1)
    have h20 : 0 ≤ (o.e * sin phi) ^ 20 := by positivity
    exact div_nonneg (mul_nonneg h20 (by nlinarith)) (by norm_num)
  · have h20 : (o.e * sin phi) ^ 20 ≤ o.e ^ 20 := by
      rw [mul_pow]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← (show Even 20 by decide).pow_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
    have h21 : 0 ≤ (o.e * sin phi) ^ 20 := by positivity
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact le_trans (mul_le_of_le_one_right h21 (by nlinarith [sq_nonneg (o.e * sin phi)])) h20
  · field_simp

/-- `+proj=cea +lat_ts=t` as built: the stored `k0`, the easting per radian of longitude, is the radius of the parallel
`t` over `a`, `cos t / √(1 - es sin² t)` (`es = 0` on the sphere): true scale on the standard parallel. -/
theorem flat_build_true_scale (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (t : ℝ)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok (some t)) (ht : 0 ≤ cos t) :
    ∃ o : Cea ℝ, build "cea" params frame = .ok (some (Gen.engine.classic_step frame (Cea.toKernel o))) ∧
      o.k0 = cos t / √(1 - frame.earth.es * sin t ^ 2) := by
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, hr, Bind.bind, Except.bind, Pure.pure, Except.pure]
  num_goal
  simp only [not_lt.mpr ht, ite_false, Gen.ellipsoid.Ellipsoid.es']
  by_cases hes : frame.earth.es = 0
  · simp only [hes, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ?_⟩
    simp
  · simp only [hes, not_false_eq_true, decide_true, ite_true]
    refine ⟨_, rfl, ?_⟩
    show cos t / √(1 - frame.earth.es * sin t * sin t) = cos t / √(1 - frame.earth.es * sin t ^ 2)
    rw [show frame.earth.es * sin t * sin t = frame.earth.es * sin t ^ 2 by ring]

end ProjModel.Gen.projections.cea

namespace ProjModel.Gen.projections.eqc

open Real LemmasB

/-- `+proj=eqc +lat_ts=t` as built: the forward easting is `rc λ` with `rc` the radius of the parallel `t` over `a`,
`cos t / √(1 - es sin² t)`: true scale on the standard parallel, sphere and ellipsoid. -/
theorem flat_build_true_scale (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (t : ℝ)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok (some t)) (ht : 0 < cos t) :
    ∃ o : Eqc ℝ, build params frame = .ok (Gen.engine.classic_step frame (Eqc.toKernel o)) ∧
      o.rc = cos t / √(1 - frame.earth.es * sin t ^ 2) ∧
      ∀ lam phi, ∃ y, Eqc.forward o lam phi = .ok (cos t / √(1 - frame.earth.es * sin t ^ 2) * lam, y) := by
  have key : ∃ o : Eqc ℝ, build params frame = .ok (Gen.engine.classic_step frame (Eqc.toKernel o)) ∧
      o.rc = cos t / √(1 - frame.earth.es * sin t ^ 2) := by
    unfold build
    simp only [hr, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.getD_some]
    num_goal
    simp only [not_le.mpr ht, ite_false, Gen.ellipsoid.Ellipsoid.es']
    refine ⟨_, rfl, ?_⟩
    by_cases hes : frame.earth.es = 0
    · simp [hes]
    · simp only [hes, ite_false]
      show 1 / √(1 - frame.earth.es * sin t * sin t) * cos t = cos t / √(1 - frame.earth.es * sin t ^ 2)
      rw [show frame.earth.es * sin t * sin t = frame.earth.es * sin t ^ 2 by ring]
      ring
  obtain ⟨o, h1, h2⟩ := key
  exact ⟨o, h1, h2, fun lam phi => by rw [← h2]; exact ⟨_, rfl⟩⟩

end ProjModel.Gen.projections.eqc
