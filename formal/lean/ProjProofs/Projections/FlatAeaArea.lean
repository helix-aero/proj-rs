import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.aea.s01

/-! # `aea` on the ellipsoid: the generated forward step preserves areas

The derivative of the generated `authalic_q`, then the Jacobian determinant of the Albers forward step against the area
element of the ellipsoid. The only loss is what the cut series of `atanh` leaves: `e^20 / 2`. -/

namespace ProjModel.Gen.projections.aea

open Real LemmasB projmath Filter Topology

namespace FlatJ5

theorem hasDerivAt_atanh {y : ℝ} (h : |y| < 1 / 10) :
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
noncomputable def element (e phi : ℝ) : ℝ := (1 - e ^ 2) * cos phi / (1 - (e * sin phi) ^ 2) ^ 2

/-- The share of the area the cut series loses. -/
noncomputable def loss (e phi : ℝ) : ℝ := (e * sin phi) ^ 20 * (1 - (e * sin phi) ^ 2) / 2

theorem small {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) : |e * sin φ| < 1 / 10 := by
  rw [abs_mul, abs_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one φ)) h1

theorem hasDerivAt_q {e phi : ℝ} (h0 : 1e-7 ≤ e) (h1 : e < 1 / 10) :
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

end FlatJ5

open FlatJ5

noncomputable def Aea.flatX (o : Aea ℝ) (lam phi : ℝ) : ℝ := ((Aea.forward o lam phi).toOption.getD (0, 0)).1
noncomputable def Aea.flatY (o : Aea ℝ) (lam phi : ℝ) : ℝ := ((Aea.forward o lam phi).toOption.getD (0, 0)).2

/-- **Albers on the ellipsoid is equal-area.** With `dd = 1 / n` (what `build` stores), `1e-7 ≤ e < 0.1` and a
positive radicand, the Jacobian determinant of the generated forward step is the area element of the ellipsoid times
`1 - δ`, where `0 ≤ δ ≤ e^20 / 2`. -/
theorem Aea.flat_equal_area (o : Aea ℝ) (hn : o.cone_n ≠ 0) (hd : o.dd = 1 / o.cone_n) (hs : o.ellips = true)
    (h0 : 1e-7 ≤ o.e) (h1 : o.e < 1 / 10) (hoe : o.one_es = 1 - o.e ^ 2) (lam phi : ℝ)
    (hr : 0 < o.c - o.cone_n * Gen.projmath.authalic_q (sin phi) o.e o.one_es) :
    ∃ xl yl xp yp d : ℝ,
      HasDerivAt (fun l => Aea.flatX o l phi) xl lam ∧ HasDerivAt (fun l => Aea.flatY o l phi) yl lam ∧
      HasDerivAt (fun p => Aea.flatX o lam p) xp phi ∧ HasDerivAt (fun p => Aea.flatY o lam p) yp phi ∧
      0 ≤ d ∧ d ≤ o.e ^ 20 / 2 ∧
      xl * yp - yl * xp = element o.e phi * (1 - d) := by
  have he0 : (0 : ℝ) ≤ o.e := le_trans (by norm_num) h0
  set rad : ℝ → ℝ := fun p => o.c - o.cone_n * Gen.projmath.authalic_q (sin p) o.e (1 - o.e ^ 2) with hrad
  have hr' : 0 < rad phi := by rw [hrad]; rw [hoe] at hr; exact hr
  have formula : ∀ l p, 0 < rad p →
      Aea.flatX o l p = o.dd * √(rad p) * sin (l * o.cone_n) ∧
      Aea.flatY o l p = o.rho0 - o.dd * √(rad p) * cos (l * o.cone_n) := by
    intro l p hp
    have e : Aea.forward o l p =
        .ok (o.dd * √(rad p) * sin (l * o.cone_n), o.rho0 - o.dd * √(rad p) * cos (l * o.cone_n)) := by
      unfold Aea.forward
      simp only [hs, ite_true, hoe]
      num_goal
      rw [ite_eq_right (not_lt.mpr hp.le)]
    unfold Aea.flatX Aea.flatY
    rw [e]
    exact ⟨rfl, rfl⟩
  have hq := hasDerivAt_q (phi := phi) h0 h1
  have hR : HasDerivAt rad (-(o.cone_n * (2 * (element o.e phi * (1 - loss o.e phi))))) phi :=
    (hq.const_mul o.cone_n).const_sub o.c
  have hev : ∀ᶠ p in 𝓝 phi, 0 < rad p := hR.continuousAt.eventually (lt_mem_nhds hr')
  have hS := hR.sqrt hr'.ne'
  have hl : HasDerivAt (fun l : ℝ => l * o.cone_n) o.cone_n lam := by
    simpa using (hasDerivAt_id lam).mul_const o.cone_n
  set S := √(rad phi) with hSd
  have hSpos : 0 < S := sqrt_pos.mpr hr'
  set E := element o.e phi * (1 - loss o.e phi) with hE
  refine ⟨o.dd * S * (cos (lam * o.cone_n) * o.cone_n), o.dd * S * (sin (lam * o.cone_n) * o.cone_n),
    o.dd * (-(o.cone_n * (2 * E)) / (2 * S)) * sin (lam * o.cone_n),
    -(o.dd * (-(o.cone_n * (2 * E)) / (2 * S)) * cos (lam * o.cone_n)), loss o.e phi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun l => Aea.flatX o l phi) = fun l => o.dd * S * sin (l * o.cone_n) from
      funext fun l => (formula l phi hr').1]
    exact hl.sin.const_mul _
  · rw [show (fun l => Aea.flatY o l phi) = fun l => o.rho0 - o.dd * S * cos (l * o.cone_n) from
      funext fun l => (formula l phi hr').2]
    exact ((hl.cos.const_mul (o.dd * S)).const_sub o.rho0).congr_deriv (by ring)
  · refine ((hS.const_mul o.dd).mul_const (sin (lam * o.cone_n))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (formula lam p hp).1
  · refine (((hS.const_mul o.dd).mul_const (cos (lam * o.cone_n))).const_sub o.rho0).congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp using (formula lam p hp).2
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
  · have key : o.dd * S * (cos (lam * o.cone_n) * o.cone_n) *
          -(o.dd * (-(o.cone_n * (2 * E)) / (2 * S)) * cos (lam * o.cone_n)) -
        o.dd * S * (sin (lam * o.cone_n) * o.cone_n) *
          (o.dd * (-(o.cone_n * (2 * E)) / (2 * S)) * sin (lam * o.cone_n)) =
        (o.dd * o.cone_n) ^ 2 * E *
          (sin (lam * o.cone_n) ^ 2 + cos (lam * o.cone_n) ^ 2) := by
      have := hSpos.ne'
      field_simp
      ring
    have hdn : o.dd * o.cone_n = 1 := by rw [hd]; field_simp
    rw [key, sin_sq_add_cos_sq, hdn]
    ring

end ProjModel.Gen.projections.aea
