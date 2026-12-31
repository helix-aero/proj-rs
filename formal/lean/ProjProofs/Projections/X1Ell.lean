import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.cea.s01
import ProjModel.Gen.projections.aea.s01
import ProjModel.Gen.projections.sphere_ops.s01

/-! # Equal-area maps of the ellipsoid: every region keeps the area it has on the ellipsoid

`Faithful f D e d`: on `D` (longitude, latitude) the map `f` answers, puts no two points at the same place, and the image of
every measurable region has the area of the region on the ellipsoid of eccentricity `e`, up to the relative error `d`. -/

namespace ProjModel.X1Ell

open Real MeasureTheory Set LemmasB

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

/-- The derivative of a function of two variables from its two partial derivatives. -/
theorem x1_total {X : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {xl xp : ℝ} (d : DifferentiableAt ℝ X p)
    (hl : HasDerivAt (fun l => X (l, p.2)) xl p.1) (hp : HasDerivAt (fun q => X (p.1, q)) xp p.2) :
    HasFDerivAt X (xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := d.hasFDerivAt
  refine h.congr_fderiv ?_
  have c1 : HasDerivAt (fun l : ℝ => (l, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have c2 : HasDerivAt (fun q : ℝ => (p.1, q)) ((0 : ℝ), (1 : ℝ)) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  have e1 := (HasFDerivAt.comp_hasDerivAt (l := X) p.1 h c1).unique hl
  have e2 := (HasFDerivAt.comp_hasDerivAt (l := X) p.2 h c2).unique hp
  ext <;> simp [e1, e2]

/-- The area element of the ellipsoid of revolution of semi-major axis 1 and eccentricity `e`, in longitude and latitude:
the product of the two radii of curvature and of the cosine of the latitude. `e = 0` is the sphere. -/
noncomputable def element (e phi : ℝ) : ℝ := (1 - e ^ 2) * cos phi / (1 - (e * sin phi) ^ 2) ^ 2

/-- The area on that ellipsoid of a region given in longitude and latitude. -/
noncomputable def ellArea (e : ℝ) (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (element e p.2)

/-- `f` answers on `D`, puts no two points of `D` at the same place, and the image of every measurable region has the area that
the region has on the ellipsoid, up to the relative error `d`. -/
def Faithful {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (e d : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ D, f p.1 p.2 = .ok (F p)) ∧ InjOn F D ∧
    ∀ S ⊆ D, MeasurableSet S → ENNReal.ofReal (1 - d) * ellArea e S ≤ volume (F '' S) ∧
      volume (F '' S) ≤ ENNReal.ofReal (1 + d) * ellArea e S

theorem x1_cos {p : ℝ} (hp : |p| < π / 2) : 0 < cos p := cos_pos_of_mem_Ioo (abs_lt.mp hp)

theorem x1_den {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (p : ℝ) : 0 < 1 - (e * sin p) ^ 2 := by
  have h : |e * sin p| < 1 := by
    rw [abs_mul, abs_of_nonneg h0]; exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one p)) h1
  have := abs_lt.mp h; nlinarith

theorem x1_element_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) {p : ℝ} (hp : |p| < π / 2) : 0 < element e p := by
  have a := x1_den h0 h1 p
  have b := x1_cos hp
  have c : 0 < 1 - e ^ 2 := by nlinarith
  unfold element; positivity

theorem x1_faithful {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {D : Set (ℝ × ℝ)} {e d : ℝ} (F : ℝ × ℝ → ℝ × ℝ)
    (xl xp yl yp : ℝ × ℝ → ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (ok : ∀ p ∈ D, f p.1 p.2 = .ok (F p)) (inj : InjOn F D)
    (hF : ∀ p ∈ D, HasFDerivAt F
      ((xl p • ContinuousLinearMap.fst ℝ ℝ ℝ + xp p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl p • ContinuousLinearMap.fst ℝ ℝ ℝ + yp p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p)
    (lo : ∀ p ∈ D, (1 - d) * element e p.2 ≤ |xl p * yp p - xp p * yl p|)
    (hi : ∀ p ∈ D, |xl p * yp p - xp p * yl p| ≤ (1 + d) * element e p.2) : Faithful f D e d := by
  refine ⟨F, ok, inj, fun S hS mS => ?_⟩
  rw [x1_image F xl xp yl yp _ inj hF (fun _ _ => rfl) hS mS, ellArea, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · refine setLIntegral_mono' mS fun p hp => ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (lo p (hS hp))
  · refine setLIntegral_mono' mS fun p hp => ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hi p (hS hp))

/-- **The pseudoconic pattern**: parallels are arcs of circles of radius `r φ` around one centre, on which the longitude is
measured by arcs of length `w φ` per radian. `J` is what the two make: the area scale. -/
theorem x1_pseudoconic {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {D : Set (ℝ × ℝ)} {e d : ℝ} (r w r' : ℝ → ℝ) (y0 : ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hD : ∀ p ∈ D, |p.1| < π) (w0 : ∀ p ∈ D, 0 < w p.2) (sg : ∀ p ∈ D, ∀ q ∈ D, 0 < r p.2 * r q.2)
    (wr : ∀ p ∈ D, w p.2 ≤ |r p.2|) (ir : ∀ p ∈ D, ∀ q ∈ D, r p.2 = r q.2 → p.2 = q.2)
    (dr : ∀ p ∈ D, HasDerivAt r (r' p.2) p.2) (dw : ∀ p ∈ D, DifferentiableAt ℝ w p.2)
    (lo : ∀ p ∈ D, (1 - d) * element e p.2 ≤ |w p.2 * r' p.2|) (hi : ∀ p ∈ D, |w p.2 * r' p.2| ≤ (1 + d) * element e p.2)
    (ok : ∀ p ∈ D, f p.1 p.2 = .ok (r p.2 * sin (p.1 * w p.2 / r p.2), y0 - r p.2 * cos (p.1 * w p.2 / r p.2))) :
    Faithful f D e d := by
  have rn : ∀ p ∈ D, r p.2 ≠ 0 := fun p hp h => by have := sg p hp p hp; rw [h] at this; linarith
  have key : ∀ p ∈ D, ∃ xl yl xp yp : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => (r p.2 * sin (p.1 * w p.2 / r p.2), y0 - r p.2 * cos (p.1 * w p.2 / r p.2)))
        ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧ xl * yp - xp * yl = -(w p.2 * r' p.2) := by
    intro p hp
    have h2 := rn p hp
    have rq := dr p hp
    have wq := (dw p hp).hasDerivAt
    have dR : DifferentiableAt ℝ (fun p : ℝ × ℝ => r p.2) p := DifferentiableAt.comp (g := r) p rq.differentiableAt differentiableAt_snd
    have dW : DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.2) p := DifferentiableAt.comp (g := w) p (dw p hp) differentiableAt_snd
    have dA := ((differentiableAt_fst (𝕜 := ℝ) (p := p)).fun_mul dW).fun_mul (dR.fun_inv h2)
    simp only [← div_eq_mul_inv] at dA
    have al : HasDerivAt (fun l : ℝ => l * w p.2 / r p.2) (w p.2 / r p.2) p.1 := by
      simpa using ((hasDerivAt_id p.1).mul_const (w p.2)).div_const (r p.2)
    have ap : HasDerivAt (fun q : ℝ => p.1 * w q / r q) _ p.2 := (wq.const_mul p.1).div rq h2
    have yl : HasDerivAt (fun l : ℝ => y0 - r p.2 * cos (l * w p.2 / r p.2)) _ p.1 := (al.cos.const_mul (r p.2)).const_sub y0
    have xp : HasDerivAt (fun q : ℝ => r q * sin (p.1 * w q / r q)) _ p.2 := rq.mul ap.sin
    have yp : HasDerivAt (fun q : ℝ => y0 - r q * cos (p.1 * w q / r q)) _ p.2 := (rq.mul ap.cos).const_sub y0
    refine ⟨_, _, _, _, (x1_total (dR.mul dA.sin) (al.sin.const_mul (r p.2)) xp).prodMk
      (x1_total ((dR.mul dA.cos).const_sub _) yl yp), ?_⟩
    have py := sin_sq_add_cos_sq (p.1 * w p.2 / r p.2)
    generalize sin (p.1 * w p.2 / r p.2) = S at *
    generalize cos (p.1 * w p.2 / r p.2) = T at *
    generalize deriv w p.2 = W
    field_simp
    linear_combination (-(w p.2 * r p.2 * r' p.2)) * py
  choose! xl yl xp yp hF hJ using key
  refine x1_faithful _ xl xp yl yp hd hd1 ok ?_ hF (fun p hp => by rw [hJ p hp, abs_neg]; exact lo p hp)
    (fun p hp => by rw [hJ p hp, abs_neg]; exact hi p hp)
  intro p hp q hq h
  simp only [Prod.mk.injEq] at h
  have ang : ∀ p ∈ D, |p.1 * w p.2 / r p.2| < π := fun p hp => by
    rw [abs_div, abs_mul, abs_of_pos (w0 p hp), div_lt_iff₀ (abs_pos.mpr (rn p hp))]
    have h1 := hD p hp
    have h2 := wr p hp
    have h3 := w0 p hp
    calc |p.1| * w p.2 < π * w p.2 := by gcongr
      _ ≤ π * |r p.2| := by gcongr
  have a := abs_lt.mp (ang p hp)
  have b := abs_lt.mp (ang q hq)
  have py := sin_sq_add_cos_sq (p.1 * w p.2 / r p.2)
  have qy := sin_sq_add_cos_sq (q.1 * w q.2 / r q.2)
  have h2 : r p.2 * cos (p.1 * w p.2 / r p.2) = r q.2 * cos (q.1 * w q.2 / r q.2) := by linarith [h.2]
  have h1 := h.1
  have e2 : (r p.2 - r q.2) * (r p.2 + r q.2) = 0 := by
    linear_combination (-(r p.2) ^ 2) * py + (r q.2) ^ 2 * qy +
      (r p.2 * sin (p.1 * w p.2 / r p.2) + r q.2 * sin (q.1 * w q.2 / r q.2)) * h1 +
      (r p.2 * cos (p.1 * w p.2 / r p.2) + r q.2 * cos (q.1 * w q.2 / r q.2)) * h2
  have e3 : r p.2 = r q.2 := by
    rcases mul_eq_zero.mp e2 with h | h
    · linarith
    · have := sg p hp q hq
      rw [show r p.2 = -r q.2 by linarith] at this
      nlinarith [sq_nonneg (r q.2)]
  have e4 := ir p hp q hq e3
  rw [e3, e4] at h1 h2
  have s1 := mul_left_cancel₀ (rn q hq) h1
  have s2 := mul_left_cancel₀ (rn q hq) h2
  rw [e3, e4] at a
  have k1 := arg_of one_pos (one_mul _).symm (one_mul _).symm a.1 a.2.le
  have k2 := arg_of one_pos (one_mul _).symm (one_mul _).symm b.1 b.2.le
  rw [s1, s2, k2] at k1
  have := w0 q hq
  have := rn q hq
  refine Prod.ext ?_ e4
  field_simp at k1
  linarith

end ProjModel.X1Ell

namespace ProjModel.X1Ell

open Real LemmasB Filter Topology

private theorem x1_hasDerivAt_atanh {y : ℝ} (h : |y| < 1 / 10) :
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
      rw [Gen.projmath.limit_real]
      num_goal
      rw [ite_eq_left hz, Option.getD_some]
    rw [hs, Gen.projmath.estrin_atanh]
    simp only [hP]
    ring
  refine (hpoly.congr_of_eventuallyEq hev).congr_deriv ?_
  have : 1 - y ^ 2 ≠ 0 := by
    have := abs_lt.mp h
    nlinarith
  field_simp
  ring

/-- The share of the area the cut series loses. -/
noncomputable def loss (e phi : ℝ) : ℝ := (e * sin phi) ^ 20 * (1 - (e * sin phi) ^ 2) / 2

private theorem x1_small {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) : |e * sin φ| < 1 / 10 := by
  rw [abs_mul, abs_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one φ)) h1

private theorem x1_hasDerivAt_q {e phi : ℝ} (h0 : 1e-7 ≤ e) (h1 : e < 1 / 10) :
    HasDerivAt (fun p => Gen.projmath.authalic_q (sin p) e (1 - e ^ 2))
      (2 * (element e phi * (1 - loss e phi))) phi := by
  have he0 : (0 : ℝ) ≤ e := le_trans (by norm_num) h0
  have hepos : 0 < e := lt_of_lt_of_le (by norm_num) h0
  have pos : ∀ p, 0 < 1 - (e * sin p) ^ 2 := fun p => by
    have := abs_lt.mp (x1_small (φ := p) he0 h1)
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
  have hB := ((x1_hasDerivAt_atanh (x1_small (φ := phi) he0 h1)).comp phi hx).div_const e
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

theorem x1_loss {e p : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) : 0 ≤ loss e p ∧ loss e p ≤ 1e-20 := by
  have a := x1_den h0 (by linarith) p
  have h20 : (e * sin p) ^ 20 ≤ 1e-20 := by
    rw [← (show Even 20 by decide).pow_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (x1_small h0 h1).le 20).trans (by norm_num)
  have h21 : 0 ≤ (e * sin p) ^ 20 := by positivity
  unfold loss
  constructor
  · positivity
  · have : (e * sin p) ^ 20 * (1 - (e * sin p) ^ 2) ≤ (e * sin p) ^ 20 :=
      mul_le_of_le_one_right h21 (by linarith [sq_nonneg (e * sin p)])
    linarith

/-- The authalic function grows from pole to pole. -/
theorem x1_q_mono {e : ℝ} (h0 : 1e-7 ≤ e) (h1 : e < 1 / 10) :
    StrictMonoOn (fun p => Gen.projmath.authalic_q (sin p) e (1 - e ^ 2)) (Set.Icc (-(π / 2)) (π / 2)) := by
  have he : (0 : ℝ) ≤ e := le_trans (by norm_num) h0
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun p _ => (x1_hasDerivAt_q (phi := p) h0 h1).continuousAt.continuousWithinAt)
    fun p hp => ?_
  rw [interior_Icc] at hp
  rw [(x1_hasDerivAt_q (phi := p) h0 h1).deriv]
  have a := x1_element_pos he (by linarith) (abs_lt.mpr hp)
  have b := (x1_loss (p := p) he h1).2
  have : 0 < 1 - loss e p := by norm_num at b; linarith
  positivity

end ProjModel.X1Ell

namespace ProjModel.Gen.projections

open Real Set LemmasB X1Ell

/-- **`cea` on the sphere and on the ellipsoid**, any standard parallel but the poles (`k0 > 0`): no two points of the globe share a
place, and every region has on the map the area that it has on the ellipsoid, to `1e-20` in relative value. -/
theorem cea.x1_cea (o : cea.Cea ℝ) (hk : 0 < o.k0)
    (hm : (o.ellips = false ∧ o.e = 0) ∨ (o.ellips = true ∧ 1e-7 ≤ o.e ∧ o.e < 1 / 10 ∧ o.one_es = 1 - o.e ^ 2)) :
    Faithful (cea.Cea.forward o) {p | |p.2| < π / 2} o.e 1e-20 := by
  have go : ∀ (h h' : ℝ → ℝ), (∀ l p, cea.Cea.forward o l p = .ok (o.k0 * l, h p / o.k0)) → (∀ p, HasDerivAt h (h' p) p) →
      InjOn h {p | |p| < π / 2} → (∀ p, |p| < π / 2 → (1 - 1e-20) * element o.e p ≤ h' p ∧ h' p ≤ (1 + 1e-20) * element o.e p) →
      0 ≤ o.e → o.e < 1 → Faithful (cea.Cea.forward o) {p | |p.2| < π / 2} o.e 1e-20 := by
    intro h h' ok dh ih b e0 e1
    have ab : ∀ p : ℝ, |p| < π / 2 → |o.k0 * (h' p / o.k0) - 0 * 0| = h' p := fun p hp => by
      have h1 := (b p hp).1
      have h2 := x1_element_pos e0 e1 hp
      have h3 : 0 < (1 - 1e-20) * element o.e p := mul_pos (by norm_num) h2
      rw [mul_div_cancel₀ _ hk.ne', zero_mul, sub_zero, abs_of_pos (by linarith)]
    refine x1_faithful (fun p => (o.k0 * p.1, h p.2 / o.k0)) (fun _ => o.k0) (fun _ => 0) (fun _ => 0) (fun p => h' p.2 / o.k0)
      (by norm_num) (by norm_num) (fun p _ => ok _ _) ?_ (fun p _ => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · intro p hp q hq e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (mul_left_cancel₀ hk.ne' e.1) (ih hp hq (by have := e.2; field_simp at this; exact this))
    · refine (x1_total (by fun_prop) (by simpa using (hasDerivAt_id p.1).const_mul o.k0) (hasDerivAt_const p.2 (o.k0 * p.1))).prodMk
        (x1_total ?_ (hasDerivAt_const p.1 (h p.2 / o.k0)) ((dh p.2).div_const _))
      have d : DifferentiableAt ℝ (fun p : ℝ × ℝ => h p.2) p :=
        DifferentiableAt.comp (g := h) p (dh p.2).differentiableAt differentiableAt_snd
      simpa only [div_eq_mul_inv] using d.mul_const (o.k0)⁻¹
    · rw [ab _ hp]; exact (b _ hp).1
    · rw [ab _ hp]; exact (b _ hp).2
  rcases hm with ⟨hs, he⟩ | ⟨hs, h0, h1, hoe⟩
  · refine go sin cos (fun l p => ?_) hasDerivAt_sin (fun p hp q hq h => ?_) (fun p hp => ?_) he.ge (by rw [he]; norm_num)
    · unfold cea.Cea.forward; simp only [hs]; num_goal
    · exact injOn_sin ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩ h
    · have := x1_cos hp
      have e : element o.e p = cos p := by unfold element; rw [he]; simp
      rw [e]; constructor <;> nlinarith
  · have he0 : (0 : ℝ) ≤ o.e := le_trans (by norm_num) h0
    refine go (fun p => 1 / 2 * projmath.authalic_q (sin p) o.e (1 - o.e ^ 2)) _ (fun l p => ?_)
      (fun p => (x1_hasDerivAt_q (phi := p) h0 h1).const_mul (1 / 2)) (fun p hp q hq h => ?_) (fun p hp => ?_) he0 (by linarith)
    · unfold cea.Cea.forward; simp only [hs, hoe]; num_goal
    · exact (x1_q_mono h0 h1).injOn ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩
        (mul_left_cancel₀ (by norm_num) h)
    · have a := x1_element_pos he0 (by linarith) hp
      obtain ⟨b, c⟩ := x1_loss (p := p) he0 h1
      constructor <;> nlinarith

/-- **Albers (`aea`) and Lambert's conic (`leac`) on the sphere and on the ellipsoid**, `0 < |n| ≤ 1`, `dd = 1 / n` as `build`
stores it: where the radicand is positive (short of the apex), no two points share a place and every region has on the map
the area that it has on the ellipsoid, to `1e-20` in relative value. -/
theorem aea.x1_aea (o : aea.Aea ℝ) (hn : o.cone_n ≠ 0) (hn1 : |o.cone_n| ≤ 1) (hdd : o.dd = 1 / o.cone_n)
    (hm : (o.ellips = false ∧ o.e = 0 ∧ o.n2 = 2 * o.cone_n) ∨
      (o.ellips = true ∧ 1e-7 ≤ o.e ∧ o.e < 1 / 10 ∧ o.one_es = 1 - o.e ^ 2)) :
    Faithful (aea.Aea.forward o) {p | |p.1| < π ∧ |p.2| < π / 2 ∧
      0 < o.c - o.cone_n * (if o.ellips then projmath.authalic_q (sin p.2) o.e o.one_es else 2 * sin p.2)} o.e 1e-20 := by
  have go : ∀ (h h' : ℝ → ℝ),
      (∀ p, (if o.ellips then projmath.authalic_q (sin p) o.e o.one_es else 2 * sin p) = h p) → (∀ p, HasDerivAt h (2 * h' p) p) →
      InjOn h {p | |p| < π / 2} → (∀ p, |p| < π / 2 → (1 - 1e-20) * element o.e p ≤ h' p ∧ h' p ≤ (1 + 1e-20) * element o.e p) →
      0 ≤ o.e → o.e < 1 → (∀ l p, 0 < o.c - o.cone_n * h p → aea.Aea.forward o l p =
        .ok (o.dd * √(o.c - o.cone_n * h p) * sin (l * o.cone_n), o.rho0 - o.dd * √(o.c - o.cone_n * h p) * cos (l * o.cone_n))) →
      Faithful (aea.Aea.forward o) {p | |p.1| < π ∧ |p.2| < π / 2 ∧
        0 < o.c - o.cone_n * (if o.ellips then projmath.authalic_q (sin p.2) o.e o.one_es else 2 * sin p.2)} o.e 1e-20 := by
    intro h h' hh dh ih b e0 e1 ok
    simp only [hh]
    have rd : ∀ p, 0 < o.c - o.cone_n * h p → HasDerivAt (fun p => o.dd * √(o.c - o.cone_n * h p))
        (o.dd * (-(o.cone_n * (2 * h' p)) / (2 * √(o.c - o.cone_n * h p)))) p := fun p hp =>
      ((((dh p).const_mul o.cone_n).const_sub o.c).sqrt hp.ne').const_mul o.dd
    have hd0 : o.dd ≠ 0 := by rw [hdd]; exact one_div_ne_zero hn
    have hdn : o.dd * o.cone_n = 1 := by rw [hdd]; field_simp
    have hda : |o.dd| * |o.cone_n| = 1 := by rw [← abs_mul, hdn, abs_one]
    have J : ∀ p, 0 < o.c - o.cone_n * h p → |p| < π / 2 → |√(o.c - o.cone_n * h p) *
        (o.dd * (-(o.cone_n * (2 * h' p)) / (2 * √(o.c - o.cone_n * h p))))| = h' p := fun p hp hp' => by
      have s := sqrt_pos.mpr hp
      have h1 := (b p hp').1
      have h3 : 0 < (1 - 1e-20) * element o.e p := mul_pos (by norm_num) (x1_element_pos e0 e1 hp')
      rw [show √(o.c - o.cone_n * h p) * (o.dd * (-(o.cone_n * (2 * h' p)) / (2 * √(o.c - o.cone_n * h p)))) =
        -(o.dd * o.cone_n * h' p) by field_simp, hdn, abs_neg, one_mul, abs_of_pos (by linarith)]
    refine x1_pseudoconic (fun p => o.dd * √(o.c - o.cone_n * h p)) (fun p => √(o.c - o.cone_n * h p))
      (fun p => o.dd * (-(o.cone_n * (2 * h' p)) / (2 * √(o.c - o.cone_n * h p)))) o.rho0 (by norm_num)
      (by norm_num) (fun p hp => hp.1) (fun p hp => sqrt_pos.mpr hp.2.2) (fun p hp q hq => ?_) (fun p hp => ?_)
      (fun p hp q hq e => ?_) (fun p hp => rd _ hp.2.2) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · have := sqrt_pos.mpr hp.2.2
      have := sqrt_pos.mpr hq.2.2
      have : 0 < o.dd ^ 2 := by positivity
      rw [show o.dd * √(o.c - o.cone_n * h p.2) * (o.dd * √(o.c - o.cone_n * h q.2)) =
        o.dd ^ 2 * √(o.c - o.cone_n * h p.2) * √(o.c - o.cone_n * h q.2) by ring]
      positivity
    · rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      have : 1 ≤ |o.dd| := by nlinarith [abs_nonneg o.dd]
      exact le_mul_of_one_le_left (sqrt_nonneg _) this
    · have e1 := (sqrt_inj hp.2.2.le hq.2.2.le).mp (mul_left_cancel₀ hd0 e)
      exact ih hp.2.1 hq.2.1 (mul_left_cancel₀ hn (by linarith))
    · exact ((((dh p.2).const_mul o.cone_n).const_sub o.c).sqrt hp.2.2.ne').differentiableAt
    · rw [J _ hp.2.2 hp.2.1]; exact (b _ hp.2.1).1
    · rw [J _ hp.2.2 hp.2.1]; exact (b _ hp.2.1).2
    · have s := (sqrt_pos.mpr hp.2.2).ne'
      rw [ok _ _ hp.2.2, show p.1 * √(o.c - o.cone_n * h p.2) / (o.dd * √(o.c - o.cone_n * h p.2)) = p.1 * o.cone_n by
        field_simp; linear_combination -p.1 * hdn]
  rcases hm with ⟨hs, he, h2⟩ | ⟨hs, h0, h1, hoe⟩
  · refine go (fun p => 2 * sin p) cos (fun p => by rw [hs]; rfl) (fun p => (hasDerivAt_sin p).const_mul 2) (fun p hp q hq h => ?_)
      (fun p hp => ?_) he.ge (by rw [he]; norm_num) (fun l p hp => ?_)
    · exact injOn_sin ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩
        (mul_left_cancel₀ (by norm_num) h)
    · have := x1_cos hp
      have e : element o.e p = cos p := by unfold element; rw [he]; simp
      rw [e]; constructor <;> nlinarith
    · unfold aea.Aea.forward
      simp only [hs]
      num_goal
      rw [h2, show 2 * o.cone_n * sin p = o.cone_n * (2 * sin p) by ring, ite_eq_right (not_lt.mpr hp.le)]
  · have he0 : (0 : ℝ) ≤ o.e := le_trans (by norm_num) h0
    refine go (fun p => projmath.authalic_q (sin p) o.e (1 - o.e ^ 2)) _ (fun p => by rw [hs, hoe]; rfl)
      (fun p => x1_hasDerivAt_q (phi := p) h0 h1) (fun p hp q hq h => ?_) (fun p hp => ?_) he0 (by linarith) (fun l p hp => ?_)
    · exact (x1_q_mono h0 h1).injOn ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩ h
    · have a := x1_element_pos he0 (by linarith) hp
      obtain ⟨b, c⟩ := x1_loss (p := p) he0 h1
      constructor <;> nlinarith
    · unfold aea.Aea.forward
      simp only [hs, hoe]
      num_goal
      rw [ite_eq_right (not_lt.mpr hp.le)]

namespace sphere_ops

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

end sphere_ops

/-- The authalic function of the ellipsoid, over its value at the pole, stays between -1 and 1. -/
private theorem x1_q_lt {e : ℝ} (h0 : 1e-7 ≤ e) (h1 : e < 1 / 10) {p : ℝ} (hp : |p| < π / 2) :
    |projmath.authalic_q (sin p) e (1 - e ^ 2)| < projmath.authalic_q 1 e (1 - e ^ 2) := by
  have odd : ∀ p, projmath.authalic_q (sin (-p)) e (1 - e ^ 2) = -projmath.authalic_q (sin p) e (1 - e ^ 2) := by
    have d : ∀ p, HasDerivAt (fun p => projmath.authalic_q (sin p) e (1 - e ^ 2) + projmath.authalic_q (sin (-p)) e (1 - e ^ 2)) 0 p := by
      intro p
      have a := x1_hasDerivAt_q (phi := p) h0 h1
      have b := HasDerivAt.comp (h₂ := fun p => projmath.authalic_q (sin p) e (1 - e ^ 2)) p (x1_hasDerivAt_q (phi := -p) h0 h1) (hasDerivAt_neg p)
      refine (a.add b).congr_deriv ?_
      unfold element loss
      simp only [sin_neg, cos_neg, mul_neg, neg_sq, (show Even 20 by decide).neg_pow]
      ring
    have c := is_const_of_deriv_eq_zero (fun p => (d p).differentiableAt) (fun p => (d p).deriv)
    intro p
    have h := c p 0
    have z : projmath.authalic_q (0 : ℝ) e (1 - e ^ 2) = 0 := by
      unfold projmath.authalic_q
      simp only [Id.run]
      num_goal
      rw [mul_zero, projmath.atanh_zero]
      simp
    simp only [neg_zero, sin_zero, z, add_zero] at h
    linarith
  have hp' := abs_lt.mp hp
  have a := x1_q_mono h0 h1 ⟨hp'.1.le, hp'.2.le⟩ ⟨by linarith [pi_pos], le_rfl⟩ hp'.2
  have b := x1_q_mono h0 h1 ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hp'.1.le, hp'.2.le⟩ hp'.1
  simp only [odd, sin_pi_div_two] at a b
  exact abs_lt.mpr ⟨by linarith, a⟩

/-- **`eqearth` on the sphere and on the ellipsoid**, with the constants that `build` stores: no two points of the globe share a
place, and every region has on the map the area that it has on the ellipsoid, to `1e-20` in relative value. -/
theorem sphere_ops.x1_eqearth_ell (o : sphere_ops.EqEarth ℝ) (e n es : ℝ)
    (hm : (o.authalic = .Sphere ∧ o.rqda = 1 ∧ e = 0) ∨
      (1e-7 ≤ e ∧ e < 1 / 10 ∧ o.rqda = √(1 / 2 * projmath.authalic_q 1 e (1 - e ^ 2)) ∧
        o.authalic = .Ellipsoid (projmath.authalic_q 1 e (1 - e ^ 2)) n e es (1 - e ^ 2))) :
    Faithful (sphere_ops.EqEarth.forward o) {p | |p.2| < π / 2} e 1e-20 := by
  have m0 : 0 < √(3 : ℝ) / 2 := by positivity
  have m1 : √(3 : ℝ) / 2 ≤ 1 := by
    rw [div_le_one (by norm_num), sqrt_le_left (by norm_num)]; norm_num
  have go : ∀ (s s' : ℝ → ℝ), 0 < o.rqda → (∀ p, HasDerivAt s (s' p) p) → InjOn s {p | |p| < π / 2} →
      (∀ p, |p| < π / 2 → |s p| < 1) →
      (∀ p, |p| < π / 2 → (1 - 1e-20) * element e p ≤ o.rqda ^ 2 * s' p ∧ o.rqda ^ 2 * s' p ≤ (1 + 1e-20) * element e p) →
      0 ≤ e → e < 1 → (∀ l p, |p| < π / 2 → sphere_ops.EqEarth.forward o l p =
        .ok (l * (cos (arcsin (√3 / 2 * s p)) / (√3 / 2 * sphere_ops.P' (arcsin (√3 / 2 * s p))) * o.rqda),
          sphere_ops.P (arcsin (√3 / 2 * s p)) * o.rqda)) →
      Faithful (sphere_ops.EqEarth.forward o) {p | |p.2| < π / 2} e 1e-20 := by
    intro s s' hr ds is bs b e0 e1 ok
    have x1_small : ∀ p, |p| < π / 2 → |√3 / 2 * s p| < 1 := fun p hp => by
      rw [abs_mul, abs_of_pos m0]; nlinarith [bs p hp, abs_nonneg (s p)]
    have co : ∀ p, |p| < π / 2 → 0 < cos (arcsin (√3 / 2 * s p)) := fun p hp => cos_pos_of_mem_Ioo
      ⟨neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp (x1_small p hp)).1, arcsin_lt_pi_div_two.mpr (abs_lt.mp (x1_small p hp)).2⟩
    have pp : ∀ p, |p| < π / 2 → 0 < sphere_ops.P' (arcsin (√3 / 2 * s p)) := fun p hp => sphere_ops.x1_P'_pos
      (abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp (x1_small p hp)).1, arcsin_lt_pi_div_two.mpr (abs_lt.mp (x1_small p hp)).2⟩)
    have dt : ∀ p, |p| < π / 2 → HasDerivAt (fun p => arcsin (√3 / 2 * s p)) (√3 / 2 * s' p / cos (arcsin (√3 / 2 * s p))) p :=
      fun p hp => by
        have ha := abs_lt.mp (x1_small p hp)
        have d := HasDerivAt.comp (h₂ := arcsin) p (hasDerivAt_arcsin ha.1.ne' ha.2.ne) ((ds p).const_mul (√3 / 2))
        refine HasDerivAt.congr_deriv (f := fun p => arcsin (√3 / 2 * s p)) d ?_
        rw [cos_arcsin]; ring
    have dg := fun p hp => (((dt p hp).cos.div (((sphere_ops.x1_dP' _).comp p (dt p hp)).const_mul (√3 / 2))
      (mul_pos m0 (pp p hp)).ne').mul_const o.rqda)
    have dh := fun p hp => ((sphere_ops.x1_dP _).comp p (dt p hp)).mul_const o.rqda
    have J : ∀ p, |p| < π / 2 → |cos (arcsin (√3 / 2 * s p)) / (√3 / 2 * sphere_ops.P' (arcsin (√3 / 2 * s p))) * o.rqda *
        (sphere_ops.P' (arcsin (√3 / 2 * s p)) * (√3 / 2 * s' p / cos (arcsin (√3 / 2 * s p))) * o.rqda)| = o.rqda ^ 2 * s' p := by
      intro p hp
      have a := co p hp
      have a' := pp p hp
      have h1 := (b p hp).1
      have h3 : 0 < (1 - 1e-20) * element e p := mul_pos (by norm_num) (x1_element_pos e0 e1 hp)
      generalize cos (arcsin (√3 / 2 * s p)) = C at *
      generalize sphere_ops.P' (arcsin (√3 / 2 * s p)) = Q at *
      rw [show C / (√3 / 2 * Q) * o.rqda * (Q * (√3 / 2 * s' p / C) * o.rqda) = o.rqda ^ 2 * s' p by field_simp,
        abs_of_pos (by linarith)]
    refine x1_faithful (fun p => (p.1 * (cos (arcsin (√3 / 2 * s p.2)) / (√3 / 2 * sphere_ops.P' (arcsin (√3 / 2 * s p.2))) * o.rqda),
        sphere_ops.P (arcsin (√3 / 2 * s p.2)) * o.rqda))
      (fun p => cos (arcsin (√3 / 2 * s p.2)) / (√3 / 2 * sphere_ops.P' (arcsin (√3 / 2 * s p.2))) * o.rqda)
      (fun p => p.1 * deriv (fun p => cos (arcsin (√3 / 2 * s p)) / (√3 / 2 * sphere_ops.P' (arcsin (√3 / 2 * s p))) * o.rqda) p.2)
      (fun _ => 0) (fun p => sphere_ops.P' (arcsin (√3 / 2 * s p.2)) * (√3 / 2 * s' p.2 / cos (arcsin (√3 / 2 * s p.2))) * o.rqda)
      (by norm_num) (by norm_num) (fun p hp => ok _ _ hp) ?_ (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · intro p hp q hq h
      simp only [Prod.mk.injEq] at h
      have mono : StrictMonoOn sphere_ops.P (Ioo (-(π / 2)) (π / 2)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t _ => (sphere_ops.x1_dP t).continuousAt.continuousWithinAt) fun t ht => ?_
        rw [interior_Ioo] at ht
        rw [(sphere_ops.x1_dP t).deriv]
        exact sphere_ops.x1_P'_pos (abs_lt.mpr ht)
      have a := abs_lt.mp (x1_small _ hp)
      have a' := abs_lt.mp (x1_small _ hq)
      have e1 := mono.injOn ⟨neg_pi_div_two_lt_arcsin.mpr a.1, arcsin_lt_pi_div_two.mpr a.2⟩
        ⟨neg_pi_div_two_lt_arcsin.mpr a'.1, arcsin_lt_pi_div_two.mpr a'.2⟩ (mul_right_cancel₀ hr.ne' h.2)
      have e2 := is hp hq (mul_left_cancel₀ m0.ne' (injOn_arcsin ⟨a.1.le, a.2.le⟩ ⟨a'.1.le, a'.2.le⟩ e1))
      refine Prod.ext ?_ e2
      have h1 := h.1
      rw [e2] at h1
      exact mul_right_cancel₀ (mul_pos (div_pos (co _ hq) (mul_pos m0 (pp _ hq))) hr).ne' h1
    · have g1 := (dg _ hp).differentiableAt.hasDerivAt
      refine (x1_total ?_ ?_ (g1.const_mul p.1)).prodMk (x1_total ?_ (hasDerivAt_const p.1 (sphere_ops.P (arcsin (√3 / 2 * s p.2)) * o.rqda)) (dh _ hp))
      · exact (differentiableAt_fst (𝕜 := ℝ) (p := p)).fun_mul
          (DifferentiableAt.comp (g := fun p => cos (arcsin (√3 / 2 * s p)) / (√3 / 2 * sphere_ops.P' (arcsin (√3 / 2 * s p))) * o.rqda) p
            (dg _ hp).differentiableAt differentiableAt_snd)
      · simpa using (hasDerivAt_id p.1).mul_const (cos (arcsin (√3 / 2 * s p.2)) / (√3 / 2 * sphere_ops.P' (arcsin (√3 / 2 * s p.2))) * o.rqda)
      · exact DifferentiableAt.comp (g := fun p => sphere_ops.P (arcsin (√3 / 2 * s p)) * o.rqda) p (dh _ hp).differentiableAt differentiableAt_snd
    · rw [mul_zero, sub_zero, J _ hp]; exact (b _ hp).1
    · rw [mul_zero, sub_zero, J _ hp]; exact (b _ hp).2
  have fin : ∀ t : ℝ, t * ((1.340264 + -0.081106 * (t * t)) + t * t * (t * t) * (t * t) * (0.000893 + 0.003796 * (t * t))) = sphere_ops.P t ∧
      1.340264 + 3 * -0.081106 * (t * t) + t * t * (t * t) * (t * t) * (7.0 * 0.000893 + 9.0 * 0.003796 * (t * t)) = sphere_ops.P' t := fun t => by
    unfold sphere_ops.P sphere_ops.P'; constructor <;> norm_num <;> ring
  rcases hm with ⟨ha, hr, he⟩ | ⟨h0, h1, hr, ha⟩
  · refine go sin cos (by rw [hr]; exact one_pos) hasDerivAt_sin (fun p hp q hq h => ?_) (fun p hp => ?_) (fun p hp => ?_) he.ge
      (by rw [he]; norm_num) (fun l p hp => ?_)
    · exact injOn_sin ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩ h
    · exact not_le.mp (abs_sin_lt hp)
    · have := x1_cos hp
      have e : element e p = cos p := by unfold element; rw [he]; simp
      rw [e, hr]; constructor <;> nlinarith
    · unfold sphere_ops.EqEarth.forward sphere_ops.equal_earth_m sphere_ops.A1 sphere_ops.A2 sphere_ops.A3 sphere_ops.A4
      simp only [ha]
      num_goal
      simp only [show (3.0 : ℝ) = 3 by norm_num, (fin _).1, (fin _).2]
      congr 2; ring
  · have he0 : (0 : ℝ) ≤ e := le_trans (by norm_num) h0
    set Q := projmath.authalic_q 1 e (1 - e ^ 2) with hQ
    have Q0 : 0 < Q := lt_of_le_of_lt (abs_nonneg _) (x1_q_lt h0 h1 (p := 0) (by simp [pi_pos]))
    have r2 : o.rqda ^ 2 = 1 / 2 * Q := by rw [hr]; exact sq_sqrt (by positivity)
    refine go (fun p => projmath.authalic_q (sin p) e (1 - e ^ 2) / Q) _ (by rw [hr]; positivity)
      (fun p => (x1_hasDerivAt_q (phi := p) h0 h1).div_const Q) (fun p hp q hq h => ?_) (fun p hp => ?_) (fun p hp => ?_) he0 (by linarith)
      (fun l p hp => ?_)
    · exact (x1_q_mono h0 h1).injOn ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩
        (by have h : _ / Q = _ / Q := h; field_simp at h; exact h)
    · rw [abs_div, abs_of_pos Q0, div_lt_one Q0]; exact x1_q_lt h0 h1 hp
    · have a := x1_element_pos he0 (by linarith) hp
      obtain ⟨b, c⟩ := x1_loss (p := p) he0 h1
      rw [r2, show 1 / 2 * Q * (2 * (element e p * (1 - loss e p)) / Q) = element e p * (1 - loss e p) by field_simp]
      constructor <;> nlinarith
    · have lt : ¬ 1 < |projmath.authalic_q (sin p) e (1 - e ^ 2) / Q| := by
        rw [abs_div, abs_of_pos Q0, not_lt, div_le_one Q0]; exact (x1_q_lt h0 h1 hp).le
      unfold sphere_ops.EqEarth.forward sphere_ops.equal_earth_m sphere_ops.A1 sphere_ops.A2 sphere_ops.A3 sphere_ops.A4
      simp only [ha]
      num_goal
      rw [ite_eq_right lt]
      simp only [show (3.0 : ℝ) = 3 by norm_num, (fin _).1, (fin _).2]
      congr 2; ring

end ProjModel.Gen.projections
