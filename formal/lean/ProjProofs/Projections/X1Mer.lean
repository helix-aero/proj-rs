import ProjProofs.LemmasB
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.bonne.s01

/-! # `sinu` and `bonne` on the ellipsoid: every region keeps the area it has on the ellipsoid

`Faithful f D e d`: on `D` (longitude, latitude) the map `f` answers, puts no two points at the same place, and the image of
every measurable region has the area of the region on the ellipsoid of eccentricity `e`, up to the relative error `d`. The
error is the one of the cut series of the meridian arc. -/

namespace ProjModel.X1Mer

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

end ProjModel.X1Mer

/-! ## The derivative of the program's meridian arc -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-- `clenshaw` sums `f₀ sin 2ζ + f₁ sin 4ζ + f₂ sin 6ζ + …`, whatever the number of coefficients. -/
theorem x1m_clenshaw_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    clenshaw (sin ζ) (cos ζ) f = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold clenshaw
  simp only [Id.run]
  num_goal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hx : 2 * (cos ζ - sin ζ) * (cos ζ + sin ζ) = 2 * cos (2 * ζ) := by
    rw [cos_two_mul]; linear_combination -2 * sin_sq_add_cos_sq ζ
  rw [hx]
  refine forIn_rule_id _ (fun n (b : ℝ × ℝ × ℤ) => 0 ≤ b.2.2 ∧ b.2.2 ≤ n ∧
      ∑ j ∈ Finset.Ico b.2.2.toNat f.size, f.getD j default * sin (2 * (j + 1) * ζ) =
        b.1 * sin (2 * (b.2.2 + 1) * ζ) - b.2.1 * sin (2 * b.2.2 * ζ) ∧ b.2.2.toNat ≤ f.size)
    (fun (b : ℝ × ℝ × ℤ) => 2 * sin ζ * cos ζ * b.1 = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ))
    ?_ ?_ ?_ _ _ ?_
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · cases h
    rename_i hk
    cases h
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨(k - 1).toNat, by omega⟩
    have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have e2 : ((m : ℤ) + 1 - 1).toNat = m := by omega
    rw [e1] at h3 h4
    refine ⟨by simp only; omega, by simp only; push_cast at h2; omega, ?_, by simp only; omega⟩
    simp only [e2, Rs.idx]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), h3]
    push_cast
    have t1 : sin (2 * ((m : ℝ) + 1 + 1) * ζ) = 2 * cos (2 * ζ) * sin (2 * ((m : ℝ) + 1) * ζ) - sin (2 * m * ζ) := by
      rw [show 2 * ((m : ℝ) + 1 + 1) * ζ = 2 * (m + 1) * ζ + 2 * ζ by ring,
        show 2 * (m : ℝ) * ζ = 2 * (m + 1) * ζ - 2 * ζ by ring, sin_add, sin_sub]
      ring
    rw [t1, show (m : ℝ) + 1 - 1 = m by ring]
    ring
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · rename_i hk
      cases h
      obtain rfl : k = 0 := by omega
      simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
      rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
    · cases h
  · rintro ⟨u0, u1, k⟩ ⟨h1, h2, h3, h4⟩
    try simp only at h1 h2 h3 h4
    obtain rfl : k = 0 := by push_cast at h2; omega
    simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
    rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
  · refine ⟨by simp, ?_, by simp, by simp⟩
    show (f.size : ℤ) ≤ _
    simp only [List.length_range', Rs.loopFuel] at *
    omega

/-- A latitude of `auxlat_convert`: `ζ + Σ fⱼ sin 2(j+1)ζ`. -/
theorem x1m_auxlat_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    auxlat_convert ζ f = ζ + ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold auxlat_convert auxlat_convert_sincos
  num_goal
  rw [x1m_clenshaw_eq ζ f hf]

/-- Every auxiliary latitude is odd, and fixes the equator and the poles exactly. -/
theorem x1m_polyval_0 (x : ℝ) (p : Array ℝ) :
    polyval x p 0 = Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 := ⟨999999, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1m_polyval_1 (x : ℝ) (p : Array ℝ) :
    polyval x p 1 = Rs.idx p 1 * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 := ⟨999998, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1m_polyval_2 (x : ℝ) (p : Array ℝ) :
    polyval x p 2 = (Rs.idx p 2 * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 := ⟨999997, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1m_polyval_3 (x : ℝ) (p : Array ℝ) :
    polyval x p 3 = ((Rs.idx p 3 * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 := ⟨999996, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

/-- The radius of the rectifying sphere, over the semi-major axis. -/
theorem x1m_rectifying_radius_eq (n : ℝ) :
    rectifying_radius n = (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n) := by
  unfold rectifying_radius
  simp only
  rw [x1m_polyval_3]
  num_goal
  have i0 : ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 0 = a ∧ Rs.idx #[a, b, c, d] 1 = b ∧ Rs.idx #[a, b, c, d] 2 = c ∧
      Rs.idx #[a, b, c, d] 3 = d := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  simp only [(i0 _ _ _ _).1, (i0 _ _ _ _).2.1, (i0 _ _ _ _).2.2.1, (i0 _ _ _ _).2.2.2]
  norm_num
  ring

theorem x1m_slice_idx (a : Array ℝ) (o : ℕ) (j : ℕ) (h : o + j < a.size) :
    Rs.idx (Rs.slice a o (Int.ofNat a.size)) j = Rs.idx a ((o + j : ℕ) : ℤ) := by
  unfold Rs.idx Rs.slice
  simp only [Int.toNat_natCast, Int.ofNat_eq_natCast]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract_of_lt (by omega)]
  simp [h]

set_option maxRecDepth 100000 in
/-- The twelve coefficients of the table that lead to the rectifying latitude. -/
theorem x1m_coeffs {α : Type} [Num α] :
    Rs.idx (COEFFS (α := α)) 54 = -3.0 / 2.0 ∧ Rs.idx (COEFFS (α := α)) 55 = 9.0 / 16.0 ∧
    Rs.idx (COEFFS (α := α)) 56 = -3.0 / 32.0 ∧ Rs.idx (COEFFS (α := α)) 57 = 15.0 / 16.0 ∧
    Rs.idx (COEFFS (α := α)) 58 = -15.0 / 32.0 ∧ Rs.idx (COEFFS (α := α)) 59 = 135.0 / 2048.0 ∧
    Rs.idx (COEFFS (α := α)) 60 = -35.0 / 48.0 ∧ Rs.idx (COEFFS (α := α)) 61 = 105.0 / 256.0 ∧
    Rs.idx (COEFFS (α := α)) 62 = 315.0 / 512.0 ∧ Rs.idx (COEFFS (α := α)) 63 = -189.0 / 512.0 ∧
    Rs.idx (COEFFS (α := α)) 64 = -693.0 / 1280.0 ∧ Rs.idx (COEFFS (α := α)) 65 = 1001.0 / 2048.0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

set_option maxRecDepth 100000 in
theorem x1m_unroll {β : Type} [Num β] (n : β) :
    let t := fun o : ℤ => Rs.slice (COEFFS (α := β)) o (Int.ofNat (COEFFS (α := β)).size)
    auxlat_coeffs n .Geographic .Rectifying = some #[n * polyval (n * n) (t 54) 2, n * n * polyval (n * n) (t 57) 2,
      n * n * n * polyval (n * n) (t 60) 1, n * n * n * n * polyval (n * n) (t 62) 1,
      n * n * n * n * n * polyval (n * n) (t 64) 0, n * n * n * n * n * n * polyval (n * n) (t 65) 0] := by
  have hk : AUX_NUMBER (α := β) * AuxLat.index (α := β) .Rectifying + AuxLat.index (α := β) .Geographic = 18 := rfl
  have h1 : Rs.idx (PTRS (α := β)) 18 = 54 := rfl
  have h2 : Rs.idx (PTRS (α := β)) (18 + 1) = 66 := rfl
  have hr : (Rs.rangeI 0 (Int.ofNat (Array.replicate (Int.toNat (ORDER (α := β))) (0.0 : β)).size)).toList =
      [0, 1, 2, 3, 4, 5] := by
    rw [Array.size_replicate, show Int.toNat (ORDER (α := β)) = 6 from rfl]
    simp [Rs.rangeI, List.range_succ]
  unfold auxlat_coeffs
  simp only [Id.run, bind, pure, hk, h1, h2, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil]
  rfl

set_option maxRecDepth 100000 in
/-- The coefficients that go from the geographic latitude to the rectifying one. -/
theorem x1m_to_mu_eq (n : ℝ) : auxlat_coeffs n .Geographic .Rectifying = some
    #[n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32))), n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048))),
      n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256)), n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512)), n ^ 5 * -(693 / 1280),
      n ^ 6 * (1001 / 2048)] := by
  have hs : ∀ {β : Type} [Num β], (COEFFS (α := β)).size = 150 := rfl
  have sl : ∀ (o j : ℕ) (v w : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v → v = w →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = w := by
    intro o j v w h hv hw; rw [x1m_slice_idx _ _ _ (by rw [hs]; exact h), hv, hw]
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := x1m_coeffs (α := ℝ)
  have c0 := sl 54 0 _ (-3 / 2) (by norm_num) g0 (by norm_num [ndiv, nneg])
  have c1 := sl 54 1 _ (9 / 16) (by norm_num) g1 (by norm_num [ndiv, nneg])
  have c2 := sl 54 2 _ (-3 / 32) (by norm_num) g2 (by norm_num [ndiv, nneg])
  have c3 := sl 57 0 _ (15 / 16) (by norm_num) g3 (by norm_num [ndiv, nneg])
  have c4 := sl 57 1 _ (-15 / 32) (by norm_num) g4 (by norm_num [ndiv, nneg])
  have c5 := sl 57 2 _ (135 / 2048) (by norm_num) g5 (by norm_num [ndiv, nneg])
  have c6 := sl 60 0 _ (-35 / 48) (by norm_num) g6 (by norm_num [ndiv, nneg])
  have c7 := sl 60 1 _ (105 / 256) (by norm_num) g7 (by norm_num [ndiv, nneg])
  have c8 := sl 62 0 _ (315 / 512) (by norm_num) g8 (by norm_num [ndiv, nneg])
  have c9 := sl 62 1 _ (-189 / 512) (by norm_num) g9 (by norm_num [ndiv, nneg])
  have c10 := sl 64 0 _ (-693 / 1280) (by norm_num) g10 (by norm_num [ndiv, nneg])
  have c11 := sl 65 0 _ (1001 / 2048) (by norm_num) g11 (by norm_num [ndiv, nneg])
  simp only [Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  rw [x1m_unroll]
  simp only [Int.ofNat_eq_natCast, x1m_polyval_0, x1m_polyval_1, x1m_polyval_2, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    c11, nmul]
  refine congrArg some (congrArg Array.mk ?_)
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring



/-- `Σ q nⁱ cʲ` over a list of `(q, i, j)`. -/
noncomputable def x1m_evalList (l : List (ℤ × ℕ × ℕ)) (n c : ℝ) : ℝ :=
  (l.map fun t => (t.1 : ℝ) * n ^ t.2.1 * c ^ t.2.2).sum

theorem x1m_evalList_bound (l : List (ℤ × ℕ × ℕ)) {n c : ℝ} (r : ℚ) (hr : 0 ≤ r) (hn : |n| ≤ r) (hc : |c| ≤ 1) :
    |x1m_evalList l n c| ≤ ((l.map fun t => |(t.1 : ℚ)| * r ^ t.2.1).sum : ℚ) := by
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  unfold x1m_evalList
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ (by simpa using ih))
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 := pow_le_one₀ (n := t.2.2) (abs_nonneg c) hc
    calc |(t.1 : ℝ)| * |n| ^ t.2.1 * |c| ^ t.2.2 ≤ |(t.1 : ℝ)| * (r : ℝ) ^ t.2.1 * 1 := by gcongr
      _ = _ := mul_one _

/-- The quotient by `n⁷` of `T² D³ - (1 - n²)⁴`, times `4294967296`; `T` is the series cut after `n⁶`. -/
def x1m_rest : List (ℤ × ℕ × ℕ) :=
  [(-459024629760, 0, 1), (3363496263680, 0, 3), (-6324876214272, 0, 5), (3454764318720, 0, 7),
  (-74826383360, 1, 0), (793226772480, 1, 2), (-14092861440, 1, 4), (-3658506829824, 1, 6),
  (3022918778880, 1, 8), (688536944640, 2, 1), (-4286914232320, 2, 3), (6448893394944, 2, 5),
  (-1541356388352, 2, 7), (-1343519457280, 2, 9), (121735479296, 3, 0), (-960327843840, 3, 2),
  (-2814545756160, 3, 4), (12444936175616, 3, 6), (-10138404519936, 3, 8), (1209167511552, 3, 10),
  (57378078720, 4, 1), (-2392766545920, 4, 3), (9657636618240, 4, 5), (-13418417356800, 4, 7),
  (7435863457792, 4, 9), (-1374053990400, 4, 11), (-13404995584, 5, 0), (-672934133760, 5, 2),
  (7461415157760, 5, 4), (-19742958026752, 5, 6), (20086203088896, 5, 8), (-8812970901504, 5, 10),
  (1763369287680, 5, 12), (-372957511680, 6, 1), (4801639219200, 6, 3), (-17122927312896, 6, 5),
  (27918361165824, 6, 7), (-24848298409984, 6, 9), (12100130832384, 6, 11), (-2441588244480, 6, 13),
  (-41422946304, 7, 0), (13454152826880, 7, 2), (-187836955361280, 7, 4), (1021339330674688, 7, 6),
  (-2701967600123904, 7, 8), (3718568491352064, 7, 10), (-2561741514866688, 7, 12), (698294237921280, 7, 14),
  (4131221667840, 8, 1), (-74293874524160, 8, 3), (381983586779136, 8, 5), (-468261493800960, 8, 7),
  (-1196148526153728, 8, 9), (3811706098679808, 8, 11), (-3669218813804544, 8, 13), (1210376679063552, 8, 15),
  (337406590976, 9, 0), (4766910382080, 9, 2), (-176643196846080, 9, 4), (1453036694142976, 9, 6),
  (-4883659521785856, 9, 8), (7884387328720896, 9, 10), (-6097378322939904, 9, 12), (1815565018595328, 9, 14),
  (3413995683840, 10, 1), (-84739704750080, 10, 3), (679336621375488, 10, 5), (-2311437850509312, 10, 7),
  (3802236400435200, 10, 9), (-2996317093625856, 10, 11), (907782509297664, 10, 13), (237582155776, 11, 0),
  (-7606621962240, 11, 2), (79751754547200, 11, 4), (-314018547892224, 11, 6), (566517175418880, 11, 8),
  (-476109707673600, 11, 10), (151297084882944, 11, 12)]

/-- `1 + n² + 2 n cos 2φ`. -/
def x1mD (n c : ℝ) : ℝ := 1 + n ^ 2 + 2 * n * c

/-- The derivative of the series of the meridian arc, times `1 + n`, as a polynomial in `n` and `c = cos 2φ`. -/
noncomputable def x1mP (n c : ℝ) : ℝ :=
  (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) *
    (1 + 2 * (n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32)))) * c +
      4 * (n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048)))) * (2 * c ^ 2 - 1) +
      6 * (n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256))) * (4 * c ^ 3 - 3 * c) +
      8 * (n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512))) * (8 * c ^ 4 - 8 * c ^ 2 + 1) +
      10 * (n ^ 5 * -(693 / 1280)) * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) +
      12 * (n ^ 6 * (1001 / 2048)) * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1))

/-- The quotient of `T - 1` by `n`, times `65536`. -/
def x1m_low : List (ℤ × ℕ × ℕ) :=
  [(-196608, 0, 1), (-229376, 1, 0), (491520, 1, 2), (884736, 2, 1), (-1146880, 2, 3), (385024, 3, 0),
  (-2703360, 3, 2), (2580480, 3, 4), (-2039808, 4, 1), (7454720, 4, 3), (-5677056, 4, 5), (-487424, 5, 0),
  (7802880, 5, 2), (-19353600, 5, 4), (12300288, 5, 6)]

/-- The quotient of `P - T` by `n⁷`, times `65536`. -/
def x1m_high : List (ℤ × ℕ × ℕ) :=
  [(-553728, 0, 1), (1917440, 0, 3), (-1419264, 0, 5), (-142800, 1, 0), (2083200, 1, 2), (-4959360, 1, 4),
  (3075072, 1, 6), (-31824, 2, 1), (116480, 2, 3), (-88704, 2, 5), (-7560, 3, 0), (121800, 3, 2),
  (-302400, 3, 4), (192192, 3, 6), (-8868, 4, 1), (30240, 4, 3), (-22176, 4, 5), (-2325, 5, 0), (33210, 5, 2),
  (-78120, 5, 4), (48048, 5, 6)]

theorem x1m_P_eq (n c : ℝ) : x1mP n c = 1 + n * (x1m_evalList x1m_low n c / 65536) + n ^ 7 * (x1m_evalList x1m_high n c / 65536) := by
  unfold x1mP x1m_evalList
  simp only [x1m_low, x1m_high, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem x1m_identity (n c : ℝ) : (1 + n * (x1m_evalList x1m_low n c / 65536)) ^ 2 * x1mD n c ^ 3 - (1 - n ^ 2) ^ 4 =
    n ^ 7 * (x1m_evalList x1m_rest n c / 4294967296) := by
  unfold x1mD x1m_evalList
  simp only [x1m_low, x1m_rest, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem x1m_bounds {n c : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (hc : |c| ≤ 1) :
    0.96 ≤ x1mP n c ∧ |x1mP n c ^ 2 * x1mD n c ^ 3 - (1 - n ^ 2) ^ 4| ≤ 3400 * n ^ 7 := by
  have hn : |n| ≤ ((1 / 100 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have hr : (0 : ℚ) ≤ 1 / 100 := by norm_num
  have bL := x1m_evalList_bound x1m_low (1 / 100) hr hn hc
  have bH := x1m_evalList_bound x1m_high (1 / 100) hr hn hc
  have bR := x1m_evalList_bound x1m_rest (1 / 100) hr hn hc
  have qL : (x1m_low.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 3.9 * 65536 := by decide +kernel
  have qH : (x1m_high.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 61.1 * 65536 := by decide +kernel
  have qR : (x1m_rest.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 3186 * 4294967296 := by decide +kernel
  have wL := bL.trans (Rat.cast_le.mpr qL)
  have wH := bH.trans (Rat.cast_le.mpr qH)
  have wR := bR.trans (Rat.cast_le.mpr qR)
  push_cast at wL wH wR
  have eL : |x1m_evalList x1m_low n c / 65536| ≤ 3.9 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 65536), div_le_iff₀ (by norm_num)]; exact wL
  have eH : |x1m_evalList x1m_high n c / 65536| ≤ 61.1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 65536), div_le_iff₀ (by norm_num)]; exact wH
  have eR : |x1m_evalList x1m_rest n c / 4294967296| ≤ 3186 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4294967296), div_le_iff₀ (by norm_num)]; exact wR
  have id := x1m_identity n c
  have pe := x1m_P_eq n c
  set L := x1m_evalList x1m_low n c / 65536
  set H := x1m_evalList x1m_high n c / 65536
  set R := x1m_evalList x1m_rest n c / 4294967296
  have h7 : 0 ≤ n ^ 7 := by positivity
  have h7' : n ^ 7 ≤ 1e-14 := (pow_le_pow_left₀ h0 h1 7).trans (by norm_num)
  have aL := abs_le.mp eL
  have aH := abs_le.mp eH
  have nL : |n * L| ≤ 0.039 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc n * |L| ≤ 1 / 100 * 3.9 := by gcongr
      _ = _ := by norm_num
  have nH : |n ^ 7 * H| ≤ 1e-10 := by
    rw [abs_mul, abs_of_nonneg h7]
    calc n ^ 7 * |H| ≤ 1e-14 * 61.1 := by gcongr
      _ ≤ _ := by norm_num
  have aL := abs_le.mp nL
  have aH := abs_le.mp nH
  constructor
  · rw [pe]; norm_num at aL aH ⊢; linarith
  · have dd : |x1mD n c ^ 3| ≤ 1.07 := by
      have c1 := abs_le.mp hc
      have d1 : 0 ≤ x1mD n c := by unfold x1mD; nlinarith
      have d2 : x1mD n c ≤ 1.0201 := by unfold x1mD; nlinarith
      rw [abs_of_nonneg (by positivity)]
      calc x1mD n c ^ 3 ≤ 1.0201 ^ 3 := by gcongr
        _ ≤ _ := by norm_num
    have t : |2 * (1 + n * L) + n ^ 7 * H| ≤ 2.08 := by rw [abs_le]; norm_num at aL aH ⊢; constructor <;> linarith
    have e : x1mP n c ^ 2 * x1mD n c ^ 3 - (1 - n ^ 2) ^ 4 = n ^ 7 * (R + H * (2 * (1 + n * L) + n ^ 7 * H) * x1mD n c ^ 3) := by
      rw [pe, mul_add, ← id]; ring
    rw [e, abs_mul, abs_of_nonneg h7, mul_comm]
    gcongr
    calc _ ≤ |R| + |H * (2 * (1 + n * L) + n ^ 7 * H) * x1mD n c ^ 3| := abs_add_le _ _
      _ = |R| + |H| * |2 * (1 + n * L) + n ^ 7 * H| * |x1mD n c ^ 3| := by rw [abs_mul, abs_mul]
      _ ≤ 3186 + 61.1 * 2.08 * 1.07 := by gcongr
      _ ≤ 3400 := by norm_num

/-- The derivative of the meridian arc of the ellipsoid by the latitude, over the semi-major axis:
`(1 - e²) / (1 - e² sin² φ)^(3/2)`, with `e² = 4 n / (1 + n)²`. -/
noncomputable def x1m_arcRate (n φ : ℝ) : ℝ := (1 - n) ^ 2 * (1 + n) / x1mD n (cos (2 * φ)) ^ (3 / 2 : ℝ)

theorem x1m_arcRate_eq {n : ℝ} (h0 : 0 ≤ n) (h1 : n < 1) (φ : ℝ) :
    x1m_arcRate n φ = (1 - 4 * n / (1 + n) ^ 2) / (1 - 4 * n / (1 + n) ^ 2 * sin φ ^ 2) ^ (3 / 2 : ℝ) := by
  have hn : 0 < 1 + n := by linarith
  have hs := sin_sq_add_cos_sq φ
  have e1 : 1 - 4 * n / (1 + n) ^ 2 * sin φ ^ 2 = x1mD n (cos (2 * φ)) / (1 + n) ^ 2 := by
    unfold x1mD
    rw [cos_two_mul]
    field_simp
    linear_combination -4 * n * hs
  have hD : 0 < x1mD n (cos (2 * φ)) := by
    unfold x1mD
    nlinarith [neg_one_le_cos (2 * φ), sq_nonneg (1 - n), pow_pos (sub_pos.mpr h1) 2]
  have e2 : ((1 + n) ^ 2) ^ (3 / 2 : ℝ) = (1 + n) ^ 3 := by
    rw [← rpow_natCast (1 + n) 2, ← rpow_mul hn.le, ← rpow_natCast (1 + n) 3]; norm_num
  unfold x1m_arcRate
  rw [e1, div_rpow hD.le (by positivity), e2]
  have : x1mD n (cos (2 * φ)) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem x1m_cos_multiples (x : ℝ) : cos (2 * x) = 2 * cos x ^ 2 - 1 ∧ cos (3 * x) = 4 * cos x ^ 3 - 3 * cos x ∧
    cos (4 * x) = 8 * cos x ^ 4 - 8 * cos x ^ 2 + 1 ∧ cos (5 * x) = 16 * cos x ^ 5 - 20 * cos x ^ 3 + 5 * cos x ∧
    cos (6 * x) = 32 * cos x ^ 6 - 48 * cos x ^ 4 + 18 * cos x ^ 2 - 1 := by
  have next : ∀ k : ℝ, cos ((k + 2) * x) = 2 * cos x * cos ((k + 1) * x) - cos (k * x) := by
    intro k
    rw [show (k + 2) * x = (k + 1) * x + x by ring, show k * x = (k + 1) * x - x by ring, cos_add, cos_sub]; ring
  have a := cos_two_mul x
  have b := cos_three_mul x
  have c := next 2
  have d := next 3
  have e := next 4
  norm_num at c d e
  rw [b, a] at c
  rw [c, b] at d
  rw [d, c] at e
  refine ⟨a, b, by rw [c]; ring, by rw [d]; ring, by rw [e]; ring⟩

/-- The derivative of `Meridian::forward` is the polynomial `x1mP / (1 + n)`. -/
theorem x1m_hasDerivAt_forward {n : ℝ} (_h1 : 1 + n ≠ 0) (φ : ℝ) :
    HasDerivAt (Meridian.forward (Meridian.new n)) (x1mP n (cos (2 * φ)) / (1 + n)) φ := by
  have hf : Meridian.forward (Meridian.new n) = fun φ => (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n) *
      (φ + (n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32))) * sin (2 * φ) +
        n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048))) * sin (4 * φ) +
        n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256)) * sin (6 * φ) + n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512)) * sin (8 * φ) +
        n ^ 5 * -(693 / 1280) * sin (10 * φ) + n ^ 6 * (1001 / 2048) * sin (12 * φ))) := by
    funext φ
    unfold Meridian.forward Meridian.new
    simp only [x1m_to_mu_eq, Option.getD_some, x1m_rectifying_radius_eq]
    num_goal
    rw [x1m_auxlat_eq _ _ (by simp [Rs.loopFuel])]
    simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Array.getD]
  have hs : ∀ k : ℝ, HasDerivAt (fun t => sin (k * t)) (k * cos (k * φ)) φ := by
    intro k
    have := ((hasDerivAt_id φ).const_mul k).sin
    simpa [mul_comm] using this
  rw [hf]
  have key := (((hasDerivAt_id φ).add (((((((hs 2).const_mul (n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32))))).add
    ((hs 4).const_mul (n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048)))))).add
    ((hs 6).const_mul (n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256))))).add
    ((hs 8).const_mul (n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512))))).add
    ((hs 10).const_mul (n ^ 5 * -(693 / 1280)))).add ((hs 12).const_mul (n ^ 6 * (1001 / 2048))))).const_mul
    ((1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n)))
  refine key.congr_deriv ?_
  obtain ⟨m2, m3, m4, m5, m6⟩ := x1m_cos_multiples (2 * φ)
  rw [show 4 * φ = 2 * (2 * φ) by ring, show 6 * φ = 3 * (2 * φ) by ring, show 8 * φ = 4 * (2 * φ) by ring,
    show 10 * φ = 5 * (2 * φ) by ring, show 12 * φ = 6 * (2 * φ) by ring, m2, m3, m4, m5, m6]
  unfold x1mP
  ring

/-- At every latitude, the derivative of the program's arc is that of the ellipsoid's to `1900 n⁷`. -/
theorem x1m_rate_near {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (φ : ℝ) :
    |x1mP n (cos (2 * φ)) / (1 + n) - x1m_arcRate n φ| ≤ 1900 * n ^ 7 := by
  obtain ⟨hP, hQ⟩ := x1m_bounds h0 h1 (abs_cos_le_one (2 * φ))
  unfold x1m_arcRate
  set c := cos (2 * φ) with hc
  have c1 := neg_one_le_cos (2 * φ)
  have c2 := cos_le_one (2 * φ)
  rw [← hc] at c1 c2
  have d1 : 0.98 ≤ x1mD n c := by unfold x1mD; nlinarith
  have d2 : x1mD n c ≤ 1.0201 := by unfold x1mD; nlinarith
  have hD : 0 < x1mD n c := by linarith
  set u := x1mD n c ^ (3 / 2 : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = x1mD n c ^ 3 := by
    rw [hu, ← rpow_natCast, ← rpow_mul hD.le, ← rpow_natCast]; norm_num
  have hu3 : 0.94 ≤ u ^ 2 := by
    rw [hu2]
    calc (0.94 : ℝ) ≤ 0.98 ^ 3 := by norm_num
      _ ≤ x1mD n c ^ 3 := by gcongr
  have hu4 : u ≤ 1.031 := by
    have : u ^ 2 ≤ 1.031 ^ 2 := by
      rw [hu2]
      calc x1mD n c ^ 3 ≤ 1.0201 ^ 3 := by gcongr
        _ ≤ 1.031 ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ hu0.le (by norm_num) two_ne_zero).mp this
  set R := (1 - n ^ 2) ^ 2 / u with hR
  have hRu : R * u = (1 - n ^ 2) ^ 2 := by rw [hR]; field_simp
  have hn2 : 0.9998 ≤ (1 - n ^ 2) ^ 2 := by nlinarith [sq_nonneg n]
  have hR1 : 0.969 ≤ R := by
    rw [hR, le_div_iff₀ hu0]; nlinarith
  have hn : 0 < 1 + n := by linarith
  have e1 : x1mP n c / (1 + n) - (1 - n) ^ 2 * (1 + n) / u = (x1mP n c - R) / (1 + n) := by
    rw [hR]; field_simp; ring
  rw [e1, abs_div, abs_of_pos hn]
  have e2 : (x1mP n c - R) * ((x1mP n c + R) * u ^ 2) = x1mP n c ^ 2 * x1mD n c ^ 3 - (1 - n ^ 2) ^ 4 := by
    rw [← hu2]; linear_combination -(R * u + (1 - n ^ 2) ^ 2) * hRu
  have e3 : 1.81 ≤ (x1mP n c + R) * u ^ 2 := by nlinarith
  have e4 : |x1mP n c - R| * ((x1mP n c + R) * u ^ 2) ≤ 3400 * n ^ 7 := by
    rw [← abs_of_pos (show 0 < (x1mP n c + R) * u ^ 2 by linarith), ← abs_mul, e2]; exact hQ
  have e5 : |x1mP n c - R| ≤ 1900 * n ^ 7 := by
    have h7 : 0 ≤ n ^ 7 := by positivity
    have := mul_le_mul_of_nonneg_left e3 (abs_nonneg (x1mP n c - R))
    linarith
  calc |x1mP n c - R| / (1 + n) ≤ |x1mP n c - R| / 1 := by gcongr; linarith
    _ ≤ 1900 * n ^ 7 := by rw [div_one]; exact e5

end ProjModel.Gen.projmath

namespace ProjModel.Gen.projections

open Real Set LemmasB X1Mer projmath

/-- What the program's meridian arc and the length of a degree of longitude make together: the area element, to `2000 n⁷`. -/
private theorem x1m_scale {n es : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (hes : es = 4 * n / (1 + n) ^ 2) {p : ℝ} (hp : |p| < π / 2) :
    0 < x1mP n (cos (2 * p)) / (1 + n) ∧ 0 < cos p / √(1 - es * sin p ^ 2) ∧ 0 < 1 - es * sin p ^ 2 ∧
      (1 - 2000 * n ^ 7) * element √es p ≤ cos p / √(1 - es * sin p ^ 2) * (x1mP n (cos (2 * p)) / (1 + n)) ∧
      cos p / √(1 - es * sin p ^ 2) * (x1mP n (cos (2 * p)) / (1 + n)) ≤ (1 + 2000 * n ^ 7) * element √es p := by
  have hn : 0 < 1 + n := by linarith
  have e0 : 0 ≤ es := by rw [hes]; positivity
  have e1 : es < 1 / 25 := by
    rw [hes, div_lt_iff₀ (by positivity)]; nlinarith
  have hs := sin_sq_le_one p
  have hD : 0 < 1 - es * sin p ^ 2 := by nlinarith [sq_nonneg (sin p)]
  have hD1 : 1 - es * sin p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin p)]
  have near := abs_le.mp (x1m_rate_near h0 h1 p)
  rw [x1m_arcRate_eq h0 (by linarith), ← hes] at near
  have r3 : (1 - es * sin p ^ 2) ^ (3 / 2 : ℝ) = (1 - es * sin p ^ 2) * √(1 - es * sin p ^ 2) := by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hD, rpow_one]
  set S := √(1 - es * sin p ^ 2) with hS
  have S0 : 0 < S := sqrt_pos.mpr hD
  have S1 : S ≤ 1 := by rw [hS]; exact sqrt_le_one.mpr hD1
  have SS : S * S = 1 - es * sin p ^ 2 := mul_self_sqrt hD.le
  rw [r3, ← SS] at near
  set A := (1 - es) / (S * S * S) with hA
  have A1 : 0.96 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    have : S * S * S ≤ 1 := by
      calc S * S * S ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    nlinarith
  have co := x1_cos hp
  have el : element √es p = cos p / S * A := by
    unfold element
    rw [mul_pow, sq_sqrt e0, ← SS, hA]
    field_simp
  have n7 : 0 ≤ n ^ 7 := by positivity
  have n7' : n ^ 7 ≤ 1e-14 := (pow_le_pow_left₀ h0 h1 7).trans (by norm_num)
  have w0 : 0 < cos p / S := by positivity
  have k : 1900 * n ^ 7 ≤ 2000 * n ^ 7 * A := by nlinarith
  refine ⟨by norm_num at n7' A1; linarith [near.1], w0, hD, ?_, ?_⟩
  · rw [el, mul_left_comm]; exact mul_le_mul_of_nonneg_left (by linarith [near.1]) w0.le
  · rw [el, mul_left_comm]; exact mul_le_mul_of_nonneg_left (by linarith [near.2]) w0.le

private theorem x1m_arc_inj {n es : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (hes : es = 4 * n / (1 + n) ^ 2) :
    InjOn (Meridian.forward (Meridian.new n)) {p | |p| < π / 2} := by
  have e : {p : ℝ | |p| < π / 2} = Ioo (-(π / 2)) (π / 2) := by
    ext p; simp only [mem_ofPred_eq, mem_Ioo, abs_lt]
  have d := fun p => x1m_hasDerivAt_forward (n := n) (by linarith) p
  rw [e]
  refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun p _ => (d p).continuousAt.continuousWithinAt) fun p hp => ?_).injOn
  rw [interior_Ioo] at hp
  rw [(d p).deriv]
  exact (x1m_scale h0 h1 hes (abs_lt.mpr hp)).1

/-- **`sinu` on the ellipsoid** (the grid of MODIS), for a third flattening `0 ≤ n ≤ 1/100`, with the constants that `build`
stores: no two points of the globe share a place, and every region has on the map the area that it has on the ellipsoid, to
`2000 n⁷` in relative value, under `1e-16` for the Earth. -/
theorem sphere2.x1_sinu_ellipsoid (n es : ℝ) (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (hes : es = 4 * n / (1 + n) ^ 2) :
    Faithful (sphere2.GnSinu.forward (⟨.Ellipsoid es (Meridian.new n)⟩ : sphere2.GnSinu ℝ)) {p | |p.2| < π / 2} √es (2000 * n ^ 7) := by
  have n7' : n ^ 7 ≤ 1e-14 := (pow_le_pow_left₀ h0 h1 7).trans (by norm_num)
  have dM := fun p => x1m_hasDerivAt_forward (n := n) (by linarith) p
  have sc := fun p (hp : |p| < π / 2) => x1m_scale h0 h1 hes hp
  have dw : ∀ p, |p| < π / 2 → DifferentiableAt ℝ (fun p => cos p / √(1 - es * sin p ^ 2)) p := fun p hp => by
    have hD := (sc p hp).2.2.1
    have a : DifferentiableAt ℝ (fun p => 1 - es * sin p ^ 2) p := by fun_prop
    exact differentiableAt_cos.fun_div (a.sqrt hD.ne') (sqrt_pos.mpr hD).ne'
  refine x1_faithful (fun p => (p.1 * (cos p.2 / √(1 - es * sin p.2 ^ 2)), Meridian.forward (Meridian.new n) p.2))
    (fun p => cos p.2 / √(1 - es * sin p.2 ^ 2)) (fun p => p.1 * deriv (fun p => cos p / √(1 - es * sin p ^ 2)) p.2) (fun _ => 0)
    (fun p => x1mP n (cos (2 * p.2)) / (1 + n)) (by positivity) (by norm_num at n7' ⊢; linarith) (fun p _ => ?_) ?_ (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_)
  · unfold sphere2.GnSinu.forward
    num_goal
    rw [show es * sin p.2 * sin p.2 = es * sin p.2 ^ 2 by ring, mul_div_assoc]
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    have e2 := x1m_arc_inj h0 h1 hes hp hq h.2
    refine Prod.ext ?_ e2
    have h1 := h.1
    rw [e2] at h1
    exact mul_right_cancel₀ (sc _ hq).2.1.ne' h1
  · refine (x1_total ?_ ?_ ((dw _ hp).hasDerivAt.const_mul p.1)).prodMk
      (x1_total ?_ (hasDerivAt_const p.1 (Meridian.forward (Meridian.new n) p.2)) (dM p.2))
    · exact (differentiableAt_fst (𝕜 := ℝ) (p := p)).fun_mul
        (DifferentiableAt.comp (g := fun p => cos p / √(1 - es * sin p ^ 2)) p (dw _ hp) differentiableAt_snd)
    · simpa using (hasDerivAt_id p.1).mul_const (cos p.2 / √(1 - es * sin p.2 ^ 2))
    · exact DifferentiableAt.comp (g := Meridian.forward (Meridian.new n)) p (dM _).differentiableAt differentiableAt_snd
  · obtain ⟨a, b, -, c, d⟩ := sc _ hp
    rw [mul_zero, sub_zero, abs_of_pos (mul_pos b a)]; exact c
  · obtain ⟨a, b, -, c, d⟩ := sc _ hp
    rw [mul_zero, sub_zero, abs_of_pos (mul_pos b a)]; exact d

/-- **`bonne` on the ellipsoid**, for a third flattening `0 ≤ n ≤ 1/100`, north or south: wherever the radius of the parallel on
the map is over `1e-10`, on the side of the standard parallel and not under the radius of the parallel on the ellipsoid (so
that the parallel does not close on itself), no two points share a place and every region has on the map the area that it has
on the ellipsoid, to `2000 n⁷` in relative value. -/
theorem bonne.x1_bonne_ellipsoid (o : bonne.Bonne ℝ) (n : ℝ) (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (hes : o.es = 4 * n / (1 + n) ^ 2)
    (hm : o.meridian = some (Meridian.new n)) :
    Faithful (bonne.Bonne.forward o) {p | |p.1| < π ∧ |p.2| < π / 2 ∧
      1.0e-10 < |o.am1 + o.m1 - Meridian.forward (Meridian.new n) p.2| ∧
      0 < o.phi1 * (o.am1 + o.m1 - Meridian.forward (Meridian.new n) p.2) ∧
      cos p.2 / √(1 - o.es * sin p.2 ^ 2) ≤ |o.am1 + o.m1 - Meridian.forward (Meridian.new n) p.2|} √o.es (2000 * n ^ 7) := by
  have n7' : n ^ 7 ≤ 1e-14 := (pow_le_pow_left₀ h0 h1 7).trans (by norm_num)
  have dM := fun p => x1m_hasDerivAt_forward (n := n) (by linarith) p
  have sc := fun p (hp : |p| < π / 2) => x1m_scale h0 h1 hes hp
  refine x1_pseudoconic (fun p => o.am1 + o.m1 - Meridian.forward (Meridian.new n) p) (fun p => cos p / √(1 - o.es * sin p ^ 2))
    (fun p => -(x1mP n (cos (2 * p)) / (1 + n))) o.am1 (by positivity) (by norm_num at n7' ⊢; linarith)
    (fun p hp => hp.1) (fun p hp => (sc _ hp.2.1).2.1) (fun p hp q hq => ?_) (fun p hp => hp.2.2.2.2)
    (fun p hp q hq e => x1m_arc_inj h0 h1 hes hp.2.1 hq.2.1 (by linarith)) (fun p hp => (dM _).const_sub _) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · have a := mul_pos hp.2.2.2.1 hq.2.2.2.1
    have b : 0 < o.phi1 ^ 2 := by
      have : o.phi1 ≠ 0 := fun h => by have := hp.2.2.2.1; rw [h, zero_mul] at this; exact lt_irrefl _ this
      positivity
    nlinarith
  · have hD := (sc _ hp.2.1).2.2.1
    have a : DifferentiableAt ℝ (fun p => 1 - o.es * sin p ^ 2) p.2 := by fun_prop
    exact differentiableAt_cos.fun_div (a.sqrt hD.ne') (sqrt_pos.mpr hD).ne'
  · obtain ⟨a, b, -, c, d⟩ := sc _ hp.2.1
    rw [mul_neg, abs_neg, abs_of_pos (mul_pos b a)]; exact c
  · obtain ⟨a, b, -, c, d⟩ := sc _ hp.2.1
    rw [mul_neg, abs_neg, abs_of_pos (mul_pos b a)]; exact d
  · have r0 : o.am1 + o.m1 - Meridian.forward (Meridian.new n) p.2 ≠ 0 := fun h => by
      have := hp.2.2.2.1; rw [h, mul_zero] at this; exact lt_irrefl _ this
    have hS := (sqrt_pos.mpr (sc _ hp.2.1).2.2.1).ne'
    unfold bonne.Bonne.forward bonne.EPS10
    simp only [hm]
    num_goal
    rw [ite_eq_right (not_le.mpr hp.2.2.1)]
    simp only [Option.isSome_some, ite_true]
    rw [show o.es * sin p.2 * sin p.2 = o.es * sin p.2 ^ 2 by ring,
      show cos p.2 * p.1 / ((o.am1 + o.m1 - Meridian.forward (Meridian.new n) p.2) * √(1 - o.es * sin p.2 ^ 2)) =
        p.1 * (cos p.2 / √(1 - o.es * sin p.2 ^ 2)) / (o.am1 + o.m1 - Meridian.forward (Meridian.new n) p.2) by field_simp]

end ProjModel.Gen.projections
