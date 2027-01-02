import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.lcca.s01
import ProjModel.Gen.projections.lcca.s02

/-! # `lcca`: a cone whose two scales part with the cube of the distance to the standard parallel -/

namespace ProjModel.X2Lcca

open Real LemmasB Filter Topology Gen.projmath Gen.projections.lcca

/-- Near `(lam, phi)` the kernel answers; there the images of the meridian and of the parallel are perpendicular, the
orientation is kept, and the scale is `k` along the parallel and `k (1 + d)` along the meridian (`d = 0`: exactly
conformal). `P` and `M` are the lengths on the ground of one radian of longitude and of one radian of latitude, in
semi-major axes. -/
def ConformalAt {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (P M lam phi k d : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (k * P) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (k * (1 + d) * M) ^ 2

theorem x2_of_cr {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {X Y : ℝ → ℝ → ℝ} {P M lam phi k d A B q : ℝ}
    (h : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2))
    (ux : HasDerivAt (fun l => X l phi) A lam) (uy : HasDerivAt (fun l => Y l phi) B lam)
    (vx : HasDerivAt (fun p => X lam p) (-(B * q)) phi) (vy : HasDerivAt (fun p => Y lam p) (A * q) phi)
    (hP : 0 < P) (hM : 0 < M) (hd : 0 < 1 + d) (hq : q = (1 + d) * M / P) (hk : 0 < k)
    (hn : A ^ 2 + B ^ 2 = (k * P) ^ 2) : ConformalAt f P M lam phi k d := by
  refine ⟨X, Y, h, _, _, _, _, ux, uy, vx, vy, by ring, ?_, hn, ?_⟩
  · have : A * (A * q) - B * -(B * q) = (A ^ 2 + B ^ 2) * q := by ring
    rw [this, hn, hq]
    positivity
  · have : (-(B * q)) ^ 2 + (A * q) ^ 2 = (A ^ 2 + B ^ 2) * q ^ 2 := by ring
    rw [this, hn, hq]
    field_simp


/-- **The Lambert conformal conic alternative, on any ellipsoid**: the images of the meridian and of the parallel are
exactly perpendicular. `μ` is the rate of the meridian distance of the program, `D` the distance from the standard parallel,
`r` the radius of the parallel on the map: the scale is `k0 r cone / P` along the parallel and `k0 (1 + 3 c D²) μ / M` along
the meridian. The parallel must lie on the origin's side of the apex. -/
theorem x2_lcca_scales (o : Lcca ℝ) (hk : 0 < o.k0) (hc : 0 ≤ o.c_coeff) (lam phi μ D r P M : ℝ) (hP : 0 < P) (hM : 0 < M)
    (hμ : HasDerivAt (Meridian.forward o.meridian) μ phi) (hμ0 : 0 < μ) (hD : D = Meridian.forward o.meridian phi - o.m0)
    (hr : r = o.r0 - D * (1 + D * D * o.c_coeff)) (side : 0 < r * o.cone) :
    ConformalAt (Lcca.forward o) P M lam phi (o.k0 * (r * o.cone) / P)
      ((1 + 3 * o.c_coeff * D ^ 2) * μ / M / (r * o.cone / P) - 1) := by
  have hF : 0 < 1 + 3 * o.c_coeff * D ^ 2 := by positivity
  have hl : HasDerivAt (fun l : ℝ => l * o.cone) o.cone lam := by simpa using (hasDerivAt_id lam).mul_const o.cone
  have dD : HasDerivAt (fun p => Meridian.forward o.meridian p - o.m0) μ phi := hμ.sub_const _
  have dr : HasDerivAt (fun p => o.r0 - (Meridian.forward o.meridian p - o.m0) *
      (1 + (Meridian.forward o.meridian p - o.m0) * (Meridian.forward o.meridian p - o.m0) * o.c_coeff))
      (-((1 + 3 * o.c_coeff * D ^ 2) * μ)) phi := by
    have := (dD.mul (((dD.mul dD).mul_const o.c_coeff).const_add 1)).const_sub o.r0
    simp only [Pi.mul_apply] at this
    refine this.congr_deriv ?_
    rw [← hD]
    ring
  refine x2_of_cr (X := fun l p => o.k0 * (o.r0 - (Meridian.forward o.meridian p - o.m0) *
      (1 + (Meridian.forward o.meridian p - o.m0) * (Meridian.forward o.meridian p - o.m0) * o.c_coeff)) * sin (l * o.cone))
    (Y := fun l p => o.k0 * (o.r0 - (o.r0 - (Meridian.forward o.meridian p - o.m0) *
      (1 + (Meridian.forward o.meridian p - o.m0) * (Meridian.forward o.meridian p - o.m0) * o.c_coeff)) * cos (l * o.cone)))
    (A := o.k0 * (r * o.cone) * cos (lam * o.cone)) (B := o.k0 * (r * o.cone) * sin (lam * o.cone))
    (q := (1 + 3 * o.c_coeff * D ^ 2) * μ / (r * o.cone))
    (Eventually.of_forall fun z => ?_) ?_ ?_ ?_ ?_ hP hM ?_ ?_ (by positivity) ?_
  · unfold Lcca.forward
    num_goal
  · rw [← hD, ← hr]
    exact (hl.sin.const_mul (o.k0 * r)).congr_deriv (by ring)
  · rw [← hD, ← hr]
    exact (((hl.cos.const_mul r).const_sub o.r0).const_mul o.k0).congr_deriv (by ring)
  · refine ((dr.const_mul o.k0).mul_const _).congr_deriv ?_
    have r1 : r ≠ 0 := left_ne_zero_of_mul side.ne'
    have r2 : o.cone ≠ 0 := right_ne_zero_of_mul side.ne'
    field_simp
  · refine (((dr.mul_const _).const_sub o.r0).const_mul o.k0).congr_deriv ?_
    have r1 : r ≠ 0 := left_ne_zero_of_mul side.ne'
    have r2 : o.cone ≠ 0 := right_ne_zero_of_mul side.ne'
    field_simp
  · rw [add_sub_cancel]; positivity
  · rw [add_sub_cancel]
    field_simp
  · rw [div_mul_cancel₀ _ hP.ne']
    linear_combination (o.k0 * (r * o.cone)) ^ 2 * sin_sq_add_cos_sq (lam * o.cone)

/-- **On the sphere the defect of `lcca` is of the third order**: within half a radian of the standard parallel `phi0` the
images are exactly perpendicular and the scales along the meridian and along the parallel differ by at most
`3/8 k0 |phi - phi0|³ / cos phi` (`6e-6 k0` at one degree and a half and the latitude 45). -/
theorem x2_lcca_sphere (o : Lcca ℝ) (hk : 0 < o.k0) (hm : ∀ p, Meridian.forward o.meridian p = p) (lam phi phi0 : ℝ)
    (h0 : o.m0 = phi0) (h1 : o.r0 = cos phi0 / sin phi0) (h2 : o.cone = sin phi0) (h3 : o.c_coeff = 1 / 6)
    (hs : sin phi0 ≠ 0) (h : |phi| < π / 2) (near : |phi - phi0| ≤ 1 / 2)
    (side : 0 < cos phi0 - sin phi0 * ((phi - phi0) + (phi - phi0) ^ 3 / 6)) :
    ∃ k d, 0 < k ∧ ConformalAt (Lcca.forward o) (cos phi) 1 lam phi k d ∧
      |k * (1 + d) - k| ≤ 3 / 8 * o.k0 * |phi - phi0| ^ 3 / cos phi := by
  have hc := cos_pos' h
  obtain ⟨D, hD⟩ : ∃ D, D = phi - phi0 := ⟨_, rfl⟩
  have hr : (o.r0 - D * (1 + D * D * o.c_coeff)) * o.cone = cos phi0 - sin phi0 * (D + D ^ 3 / 6) := by
    rw [h1, h2, h3]
    field_simp
  rw [← hD] at near side ⊢
  have key := x2_lcca_scales o hk (by rw [h3]; norm_num) lam phi 1 D _ (cos phi) 1 hc one_pos
    (by rw [show Meridian.forward o.meridian = id from funext hm]; exact hasDerivAt_id phi) one_pos
    (by rw [hm, h0, hD]) rfl (by rw [hr]; exact side)
  refine ⟨_, _, ?_, key, ?_⟩
  · rw [hr]; positivity
  · rw [add_sub_cancel, hr, h3]
    have e : o.k0 * (cos phi0 - sin phi0 * (D + D ^ 3 / 6)) / cos phi *
        ((1 + 3 * (1 / 6) * D ^ 2) * 1 / 1 / ((cos phi0 - sin phi0 * (D + D ^ 3 / 6)) / cos phi)) -
        o.k0 * (cos phi0 - sin phi0 * (D + D ^ 3 / 6)) / cos phi =
        o.k0 * ((1 + D ^ 2 / 2) * cos phi - (cos phi0 - sin phi0 * (D + D ^ 3 / 6))) / cos phi := by
      generalize cos phi0 - sin phi0 * (D + D ^ 3 / 6) = N at side
      have := side.ne'
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hc, abs_mul, abs_of_pos hk]
    refine div_le_div_of_nonneg_right ?_ hc.le
    have exp1 : (1 + D ^ 2 / 2) * cos phi - (cos phi0 - sin phi0 * (D + D ^ 3 / 6)) =
        cos phi0 * ((1 + D ^ 2 / 2) * cos D - 1) + sin phi0 * (D + D ^ 3 / 6 - (1 + D ^ 2 / 2) * sin D) := by
      rw [show phi = phi0 + D by rw [hD]; ring, cos_add]; ring
    have b1 := Real.cos_bound (x := D) (by linarith)
    have b2 := Real.sin_bound (x := D) (by linarith)
    have a0 := abs_nonneg D
    have D2 : D ^ 2 = |D| ^ 2 := (sq_abs D).symm
    have D2' : D ^ 2 ≤ 1 / 4 := by rw [D2]; nlinarith
    have T3 := pow_nonneg a0 3
    have T4 : |D| ^ 4 ≤ 1 / 2 * |D| ^ 3 := by nlinarith [pow_nonneg a0 3]
    have T5 : |D| ^ 5 ≤ 1 / 4 * |D| ^ 3 := by nlinarith [pow_nonneg a0 3, pow_nonneg a0 4]
    have w : 0 ≤ 1 + D ^ 2 / 2 ∧ 1 + D ^ 2 / 2 ≤ 9 / 8 := by constructor <;> nlinarith [sq_nonneg D]
    have m1 : |(1 + D ^ 2 / 2) * cos D - 1| ≤ 7 / 40 * |D| ^ 3 := by
      have : (1 + D ^ 2 / 2) * cos D - 1 = (1 + D ^ 2 / 2) * (cos D - (1 - D ^ 2 / 2)) - D ^ 4 / 4 := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg w.1, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : (1 + D ^ 2 / 2) * |cos D - (1 - D ^ 2 / 2)| ≤ 9 / 8 * (|D| ^ 4 * (5 / 96)) :=
        mul_le_mul w.2 b1 (abs_nonneg _) (by norm_num)
      linarith
    have m2 : |D + D ^ 3 / 6 - (1 + D ^ 2 / 2) * sin D| ≤ 1 / 5 * |D| ^ 3 := by
      have : D + D ^ 3 / 6 - (1 + D ^ 2 / 2) * sin D =
          -((1 + D ^ 2 / 2) * (sin D - (D - D ^ 3 / 6))) - D ^ 3 * (1 / 6 - D ^ 2 / 12) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg w.1, abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 / 6 - D ^ 2 / 12)]
      have : (1 + D ^ 2 / 2) * |sin D - (D - D ^ 3 / 6)| ≤ 9 / 8 * (|D| ^ 5 / 100) :=
        mul_le_mul w.2 b2 (abs_nonneg _) (by norm_num)
      have : |D| ^ 3 * (1 / 6 - D ^ 2 / 12) ≤ |D| ^ 3 * (1 / 6) := by gcongr; linarith [sq_nonneg D]
      linarith
    rw [exp1]
    have : |cos phi0 * ((1 + D ^ 2 / 2) * cos D - 1) + sin phi0 * (D + D ^ 3 / 6 - (1 + D ^ 2 / 2) * sin D)| ≤
        1 * (7 / 40 * |D| ^ 3) + 1 * (1 / 5 * |D| ^ 3) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (abs_cos_le_one _) m1 (abs_nonneg _) one_pos.le
      · rw [abs_mul]; exact mul_le_mul (abs_sin_le_one _) m2 (abs_nonneg _) one_pos.le
    calc o.k0 * _ ≤ o.k0 * (1 * (7 / 40 * |D| ^ 3) + 1 * (1 / 5 * |D| ^ 3)) := mul_le_mul_of_nonneg_left this hk.le
      _ = _ := by ring

end ProjModel.X2Lcca
