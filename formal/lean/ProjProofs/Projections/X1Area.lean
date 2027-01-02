import ProjProofs.LemmasB
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.simple.s01
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.misc.s01
import ProjModel.Gen.projections.laea.s01
import ProjModel.Gen.projections.ocea.s02
import ProjModel.Gen.projections.bonne.s02

/-! # Azimuthal, transverse and pseudoconic maps of the sphere: every region keeps its area

`Keeps f D c`: on `D` (longitude, latitude) the map `f` answers, puts no two points at the same place, and the
image of every measurable region has `c` times the area of the region on the sphere of radius 1. -/

namespace ProjModel.X1Area

open Real MeasureTheory Set LemmasB

/-- The area on the unit sphere of a region given in longitude and latitude. -/
noncomputable def sphereArea (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (cos p.2)

/-- `f` answers on `D`, is injective there and multiplies the area of every region by `c`. -/
def Keeps {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ D, f p.1 p.2 = .ok (F p)) ∧ InjOn F D ∧
    ∀ S ⊆ D, MeasurableSet S → volume (F '' S) = ENNReal.ofReal c * sphereArea S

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

/-- The four derivatives of `f, g` at `(lam, phi)`, with Jacobian determinant `j`. -/
def Partials (f g : ℝ → ℝ → ℝ) (lam phi j : ℝ) : Prop :=
  ∃ xl yl xp yp : ℝ,
    HasDerivAt (fun l => f l phi) xl lam ∧ HasDerivAt (fun l => g l phi) yl lam ∧
    HasDerivAt (fun p => f lam p) xp phi ∧ HasDerivAt (fun p => g lam p) yp phi ∧ xl * yp - yl * xp = j

theorem x1_oblique (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (lam phi : ℝ)
    (hD : 0 < 1 + s * sin phi + c * cos phi * cos lam) :
    Partials (fun l p => √(2 / (1 + s * sin p + c * cos p * cos l)) * cos p * sin l)
      (fun l p => √(2 / (1 + s * sin p + c * cos p * cos l)) * (c * sin p - s * cos p * cos l)) lam phi (cos phi) := by
  have hsp := sin_sq_add_cos_sq phi
  have hsl := sin_sq_add_cos_sq lam
  have dDl : HasDerivAt (fun l => 1 + s * sin phi + c * cos phi * cos l) (c * cos phi * -sin lam) lam :=
    ((hasDerivAt_cos lam).const_mul (c * cos phi)).const_add _
  have dDp : HasDerivAt (fun p => 1 + s * sin p + c * cos p * cos lam)
      (s * cos phi + c * -sin phi * cos lam) phi :=
    (((hasDerivAt_sin phi).const_mul s).const_add 1).add (((hasDerivAt_cos phi).const_mul c).mul_const (cos lam))
  have h2D : 0 < 2 / (1 + s * sin phi + c * cos phi * cos lam) := by positivity
  have kl := ((hasDerivAt_const lam (2 : ℝ)).div dDl hD.ne').sqrt h2D.ne'
  have kp := ((hasDerivAt_const phi (2 : ℝ)).div dDp hD.ne').sqrt h2D.ne'
  simp only [Pi.div_apply, zero_mul, zero_sub] at kl kp
  have a := (kl.mul_const (cos phi)).mul (hasDerivAt_sin lam)
  have b := kl.mul ((((hasDerivAt_cos lam).const_mul (s * cos phi)).const_sub (c * sin phi)))
  have cc := (kp.mul (hasDerivAt_cos phi)).mul_const (sin lam)
  have d := kp.mul (((hasDerivAt_sin phi).const_mul c).sub
    (((hasDerivAt_cos phi).const_mul s).mul_const (cos lam)))
  simp only [Pi.sub_apply] at a b cc d
  refine ⟨_, _, _, _, a, b, cc, d, ?_⟩
  set D := 1 + s * sin phi + c * cos phi * cos lam with hDdef
  set k := √(2 / D) with hk
  have hk2 : k ^ 2 = 2 / D := sq_sqrt h2D.le
  have hk0 : 0 < k := sqrt_pos.mpr h2D
  have fk : ∀ D' : ℝ, -(2 * D') / D ^ 2 / (2 * k) = -(k * D') / (2 * D) := by
    intro D'
    have e : (2 : ℝ) = k ^ 2 * D := by rw [hk2]; field_simp
    have h1 := hk0.ne'
    have h2 := hD.ne'
    conv_lhs => rw [show -(2 * D') = -(k ^ 2 * D * D') by rw [← e]]
    field_simp
  rw [fk, fk]
  have J0 : cos phi * cos lam * (c * cos phi - s * -sin phi * cos lam) -
      s * cos phi * sin lam * (-sin phi * sin lam) = cos phi * (s * sin phi + c * cos phi * cos lam) := by
    linear_combination (s * cos phi * sin phi) * hsl
  have I1 : cos phi * sin lam * (c * cos phi - s * -sin phi * cos lam) -
      (-sin phi * sin lam) * (c * sin phi - s * cos phi * cos lam) = c * sin lam := by
    linear_combination (c * sin lam) * hsp
  have I2 : cos phi * cos lam * (c * sin phi - s * cos phi * cos lam) -
      cos phi * sin lam * (-(s * cos phi * -sin lam)) = c * cos phi * sin phi * cos lam - s * cos phi ^ 2 := by
    linear_combination (-s * cos phi ^ 2) * hsl
  have X : (c * cos phi * -sin lam) * (c * sin lam) +
      (s * cos phi + c * -sin phi * cos lam) * (c * cos phi * sin phi * cos lam - s * cos phi ^ 2) =
      -(cos phi * (1 - (s * sin phi + c * cos phi * cos lam) ^ 2)) := by
    linear_combination (-(cos phi * c ^ 2)) * hsl + (-(cos phi * c ^ 2 * cos lam ^ 2) - cos phi * s ^ 2) * hsp +
      (-cos phi) * hsc
  have hz : s * sin phi + c * cos phi * cos lam = D - 1 := by rw [hDdef]; ring
  rw [hz] at J0 X
  have expand : ∀ kl kp : ℝ,
      (kl * cos phi * sin lam + k * cos phi * cos lam) *
        (kp * (c * sin phi - s * cos phi * cos lam) + k * (c * cos phi - s * -sin phi * cos lam)) -
      (kl * (c * sin phi - s * cos phi * cos lam) + k * -(s * cos phi * -sin lam)) *
        ((kp * cos phi + k * -sin phi) * sin lam) =
      k ^ 2 * (cos phi * cos lam * (c * cos phi - s * -sin phi * cos lam) -
          s * cos phi * sin lam * (-sin phi * sin lam)) +
        kl * k * (cos phi * sin lam * (c * cos phi - s * -sin phi * cos lam) -
          (-sin phi * sin lam) * (c * sin phi - s * cos phi * cos lam)) +
        kp * k * (cos phi * cos lam * (c * sin phi - s * cos phi * cos lam) -
          cos phi * sin lam * (-(s * cos phi * -sin lam))) := fun kl kp => by ring
  rw [expand, J0, I1, I2]
  have h2 := hD.ne'
  have : k ^ 2 * (cos phi * (D - 1)) + -(k * (c * cos phi * -sin lam)) / (2 * D) * k * (c * sin lam) +
      -(k * (s * cos phi + c * -sin phi * cos lam)) / (2 * D) * k *
        (c * cos phi * sin phi * cos lam - s * cos phi ^ 2) =
      k ^ 2 * (cos phi * (D - 1) - ((c * cos phi * -sin lam) * (c * sin lam) +
        (s * cos phi + c * -sin phi * cos lam) * (c * cos phi * sin phi * cos lam - s * cos phi ^ 2)) / (2 * D)) := by
    ring
  rw [this, X, hk2]
  field_simp
  ring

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

theorem x1_cos {p : ℝ} (hp : |p| < π / 2) : 0 < cos p := cos_pos_of_mem_Ioo (abs_lt.mp hp)

/-- A point of the globe is known from its three coordinates in space. -/
theorem x1_point {l p l' p' : ℝ} (hl : |l| < π) (hl' : |l'| < π) (hp : |p| < π / 2) (hp' : |p'| < π / 2)
    (h1 : sin p = sin p') (h2 : cos p * cos l = cos p' * cos l') (h3 : cos p * sin l = cos p' * sin l') :
    l = l' ∧ p = p' := by
  have a := abs_lt.mp hp
  have a' := abs_lt.mp hp'
  have e : p = p' := injOn_sin ⟨a.1.le, a.2.le⟩ ⟨a'.1.le, a'.2.le⟩ h1
  subst e
  refine ⟨?_, rfl⟩
  have c := x1_cos hp
  have b := abs_lt.mp hl
  have b' := abs_lt.mp hl'
  rw [← arg_of c rfl rfl b.1 b.2.le, ← arg_of c rfl rfl b'.1 b'.2.le, h2, h3]

/-- **Lambert's azimuthal map**, from any origin (`s`, `c`: sine and cosine of its latitude), of the globe whose longitudes are
shrunk by `w` and whose latitudes are moved by `θ` in such a way that areas are multiplied by `n w`. -/
theorem x1_lambert {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {D : Set (ℝ × ℝ)} (s c w A B n : ℝ) (θ θ' : ℝ → ℝ)
    (hsc : s ^ 2 + c ^ 2 = 1) (hw : 0 < w) (hw1 : w ≤ 1) (hA : 0 < A) (hB : 0 < B) (hn : 0 < n)
    (hD : ∀ p ∈ D, |p.1| < π ∧ |p.2| < π / 2)
    (hθ : ∀ p, |p| < π / 2 → |θ p| < π / 2) (dθ : ∀ p, |p| < π / 2 → HasDerivAt θ (θ' p) p)
    (iθ : InjOn θ {p | |p| < π / 2}) (eθ : ∀ p, |p| < π / 2 → cos (θ p) * θ' p = n * cos p)
    (pos : ∀ p ∈ D, 0 < 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))
    (ok : ∀ p ∈ D, f p.1 p.2 =
      .ok (A * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) * cos (θ p.2) * sin (w * p.1)),
        B * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) *
          (c * sin (θ p.2) - s * cos (θ p.2) * cos (w * p.1))))) : Keeps f D (A * B * w * n) := by
  have key : ∀ p ∈ D, ∃ xl yl xp yp : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => (A * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) * cos (θ p.2) * sin (w * p.1)),
        B * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) *
          (c * sin (θ p.2) - s * cos (θ p.2) * cos (w * p.1)))))
        ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
        xl * yp - xp * yl = A * B * w * n * cos p.2 := by
    intro p hp
    have h0 := pos p hp
    have hp2 := (hD p hp).2
    obtain ⟨xl, yl, xp, yp, a, b, a', b', j⟩ := x1_oblique s c hsc (w * p.1) (θ p.2) h0
    have dw : HasDerivAt (fun l : ℝ => w * l) w p.1 := by simpa using (hasDerivAt_id p.1).const_mul w
    have dt := dθ p.2 hp2
    have dd : DifferentiableAt ℝ (fun p : ℝ × ℝ => θ p.2) p :=
      DifferentiableAt.comp (g := θ) p dt.differentiableAt differentiableAt_snd
    have d1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => cos (w * p.1)) p := by fun_prop
    have d2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => sin (w * p.1)) p := by fun_prop
    have h1 : 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1) ≠ 0 := h0.ne'
    have h2 : 2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1)) ≠ 0 := (div_pos two_pos h0).ne'
    have dr : DifferentiableAt ℝ (fun p : ℝ × ℝ => √(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1)))) p := by
      have dn : DifferentiableAt ℝ (fun p : ℝ × ℝ => 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1)) p :=
        ((dd.sin.const_mul s).const_add 1).add ((dd.cos.const_mul c).mul d1)
      have d3 : DifferentiableAt ℝ (fun _ : ℝ × ℝ => (2 : ℝ)) p := differentiableAt_const _
      have d4 := d3.fun_mul (dn.fun_inv h1)
      simp only [← div_eq_mul_inv] at d4
      exact d4.sqrt h2
    refine ⟨A * (xl * w), B * (yl * w), A * (xp * θ' p.2), B * (yp * θ' p.2),
      (x1_total (((dr.mul dd.cos).mul d2).const_mul A) ((a.comp p.1 dw).const_mul A) ((a'.comp p.2 dt).const_mul A)).prodMk
        (x1_total ((dr.mul ((dd.sin.const_mul c).sub ((dd.cos.const_mul s).mul d1))).const_mul B) ((b.comp p.1 dw).const_mul B) ((b'.comp p.2 dt).const_mul B)), ?_⟩
    linear_combination (A * B * w * θ' p.2) * j + (A * B * w) * eθ p.2 hp2
  choose! xl yl xp yp hF hJ using key
  refine x1_keeps _ xl xp yl yp (by positivity) ok ?_ hF fun p hp => ?_
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    have h1 := mul_left_cancel₀ hA.ne' h.1
    have h2 := mul_left_cancel₀ hB.ne' h.2
    have p1 := pos p hp
    have q1 := pos q hq
    set C := s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1) with hC
    set C' := s * sin (θ q.2) + c * cos (θ q.2) * cos (w * q.1) with hC'
    have eC : 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1) = 1 + C := by rw [hC]; ring
    have eC' : 1 + s * sin (θ q.2) + c * cos (θ q.2) * cos (w * q.1) = 1 + C' := by rw [hC']; ring
    rw [eC] at h1 h2 p1
    rw [eC'] at h1 h2 q1
    have k1 : √(2 / (1 + C)) ^ 2 = 2 / (1 + C) := sq_sqrt (by positivity)
    have k2 : √(2 / (1 + C')) ^ 2 = 2 / (1 + C') := sq_sqrt (by positivity)
    have norm : ∀ l t : ℝ, (cos t * sin l) ^ 2 + (c * sin t - s * cos t * cos l) ^ 2 =
        1 - (s * sin t + c * cos t * cos l) ^ 2 := fun l t => by
      linear_combination (cos t) ^ 2 * sin_sq_add_cos_sq l + sin_sq_add_cos_sq t +
        ((sin t) ^ 2 + (cos t * cos l) ^ 2) * hsc
    have r1 : √(2 / (1 + C)) ^ 2 * (1 - C ^ 2) = √(2 / (1 + C')) ^ 2 * (1 - C' ^ 2) := by
      rw [hC, hC', ← norm, ← norm, ← hC, ← hC']
      linear_combination (√(2 / (1 + C)) * cos (θ p.2) * sin (w * p.1) + √(2 / (1 + C')) * cos (θ q.2) * sin (w * q.1)) * h1 +
        (√(2 / (1 + C)) * (c * sin (θ p.2) - s * cos (θ p.2) * cos (w * p.1)) +
          √(2 / (1 + C')) * (c * sin (θ q.2) - s * cos (θ q.2) * cos (w * q.1))) * h2
    have r2 : C = C' := by
      rw [k1, k2] at r1
      have e1 : 2 / (1 + C) * (1 - C ^ 2) = 2 * (1 - C) := by field_simp; ring
      have e2 : 2 / (1 + C') * (1 - C' ^ 2) = 2 * (1 - C') := by field_simp; ring
      rw [e1, e2] at r1; linarith
    have k0 : 0 < √(2 / (1 + C)) := sqrt_pos.mpr (by positivity)
    rw [← r2] at h1 h2
    have h3 : cos (θ p.2) * sin (w * p.1) = cos (θ q.2) * sin (w * q.1) :=
      mul_left_cancel₀ k0.ne' (by linear_combination h1)
    have h4 := mul_left_cancel₀ k0.ne' h2
    rw [hC, hC'] at r2
    have small : ∀ l : ℝ, |l| < π → |w * l| < π := fun l hl => by
      rw [abs_mul, abs_of_pos hw]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hw1) hl
    have := x1_point (small _ (hD p hp).1) (small _ (hD q hq).1) (hθ _ (hD p hp).2) (hθ _ (hD q hq).2)
      (by linear_combination s * r2 + c * h4 - (sin (θ p.2) - sin (θ q.2)) * hsc)
      (by linear_combination c * r2 - s * h4 - (cos (θ p.2) * cos (w * p.1) - cos (θ q.2) * cos (w * q.1)) * hsc) h3
    exact Prod.ext (mul_left_cancel₀ hw.ne' this.1) (iθ (hD p hp).2 (hD q hq).2 this.2)
  · have := x1_cos (hD p hp).2
    rw [hJ p hp, abs_of_pos (by positivity)]

theorem x1_neg_one_lt {t m : ℝ} (ht : |t| < π / 2) (hm : |m| < π) : -1 < cos t * cos m := by
  have h1 := x1_cos ht
  have h2 : -1 < cos m := by
    rw [← cos_pi, ← cos_abs m]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl hm
  nlinarith [cos_le_one t]

theorem x1_asin_cos {v : ℝ} (h : |v| < 1) : 0 < cos (arcsin v) ∧ |arcsin v| < π / 2 := by
  have h := abs_lt.mp h
  have a := neg_pi_div_two_lt_arcsin.mpr h.1
  have b := arcsin_lt_pi_div_two.mpr h.2
  exact ⟨cos_pos_of_mem_Ioo ⟨a, b⟩, abs_lt.mpr ⟨a, b⟩⟩

/-- The globe without its poles and its date line. -/
def globe : Set (ℝ × ℝ) := {p | |p.1| < π ∧ |p.2| < π / 2}

end ProjModel.X1Area

namespace ProjModel.Gen.projections

open Real Set LemmasB X1Area

/-- **Hammer** (`hammer`), with the constants that `build` makes of any `W` in `(0, 1]` and `M > 0`: no two points of the globe
share a place on the map, and every region keeps its area. -/
theorem sphere2.x1_hammer (w m : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (hm : 0 < m) :
    Keeps (sphere2.Hammer.forward (⟨w, m / w, 1 / m⟩ : sphere2.Hammer ℝ)) globe 1 := by
  have small : ∀ l : ℝ, |l| < π → |w * l| < π := fun l hl => by
    rw [abs_mul, abs_of_pos hw]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hw1) hl
  have h := x1_lambert (f := sphere2.Hammer.forward (⟨w, m / w, 1 / m⟩ : sphere2.Hammer ℝ)) (D := globe) 0 1 w (m / w) (1 / m) 1
    id (fun _ => 1) (by norm_num) hw hw1 (by positivity) (by positivity) one_pos (fun _ h => h) (fun _ h => h)
    (fun p _ => hasDerivAt_id p) (fun _ _ _ _ h => h) (fun p _ => by simp)
    (fun p hp => by have := x1_neg_one_lt hp.2 (small _ hp.1); simp only [id]; linarith) (fun p hp => ?_)
  · rwa [show m / w * (1 / m) * w * 1 = 1 by field_simp] at h
  · have h0 : 1 + cos p.2 * cos (p.1 * w) ≠ 0 := by
      have := x1_neg_one_lt hp.2 (small _ hp.1); rw [mul_comm p.1]; linarith
    unfold sphere2.Hammer.forward
    num_goal
    rw [ite_eq_right h0]
    simp only [id, zero_mul, add_zero, one_mul, sub_zero, mul_comm w]
    congr 2 <;> ring

/-- **Wagner VII** (`wag7`): no two points of the globe share a place on the map, and every region keeps its area, up to one
scale that is 1 to `1e-5`. -/
theorem misc.x1_wag7 (o : misc.Wag7) : ∃ c, |c - 1| < 1e-5 ∧ Keeps (misc.Wag7.forward o (α := ℝ)) globe c := by
  set k : ℝ := 0.90630778703664996 with hk
  have k0 : 0 < k := by norm_num [hk]
  have k1 : k < 1 := by norm_num [hk]
  have small : ∀ p : ℝ, |k * sin p| < 1 := fun p => by
    rw [abs_mul, abs_of_pos k0]; nlinarith [abs_sin_le_one p, abs_nonneg (sin p)]
  have dt : ∀ p, HasDerivAt (fun p => arcsin (k * sin p)) (k * cos p / cos (arcsin (k * sin p))) p := fun p => by
    have ha := abs_lt.mp (small p)
    have d := HasDerivAt.comp (h₂ := arcsin) p (hasDerivAt_arcsin ha.1.ne' ha.2.ne) ((hasDerivAt_sin p).const_mul k)
    refine HasDerivAt.congr_deriv (f := fun p => arcsin (k * sin p)) d ?_
    rw [cos_arcsin]; ring
  refine ⟨2.66723 / 2 * (1.24104 / 1) * (1 / 3) * k * 2, by norm_num [abs_lt, hk], ?_⟩
  have third : ∀ l : ℝ, |l| < π → |1 / 3 * l| < π := fun l hl => by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith [abs_nonneg l]
  have h := x1_lambert (f := misc.Wag7.forward o (α := ℝ)) (D := globe) 0 1 (1 / 3) 2.66723 1.24104 k
    (fun p => arcsin (k * sin p)) (fun p => k * cos p / cos (arcsin (k * sin p)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k0 (fun _ h => h) (fun p _ => (x1_asin_cos (small p)).2)
    (fun p _ => dt p) (fun p hp q hq h => ?_) (fun p _ => by have := (x1_asin_cos (small p)).1; field_simp)
    (fun p hp => by have := x1_neg_one_lt (x1_asin_cos (small p.2)).2 (third _ hp.1); linarith) (fun p hp => ?_)
  · rwa [show 2.66723 * 1.24104 * (1 / 3) * k = 2.66723 / 2 * (1.24104 / 1) * (1 / 3) * k * 2 by ring] at h
  · have a := abs_lt.mp (small p)
    have b := abs_lt.mp (small q)
    have := mul_left_cancel₀ k0.ne' (injOn_arcsin ⟨a.1.le, a.2.le⟩ ⟨b.1.le, b.2.le⟩ h)
    exact injOn_sin ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩ this
  · have h0 := x1_neg_one_lt (x1_asin_cos (small p.2)).2 (third _ hp.1)
    have a := abs_lt.mp (small p.2)
    unfold misc.Wag7.forward
    num_goal
    simp only [← hk, zero_mul, add_zero, one_mul, sub_zero, sin_arcsin a.1.le a.2.le, show (3.0 : ℝ) = 3 by norm_num,
      div_eq_mul_one_div p.1, mul_comm p.1]
    rw [show 1 / 2 * (1 + cos (arcsin (k * sin p.2)) * cos (1 / 3 * p.1)) = (2 / (1 + cos (arcsin (k * sin p.2)) * cos (1 / 3 * p.1)))⁻¹ by
      rw [inv_div]; ring, sqrt_inv, div_inv_eq_mul, one_mul]
    congr 2 <;> ring

/-- **`laea` on the sphere, whatever the origin.** The kernel is the one that `build` makes for a latitude of origin `phi0`:
pole, equator or oblique. Away from the point opposite to the origin, no two points share a place and every region keeps
its area. -/
theorem laea.x1_laea_sphere (o : laea.Laea ℝ) (phi0 : ℝ) (h0 : o.phi0 = phi0) (hs : o.ellips = false)
    (hm : (o.mode = .North ∧ phi0 = π / 2) ∨ (o.mode = .South ∧ phi0 = -(π / 2)) ∨ (o.mode = .Equator ∧ phi0 = 0) ∨
      (o.mode = .Oblique ∧ o.sinb1 = sin phi0 ∧ o.cosb1 = cos phi0)) :
    Keeps (laea.Laea.forward o)
      {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < 1 + (sin phi0 * sin p.2 + cos phi0 * cos p.2 * cos p.1)} 1 := by
  have h := x1_lambert (f := laea.Laea.forward o)
    (D := {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < 1 + (sin phi0 * sin p.2 + cos phi0 * cos p.2 * cos p.1)})
    (sin phi0) (cos phi0) 1 1 1 1 id (fun _ => 1) (sin_sq_add_cos_sq _) one_pos le_rfl one_pos one_pos one_pos
    (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h) (fun p _ => hasDerivAt_id p) (fun _ _ _ _ h => h) (fun p _ => by simp)
    (fun p hp => by have := hp.2.2; norm_num at this; simp only [id, one_mul]; linarith) (fun p hp => ?_)
  · simpa only [mul_one] using h
  · obtain ⟨h1, h2, h3⟩ := hp
    have e4 : π / 4 - p.2 * (1 / 2) = (π / 2 - p.2) / 2 := by ring
    have a2 := abs_lt.mp h2
    have sp : 0 < sin ((π / 2 - p.2) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have cp : 0 < cos ((π / 2 - p.2) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have two : cos p.2 = 2 * sin ((π / 2 - p.2) / 2) * cos ((π / 2 - p.2) / 2) := by
      rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero, sin_pi_div_two_sub]
    have co : sin p.2 = 2 * cos ((π / 2 - p.2) / 2) ^ 2 - 1 := by
      rw [← cos_two_mul, mul_div_cancel₀ _ two_ne_zero, cos_pi_div_two_sub]
    have py := sin_sq_add_cos_sq ((π / 2 - p.2) / 2)
    have far : ∀ t : ℝ, 1.0e-10 < 1 - cos t → ¬ |t| < 1.0e-10 := fun t ht hlt => by
      have := one_sub_sq_div_two_le_cos (x := t)
      have h5 : t ^ 2 < 1.0e-10 ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
      norm_num at ht h5; linarith
    simp only [id, one_mul]
    unfold laea.Laea.forward laea.Laea.forward_sphere laea.EPS10
    rcases hm with ⟨hm, h4⟩ | ⟨hm, h4⟩ | ⟨hm, h4⟩ | ⟨hm, h4, h5⟩
    · subst h4
      rw [sin_pi_div_two, cos_pi_div_two] at h3
      have h6 := far (p.2 + π / 2) (by rw [cos_add_pi_div_two]; simpa using h3)
      simp only [hs, hm, h0]
      num_goal
      rw [ite_eq_right h6, sin_pi_div_two, cos_pi_div_two, e4]
      simp only [one_mul, zero_mul, add_zero, zero_sub]
      have : √(2 / (1 + sin p.2)) = 1 / cos ((π / 2 - p.2) / 2) := by
        rw [co, show 2 / (1 + (2 * cos ((π / 2 - p.2) / 2) ^ 2 - 1)) = (1 / cos ((π / 2 - p.2) / 2)) ^ 2 by field_simp; ring,
          sqrt_sq (by positivity)]
      rw [this, two]
      generalize sin ((π / 2 - p.2) / 2) = S at *
      generalize cos ((π / 2 - p.2) / 2) = T at *
      congr 2 <;> field_simp
    · subst h4
      rw [sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two] at h3
      have h6 := far (p.2 + -(π / 2)) (by rw [← sub_eq_add_neg, cos_sub_pi_div_two]; simpa [sub_eq_add_neg] using h3)
      simp only [hs, hm, h0]
      num_goal
      rw [ite_eq_right h6, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, e4]
      simp only [neg_mul, one_mul, zero_mul, add_zero, sub_neg_eq_add]
      have : √(2 / (1 + -sin p.2)) = 1 / sin ((π / 2 - p.2) / 2) := by
        rw [co, show 1 + -(2 * cos ((π / 2 - p.2) / 2) ^ 2 - 1) = 2 * sin ((π / 2 - p.2) / 2) ^ 2 by linear_combination -2 * py,
          show 2 / (2 * sin ((π / 2 - p.2) / 2) ^ 2) = (1 / sin ((π / 2 - p.2) / 2)) ^ 2 by field_simp, sqrt_sq (by positivity)]
      rw [this, two]
      generalize sin ((π / 2 - p.2) / 2) = S at *
      generalize cos ((π / 2 - p.2) / 2) = T at *
      congr 2 <;> (field_simp; try ring)
    · subst h4
      rw [sin_zero, cos_zero] at h3
      simp only [hs, hm]
      num_goal
      rw [ite_eq_right (not_le.mpr (by simpa using h3))]
      simp only [sin_zero, cos_zero, one_mul, zero_mul, add_zero, sub_zero]
    · simp only [hs, hm, h4, h5]
      num_goal
      rw [ite_eq_right (not_le.mpr (by rw [add_assoc]; exact h3))]

/-- **Bonne on the sphere**, `0 < φ₁ ≤ π / 2` (Werner at the pole): the longitudes wrap around the pole by less than half
a turn, so that no two points share a place, and every region keeps its area. The cap where the radius is `1e-10` or less
is not claimed. -/
theorem bonne.x1_bonne_sphere (phi1 : ℝ) (h0 : 0 < phi1) (h1 : phi1 ≤ π / 2) :
    Keeps (bonne.Bonne.forward (⟨phi1, 1 / tan phi1, 0, 0, none⟩ : bonne.Bonne ℝ))
      {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < 1 / tan phi1 + phi1 - p.2} 1 := by
  set A := 1 / tan phi1 + phi1 with hA
  have hcot : π / 2 ≤ A := by
    rcases h1.eq_or_lt with h | h
    · rw [hA, h, tan_pi_div_two]; simp
    · have h2 : tan (π / 2 - phi1) = 1 / tan phi1 := by rw [tan_pi_div_two_sub, one_div]
      have h3 := le_tan (x := π / 2 - phi1) (by linarith) (by linarith)
      rw [h2] at h3; linarith
  have less : ∀ p, |p| < π / 2 → cos p < A - p := fun p hp => by
    have h2 := sin_lt (x := π / 2 - p) (by linarith [(abs_lt.mp hp).2])
    rw [sin_pi_div_two_sub] at h2; linarith
  set D : Set (ℝ × ℝ) := {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < A - p.2} with hD
  have rp : ∀ p ∈ D, 0 < A - p.2 := fun p hp => (x1_cos hp.2.1).trans (less _ hp.2.1)
  have key : ∀ p ∈ D, ∃ xl yl xp yp : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => ((A - p.2) * sin (p.1 * cos p.2 / (A - p.2)), 1 / tan phi1 - (A - p.2) * cos (p.1 * cos p.2 / (A - p.2))))
        ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧ xl * yp - xp * yl = 1 * cos p.2 := by
    intro p hp
    have h2 := (rp p hp).ne'
    have dR : DifferentiableAt ℝ (fun p : ℝ × ℝ => A - p.2) p := by fun_prop
    have dN : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 * cos p.2) p := by fun_prop
    have dA := dN.fun_mul (dR.fun_inv h2)
    simp only [← div_eq_mul_inv] at dA
    have al : HasDerivAt (fun l : ℝ => l * cos p.2 / (A - p.2)) (cos p.2 / (A - p.2)) p.1 := by
      simpa using ((hasDerivAt_id p.1).mul_const (cos p.2)).div_const (A - p.2)
    have rq : HasDerivAt (fun q : ℝ => A - q) (-1) p.2 := by simpa using (hasDerivAt_id p.2).const_sub A
    have ap : HasDerivAt (fun q : ℝ => p.1 * cos q / (A - q)) _ p.2 := ((hasDerivAt_cos p.2).const_mul p.1).div rq h2
    have yl : HasDerivAt (fun l : ℝ => 1 / tan phi1 - (A - p.2) * cos (l * cos p.2 / (A - p.2))) _ p.1 :=
      (al.cos.const_mul (A - p.2)).const_sub (1 / tan phi1)
    have xp : HasDerivAt (fun q : ℝ => (A - q) * sin (p.1 * cos q / (A - q))) _ p.2 := rq.mul ap.sin
    have yp : HasDerivAt (fun q : ℝ => 1 / tan phi1 - (A - q) * cos (p.1 * cos q / (A - q))) _ p.2 :=
      (rq.mul ap.cos).const_sub (1 / tan phi1)
    refine ⟨_, _, _, _, (x1_total (dR.mul dA.sin) (al.sin.const_mul (A - p.2)) xp).prodMk
      (x1_total ((dR.mul dA.cos).const_sub _) yl yp), ?_⟩
    have py := sin_sq_add_cos_sq (p.1 * cos p.2 / (A - p.2))
    generalize sin (p.1 * cos p.2 / (A - p.2)) = S at *
    generalize cos (p.1 * cos p.2 / (A - p.2)) = T at *
    field_simp
    linear_combination cos p.2 * (A - p.2) * py
  choose! xl yl xp yp hF hJ using key
  refine x1_keeps _ xl xp yl yp zero_le_one (fun p hp => ?_) ?_ hF fun p hp => ?_
  · unfold bonne.Bonne.forward bonne.EPS10
    num_goal
    rw [← hA, ite_eq_right (not_le.mpr (by rw [abs_of_pos (rp p hp)]; exact hp.2.2))]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    have ang : ∀ p ∈ D, |p.1 * cos p.2 / (A - p.2)| < π := fun p hp => by
      rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos (x1_cos hp.2.1) (rp p hp))]
      have : cos p.2 / (A - p.2) < 1 := (div_lt_one (rp p hp)).mpr (less _ hp.2.1)
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) this.le) hp.1
    have a := abs_lt.mp (ang p hp)
    have b := abs_lt.mp (ang q hq)
    have h2 : (A - p.2) * cos (p.1 * cos p.2 / (A - p.2)) = (A - q.2) * cos (q.1 * cos q.2 / (A - q.2)) := by linarith [h.2]
    have e1 := arg_of (rp p hp) rfl rfl a.1 a.2.le
    have e2 := arg_of (rp q hq) rfl rfl b.1 b.2.le
    have r1 := sqrt_polar (rp p hp).le (p.1 * cos p.2 / (A - p.2))
    have r2 := sqrt_polar (rp q hq).le (q.1 * cos q.2 / (A - q.2))
    rw [h.1, h2, r2] at r1
    rw [h.1, h2, e2] at e1
    have e3 : p.2 = q.2 := by linarith
    rw [e3] at e1
    have c := x1_cos hq.2.1
    have := rp q hq
    refine Prod.ext ?_ e3
    field_simp at e1
    linarith
  · rw [hJ p hp, one_mul, abs_of_pos (x1_cos hp.2.1)]

/-- The derivative of the angle of a moving point of the plane. -/
private theorem x1_arg {P Q : ℝ × ℝ → ℝ} {P' Q' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ} (hP : HasFDerivAt P P' p) (hQ : HasFDerivAt Q Q' p)
    (h : (⟨P p, Q p⟩ : ℂ) ∈ Complex.slitPlane) :
    HasFDerivAt (fun p => Complex.arg ⟨P p, Q p⟩) ((P p ^ 2 + Q p ^ 2)⁻¹ • (P p • Q' - Q p • P')) p := by
  have a := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p (hP.prodMk hQ)
  have b := Complex.imCLM.hasFDerivAt.comp p
    (HasFDerivAt.comp (f := fun p => (⟨P p, Q p⟩ : ℂ)) p (Complex.hasStrictFDerivAt_log_real h).hasFDerivAt a)
  refine (b.congr_of_eventuallyEq (f₁ := fun p => Complex.arg ⟨P p, Q p⟩) (.of_forall fun p => (Complex.log_im _).symm)).congr_fderiv ?_
  ext <;> simp [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_mk] <;> ring

/-- The coordinates of the point `p` in the frame of a cylinder whose pole is at the latitude of sine `s` and cosine `c`. -/
private noncomputable def cu (p : ℝ × ℝ) : ℝ := cos p.2 * cos p.1
private noncomputable def cv (s c : ℝ) (p : ℝ × ℝ) : ℝ := c * sin p.2 + s * (cos p.2 * sin p.1)
private noncomputable def ch (s c : ℝ) (p : ℝ × ℝ) : ℝ := s * sin p.2 - c * (cos p.2 * sin p.1)

private theorem x1_frame_sq {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (p : ℝ × ℝ) : cu p ^ 2 + cv s c p ^ 2 = 1 - ch s c p ^ 2 := by
  unfold cu cv ch
  linear_combination (cos p.2) ^ 2 * sin_sq_add_cos_sq p.1 + sin_sq_add_cos_sq p.2 +
    ((sin p.2) ^ 2 + (cos p.2 * sin p.1) ^ 2) * hsc

/-- The angle around the cylinder (measured from any direction `(α, β)`) and the height along its axis: together they multiply
areas by the cosine of the latitude, and they tell the point. -/
private theorem x1_cylinder {s c α β : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hab : α ^ 2 + β ^ 2 = 1) {p : ℝ × ℝ}
    (hs : (⟨α * cu p + β * cv s c p, α * cv s c p - β * cu p⟩ : ℂ) ∈ Complex.slitPlane) :
    ∃ al ap yl yp : ℝ,
      HasFDerivAt (fun p => Complex.arg ⟨α * cu p + β * cv s c p, α * cv s c p - β * cu p⟩)
        (al • ContinuousLinearMap.fst ℝ ℝ ℝ + ap • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      HasFDerivAt (ch s c) (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      al * yp - ap * yl = cos p.2 := by
  have hu : HasFDerivAt cu ((cos p.2 * -sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-sin p.2 * cos p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    x1_total (by unfold cu; fun_prop) ((hasDerivAt_cos p.1).const_mul (cos p.2)) ((hasDerivAt_cos p.2).mul_const (cos p.1))
  have hv : HasFDerivAt (cv s c) ((s * (cos p.2 * cos p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (c * cos p.2 + s * (-sin p.2 * sin p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    x1_total (by unfold cv; fun_prop) ((((hasDerivAt_sin p.1).const_mul (cos p.2)).const_mul s).const_add (c * sin p.2))
      (((hasDerivAt_sin p.2).const_mul c).add (((hasDerivAt_cos p.2).mul_const (sin p.1)).const_mul s))
  have hh : HasFDerivAt (ch s c) ((-(c * (cos p.2 * cos p.1))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (s * cos p.2 - c * (-sin p.2 * sin p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    x1_total (by unfold ch; fun_prop) ((((hasDerivAt_sin p.1).const_mul (cos p.2)).const_mul c).const_sub (s * sin p.2))
      (((hasDerivAt_sin p.2).const_mul s).sub (((hasDerivAt_cos p.2).mul_const (sin p.1)).const_mul c))
  have ha := x1_arg ((hu.const_mul α).add (hv.const_mul β)) ((hv.const_mul α).sub (hu.const_mul β)) hs
  have R : (α * cu p + β * cv s c p) ^ 2 + (α * cv s c p - β * cu p) ^ 2 = cu p ^ 2 + cv s c p ^ 2 := by
    linear_combination (cu p ^ 2 + cv s c p ^ 2) * hab
  have R0 : cu p ^ 2 + cv s c p ^ 2 ≠ 0 := by
    rw [← R]
    intro e
    have e1 : α * cu p + β * cv s c p = 0 := by nlinarith [sq_nonneg (α * cu p + β * cv s c p), sq_nonneg (α * cv s c p - β * cu p)]
    have e2 : α * cv s c p - β * cu p = 0 := by nlinarith [sq_nonneg (α * cu p + β * cv s c p), sq_nonneg (α * cv s c p - β * cu p)]
    rw [e1, e2] at hs
    exact Complex.slitPlane_ne_zero hs rfl
  refine ⟨(cu p * (s * (cos p.2 * cos p.1)) - cv s c p * (cos p.2 * -sin p.1)) / (cu p ^ 2 + cv s c p ^ 2),
    (cu p * (c * cos p.2 + s * (-sin p.2 * sin p.1)) - cv s c p * (-sin p.2 * cos p.1)) / (cu p ^ 2 + cv s c p ^ 2), _, _,
    ha.congr_fderiv ?_, hh, ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [R]
    ext <;> simp <;> field_simp
    · linear_combination (cu p * s * cos p.1 + cv s c p * sin p.1) * cos p.2 * hab
    · linear_combination (cu p * (c * cos p.2 - s * sin p.2 * sin p.1) + cv s c p * sin p.2 * cos p.1) * hab
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff R0]
    unfold cu cv
    linear_combination (cos p.2 ^ 3 * cos p.1 ^ 2) * hsc +
      (cos p.2 * c ^ 2 * sin p.2 ^ 2 + cos p.2 ^ 2 * s * c * sin p.2 * sin p.1) * sin_sq_add_cos_sq p.1

/-- The angle and the height tell the point of the globe. -/
private theorem x1_cylinder_inj {s c α β : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hab : α ^ 2 + β ^ 2 = 1) {p q : ℝ × ℝ}
    (hp : p ∈ globe) (hq : q ∈ globe)
    (h1 : Complex.arg ⟨α * cu p + β * cv s c p, α * cv s c p - β * cu p⟩ =
      Complex.arg ⟨α * cu q + β * cv s c q, α * cv s c q - β * cu q⟩) (h2 : ch s c p = ch s c q) : p = q := by
  have R : ∀ p, ‖(⟨α * cu p + β * cv s c p, α * cv s c p - β * cu p⟩ : ℂ)‖ = √(1 - ch s c p ^ 2) := fun p => by
    rw [← x1_frame_sq hsc, Complex.norm_def, Complex.normSq_mk]
    congr 1; linear_combination (cu p ^ 2 + cv s c p ^ 2) * hab
  have e : (⟨α * cu p + β * cv s c p, α * cv s c p - β * cu p⟩ : ℂ) = ⟨α * cu q + β * cv s c q, α * cv s c q - β * cu q⟩ :=
    Complex.ext_norm_arg (by rw [R, R, h2]) h1
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only at e1 e2
  have eu : cu p = cu q := by linear_combination α * e1 - β * e2 - (cu p - cu q) * hab
  have ev : cv s c p = cv s c q := by linear_combination β * e1 + α * e2 - (cv s c p - cv s c q) * hab
  unfold cv at ev
  unfold ch at h2
  have := x1_point hp.1 hq.1 hp.2 hq.2 (by linear_combination c * ev + s * h2 - (sin p.2 - sin q.2) * hsc) eu
    (by linear_combination s * ev - c * h2 - (cos p.2 * sin p.1 - cos q.2 * sin q.1) * hsc)
  exact Prod.ext this.1 this.2

/-- **`tcea`, the transverse cylindrical equal-area map**, for every `k0 > 0` and every latitude of origin: on the globe cut along
the half of the equator that lies behind the central meridian, no two points share a place and every region keeps its area. -/
theorem simple.x1_tcea (k0 phi0 : ℝ) (hk : 0 < k0) :
    Keeps (simple.Tcea.forward (⟨k0, phi0⟩ : simple.Tcea ℝ)) {p | p ∈ globe ∧ (0 < cos p.1 ∨ p.2 ≠ 0)} 1 := by
  have sl : ∀ p ∈ {p : ℝ × ℝ | p ∈ globe ∧ (0 < cos p.1 ∨ p.2 ≠ 0)},
      (⟨1 * cu p + 0 * cv 0 1 p, 1 * cv 0 1 p - 0 * cu p⟩ : ℂ) ∈ Complex.slitPlane := by
    rintro p ⟨h1, h2⟩
    rw [Complex.mem_slitPlane_iff]
    have c := x1_cos h1.2
    unfold cu cv
    rcases h2 with h2 | h2
    · left; simp only [one_mul, zero_mul, add_zero]; positivity
    · right
      simp only [one_mul, zero_mul, add_zero, sub_zero]
      exact fun h => h2 (injOn_sin ⟨(abs_lt.mp h1.2).1.le, (abs_lt.mp h1.2).2.le⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by rw [h, sin_zero]))
  have key := fun p hp => x1_cylinder (s := 0) (c := 1) (α := 1) (β := 0) (by norm_num) (by norm_num) (sl p hp)
  choose! al ap yl yp hA hH hJ using key
  refine x1_keeps (fun p => (-(1 / k0) * ch 0 1 p, k0 * (Complex.arg ⟨1 * cu p + 0 * cv 0 1 p, 1 * cv 0 1 p - 0 * cu p⟩ - phi0)))
    (fun p => -(1 / k0) * yl p) (fun p => -(1 / k0) * yp p) (fun p => k0 * al p) (fun p => k0 * ap p) zero_le_one
    (fun p hp => ?_) ?_ (fun p hp => ?_) fun p hp => ?_
  · have c := x1_cos hp.1.2
    have e : Complex.arg ⟨cos p.1, tan p.2⟩ = Complex.arg ⟨1 * cu p + 0 * cv 0 1 p, 1 * cv 0 1 p - 0 * cu p⟩ := by
      rw [← Complex.arg_real_mul (⟨cos p.1, tan p.2⟩ : ℂ) c]
      congr 1
      unfold cu cv
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]; ring
      · rw [Complex.im_ofReal_mul, mul_comm, tan_mul_cos c.ne']; ring
    unfold simple.Tcea.forward
    num_goal
    rw [e]
    unfold ch
    congr 2; ring
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    have k1 : -(1 / k0) ≠ 0 := by simp [hk.ne']
    exact x1_cylinder_inj (s := 0) (c := 1) (α := 1) (β := 0) (by norm_num) (by norm_num) hp.1 hq.1
      (by linarith [mul_left_cancel₀ hk.ne' h.2]) (mul_left_cancel₀ k1 h.1)
  · refine (((hH p hp).const_mul (-(1 / k0))).prodMk (((hA p hp).sub_const phi0).const_mul k0)).congr_fderiv ?_
    ext <;> simp
  · rw [show -(1 / k0) * yl p * (k0 * ap p) - -(1 / k0) * yp p * (k0 * al p) = al p * yp p - ap p * yl p by field_simp; ring,
      hJ p hp, one_mul, abs_of_pos (x1_cos hp.1.2)]

/-- **`ocea`, the oblique cylindrical equal-area map**, whatever its pole and for `k0 > 0`: on the globe without the great circle
of the two poles of the cylinder and of its origin, no two points share a place and every region keeps its area. -/
theorem ocea.x1_ocea (k0 s c : ℝ) (hk : 0 < k0) (hsc : s ^ 2 + c ^ 2 = 1) :
    Keeps (ocea.Ocea.forward (⟨1 / k0, k0, s, c⟩ : ocea.Ocea ℝ)) {p | p ∈ globe ∧ cos p.1 ≠ 0} 1 := by
  have sl : ∀ p ∈ {p : ℝ × ℝ | p ∈ globe ∧ cos p.1 ≠ 0},
      (⟨0 * cu p + 1 * cv s c p, 0 * cv s c p - 1 * cu p⟩ : ℂ) ∈ Complex.slitPlane := by
    rintro p ⟨h1, h2⟩
    rw [Complex.mem_slitPlane_iff]
    right
    unfold cu
    simp only [one_mul, zero_mul, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (x1_cos h1.2).ne' h2)
  have key := fun p hp => x1_cylinder (α := 0) (β := 1) hsc (by norm_num) (sl p hp)
  choose! al ap yl yp hA hH hJ using key
  refine x1_keeps (fun p => (k0 * (Complex.arg ⟨0 * cu p + 1 * cv s c p, 0 * cv s c p - 1 * cu p⟩ + π / 2), 1 / k0 * ch s c p))
    (fun p => k0 * al p) (fun p => k0 * ap p) (fun p => 1 / k0 * yl p) (fun p => 1 / k0 * yp p) zero_le_one
    (fun p hp => ?_) ?_ (fun p hp => ?_) fun p hp => ?_
  · have co := x1_cos hp.1.2
    have hu : cu p ≠ 0 := mul_ne_zero co.ne' hp.2
    have quot : (tan p.2 * c + s * sin p.1) / cos p.1 = cv s c p / cu p := by
      have := hp.2
      unfold cv cu
      rw [tan_eq_sin_div_cos]; field_simp
    have polar : ∀ q : ℝ, cos (arctan q) = 1 / √(1 + q ^ 2) ∧ sin (arctan q) = q / √(1 + q ^ 2) := fun q =>
      ⟨cos_arctan q, sin_arctan q⟩
    have ang : Complex.arg ⟨0 * cu p + 1 * cv s c p, 0 * cv s c p - 1 * cu p⟩ + π / 2 =
        if cos p.1 < 0 then arctan (cv s c p / cu p) + π else arctan (cv s c p / cu p) := by
      have b1 := neg_pi_div_two_lt_arctan (cv s c p / cu p)
      have b2 := arctan_lt_pi_div_two (cv s c p / cu p)
      have r0 : 0 < √(1 + (cv s c p / cu p) ^ 2) := sqrt_pos.mpr (by positivity)
      obtain ⟨p1, p2⟩ := polar (cv s c p / cu p)
      simp only [zero_mul, one_mul, zero_add, zero_sub]
      split
      · next hn =>
        have hu' : cu p < 0 := mul_neg_of_pos_of_neg co hn
        have : Complex.arg ⟨cv s c p, -cu p⟩ = arctan (cv s c p / cu p) + π / 2 := by
          refine arg_of (r := -cu p * √(1 + (cv s c p / cu p) ^ 2)) (mul_pos (by linarith) r0) ?_ ?_ (by linarith) (by linarith)
          · rw [cos_add_pi_div_two, p2]; field_simp
          · rw [sin_add_pi_div_two, p1]; field_simp
        rw [this]; ring
      · next hn =>
        have hu' : 0 < cu p := mul_pos co (lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hp.2))
        have : Complex.arg ⟨cv s c p, -cu p⟩ = arctan (cv s c p / cu p) - π / 2 := by
          refine arg_of (r := cu p * √(1 + (cv s c p / cu p) ^ 2)) (mul_pos hu' r0) ?_ ?_ (by linarith) (by linarith)
          · rw [cos_sub_pi_div_two, p2]; field_simp
          · rw [sin_sub_pi_div_two, p1]; field_simp
        rw [this]; ring
    rw [ang]
    unfold ocea.Ocea.forward
    num_goal
    rw [quot]
    unfold ch
    split <;> (congr 2 <;> ring)
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    have k1 : 1 / k0 ≠ 0 := by simp [hk.ne']
    exact x1_cylinder_inj (α := 0) (β := 1) hsc (by norm_num) hp.1 hq.1
      (by linarith [mul_left_cancel₀ hk.ne' h.1]) (mul_left_cancel₀ k1 h.2)
  · refine ((((hA p hp).add_const (π / 2)).const_mul k0).prodMk ((hH p hp).const_mul (1 / k0))).congr_fderiv ?_
    ext <;> simp
  · rw [show k0 * al p * (1 / k0 * yp p) - k0 * ap p * (1 / k0 * yl p) = al p * yp p - ap p * yl p by field_simp,
      hJ p hp, one_mul, abs_of_pos (x1_cos hp.1.2)]

/-- **`ocea` as built**: whatever way the great circle is given (`alpha` and `lonc`, or two points), an accepted definition
with `k0 > 0` is a map on which every region of the sphere keeps its area. -/
theorem ocea.x1_ocea_built (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hk : 0 < frame.k0) (ok : ocea.build "ocea" params frame = .ok (some st)) :
    ∃ (lam0 : ℝ) (K : Gen.engine.Kernel ℝ), st = Gen.engine.classic_step { frame with lam0 := lam0 } K ∧
      Keeps K.forward {p | p ∈ globe ∧ cos p.1 ≠ 0} 1 := by
  have fin : ∀ q : ℝ × ℝ, st = Gen.engine.classic_step { frame with lam0 := q.1 + Rs.fracPi2 }
      (ocea.Ocea.toKernel (⟨1.0 / frame.k0, frame.k0, Num.sin q.2, Num.cos q.2⟩ : ocea.Ocea ℝ)) →
      ∃ (lam0 : ℝ) (K : Gen.engine.Kernel ℝ), st = Gen.engine.classic_step { frame with lam0 := lam0 } K ∧
        Keeps K.forward {p | p ∈ globe ∧ cos p.1 ≠ 0} 1 := by
    intro q h
    refine ⟨_, _, h, ?_⟩
    show Keeps (ocea.Ocea.forward (⟨1.0 / frame.k0, frame.k0, sin q.2, cos q.2⟩ : ocea.Ocea ℝ)) _ _
    rw [lit1]
    exact ocea.x1_ocea _ _ _ hk (sin_sq_add_cos_sq _)
  unfold ocea.build at ok
  simp only [ne_eq, not_true_eq_false, ite_false, bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first | (cases ok; done) | exact fin (_, _) (by injection ok with ok; injection ok with ok; exact ok.symm)

/-- **`hammer` as built without `W` nor `M`**: every region of the globe keeps its area. -/
theorem sphere2.x1_hammer_built (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (hW : Gen.engine.Params.flag (α := ℝ) params "W" = false) (hM : Gen.engine.Params.flag (α := ℝ) params "M" = false) :
    ∃ K : Gen.engine.Kernel ℝ, sphere2.build "hammer" params frame = .ok (some (sphere2.step frame K)) ∧
      Keeps K.forward globe 1 := by
  refine ⟨sphere2.Hammer.toKernel (⟨0.5, 1.0 / 0.5, 1.0 / 1.0⟩ : sphere2.Hammer ℝ), ?_, ?_⟩
  · unfold sphere2.build
    simp only [hW, hM, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]
  · show Keeps (sphere2.Hammer.forward (⟨0.5, 1.0 / 0.5, 1.0 / 1.0⟩ : sphere2.Hammer ℝ)) _ _
    have := sphere2.x1_hammer 0.5 1 (by norm_num) (by norm_num) one_pos
    rwa [lit1]

end ProjModel.Gen.projections
