import ProjProofs.LemmasB
import ProjModel.Gen.projections.qsc.s01

/-! # The quadrilateralized spherical cube (`qsc`): every region of the sphere has `6/π` times its area on every face

`Keeps f D c`: on `D` (longitude, latitude) the map `f` answers, puts no two points at the same place, and the
image of every measurable region has `c` times the area of the region on the sphere of radius 1. -/

namespace ProjModel.X1Qsc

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

end ProjModel.X1Qsc

namespace ProjModel.Gen.projections.qsc

open Real Set LemmasB X1Qsc Filter Topology

/-- The cosine and the sine of the quarter turns of an area. -/
def Area.x1c : Area → ℝ
  | .A0 => 1
  | .A1 => 0
  | .A2 => -1
  | .A3 => 0

def Area.x1s : Area → ℝ
  | .A0 => 0
  | .A1 => 1
  | .A2 => 0
  | .A3 => -1

private theorem x1_unit (k : Area) : k.x1c ^ 2 + k.x1s ^ 2 = 1 := by cases k <;> norm_num [Area.x1c, Area.x1s]

/-- The equation of area of a quarter of a face, and the denominator that goes with it. -/
private noncomputable def M (θ : ℝ) : ℝ := 12 / π * (θ + arccos (sin θ * cos (π / 4)) - π / 2)
private noncomputable def den (θ : ℝ) : ℝ := 1 - cos (arctan (1 / cos θ))
private noncomputable def X (C θ : ℝ) : ℝ := √((1 - C) / den θ)

private theorem x1_cos_pos' {θ : ℝ} (h : |θ| < π / 2) : 0 < cos θ := x1_cos h

private theorem x1_den_pos {θ : ℝ} (h : |θ| < π / 2) : 0 < den θ := by
  have c := x1_cos_pos' h
  have : (1 : ℝ) < √(1 + (1 / cos θ) ^ 2) := by
    rw [lt_sqrt zero_le_one]; have : 0 < (1 / cos θ) ^ 2 := by positivity
    linarith
  unfold den
  rw [cos_arctan, sub_pos, div_lt_one (by linarith)]
  exact this

private theorem x1_den_diff {θ : ℝ} (h : |θ| < π / 2) : DifferentiableAt ℝ den θ := by
  have c := x1_cos_pos' h
  unfold den
  have d : DifferentiableAt ℝ (fun θ => 1 / cos θ) θ := (differentiableAt_const _).div differentiable_cos.differentiableAt c.ne'
  exact (d.arctan.cos).const_sub 1

private theorem x1_M_deriv {θ : ℝ} (h : |θ| < π / 2) : HasDerivAt M (12 / π * den θ) θ := by
  have c := x1_cos_pos' h
  have py := sin_sq_add_cos_sq θ
  have r2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have r0 : 0 < (√2 : ℝ) := by positivity
  have k : cos (π / 4) = √2 / 2 := cos_pi_div_four
  have w : 1 - (sin θ * cos (π / 4)) ^ 2 = (1 + cos θ ^ 2) / 2 := by
    rw [k, mul_pow, div_pow, r2]; linear_combination (-1 / 2) * py
  have lt : |sin θ * cos (π / 4)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    have : 0 < (1 + cos θ ^ 2) / 2 := by positivity
    linarith
  have lt := abs_lt.mp lt
  have d := (((hasDerivAt_id θ).add (((hasDerivAt_arccos lt.1.ne' lt.2.ne).comp θ ((hasDerivAt_sin θ).mul_const (cos (π / 4)))))).sub_const (π / 2)).const_mul (12 / π)
  refine d.congr_deriv ?_
  unfold den
  have s1 : √(1 + (1 / cos θ) ^ 2) = √(1 + cos θ ^ 2) / cos θ := by
    rw [show 1 + (1 / cos θ) ^ 2 = (1 + cos θ ^ 2) / cos θ ^ 2 by field_simp; ring, sqrt_div (by positivity), sqrt_sq c.le]
  have s2 : √((1 + cos θ ^ 2) / 2) = √(1 + cos θ ^ 2) / √2 := sqrt_div (by positivity) _
  rw [w, cos_arctan, s1, s2, k]
  have : 0 < √(1 + cos θ ^ 2) := by positivity
  field_simp
  rw [r2]; ring

private theorem x1_M_mono : StrictMonoOn M (Icc (-(π / 4)) (π / 4)) := by
  have hπ := pi_pos
  have small : ∀ θ ∈ Icc (-(π / 4)) (π / 4), |θ| < π / 2 := fun θ h => abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun θ h => (x1_M_deriv (small θ h)).continuousAt.continuousWithinAt) fun θ h => ?_
  rw [interior_Icc] at h
  have h := small θ ⟨h.1.le, h.2.le⟩
  rw [(x1_M_deriv h).deriv]
  have := x1_den_pos h
  positivity

private theorem x1_M_lt {θ : ℝ} (h : |θ| < π / 4) : |M θ| < 1 := by
  have hπ := pi_pos
  have h := abs_lt.mp h
  have r2 : (√2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have a := x1_M_mono ⟨h.1.le, h.2.le⟩ ⟨by linarith, le_rfl⟩ h.2
  have b := x1_M_mono ⟨le_rfl, by linarith⟩ ⟨h.1.le, h.2.le⟩ h.1
  have e1 : arccos (1 / 2) = π / 3 := by rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith)]
  have e2 : M (π / 4) = 1 := by
    unfold M
    rw [sin_pi_div_four, cos_pi_div_four, show √2 / 2 * (√2 / 2) = 1 / 2 by linear_combination r2 / 4, e1]
    field_simp; ring
  have e3 : M (-(π / 4)) = -1 := by
    unfold M
    rw [sin_neg, sin_pi_div_four, cos_pi_div_four, show -(√2 / 2) * (√2 / 2) = -(1 / 2) by linear_combination -r2 / 4, arccos_neg, e1]
    field_simp; ring
  rw [e2] at a
  rw [e3] at b
  exact abs_lt.mpr ⟨b, a⟩

/-- A point of the quarter `k` of a face. -/
private noncomputable def spot (C θ : ℝ) (k : Area) : ℝ × ℝ :=
  (k.x1c * X C θ - k.x1s * (X C θ * M θ), k.x1s * X C θ + k.x1c * (X C θ * M θ))

private theorem x1_forward_eq (o : Qsc ℝ) (hs : o.ellipsoidal = false) {lam phi φ θ : ℝ} {k : Area} (h : o.face_angles phi lam = (φ, θ, k)) :
    o.forward lam phi = .ok (spot (cos φ) θ k) := by
  unfold Qsc.forward
  simp only [hs, Bool.false_eq_true, ite_false, h]
  num_goal
  simp only [show (12.0 : ℝ) = 12 by norm_num]
  have e : 12 / π * (θ + arccos (sin θ * cos (π / 4)) - π / 2) = M θ := rfl
  have e' : 1 - cos (arctan (1 / cos θ)) = den θ := rfl
  rw [e, e']
  have c := cos_arctan_pos (M θ)
  have t : sin (arctan (M θ)) = M θ * cos (arctan (M θ)) := by
    have := tan_arctan (M θ)
    rw [tan_eq_sin_div_cos, div_eq_iff c.ne'] at this; exact this
  have r : √((1 - cos φ) / (cos (arctan (M θ)) * cos (arctan (M θ))) / den θ) * cos (arctan (M θ)) = X (cos φ) θ := by
    unfold X
    rw [show (1 - cos φ) / (cos (arctan (M θ)) * cos (arctan (M θ))) / den θ = (1 - cos φ) / den θ / cos (arctan (M θ)) ^ 2 by
      rw [sq, div_right_comm], sqrt_div' _ (sq_nonneg _), sqrt_sq c.le, div_mul_cancel₀ _ c.ne']
  generalize √((1 - cos φ) / (cos (arctan (M θ)) * cos (arctan (M θ))) / den θ) = T at *
  have r' : T * sin (arctan (M θ)) = X (cos φ) θ * M θ := by rw [t, ← r]; ring
  unfold spot PI_HALFPI
  rcases k <;> simp only [Area.x1c, Area.x1s, num_pi, fracPi2_real, nadd] <;> congr 2
  · linear_combination r
  · linear_combination r'
  · rw [cos_add_pi_div_two]; linear_combination -r'
  · rw [sin_add_pi_div_two]; linear_combination r
  · rw [cos_add_pi]; linear_combination -r
  · rw [sin_add_pi]; linear_combination -r'
  · rw [← add_assoc, cos_add_pi_div_two, sin_add_pi]; linear_combination r'
  · rw [← add_assoc, sin_add_pi_div_two, cos_add_pi]; linear_combination -r

private theorem x1_spot_inj {C C' θ θ' : ℝ} {k k' : Area} (hC : C < 1) (hC' : C' < 1) (h : |θ| < π / 4) (h' : |θ'| < π / 4)
    (e : spot C θ k = spot C' θ' k') : C = C' ∧ θ = θ' ∧ k = k' := by
  have hπ := pi_pos
  have d := x1_den_pos (h.trans (by linarith))
  have d' := x1_den_pos (h'.trans (by linarith))
  have x0 : 0 < X C θ := sqrt_pos.mpr (div_pos (by linarith) d)
  have x0' : 0 < X C' θ' := sqrt_pos.mpr (div_pos (by linarith) d')
  have xx : X C θ ^ 2 = (1 - C) / den θ := sq_sqrt (div_pos (by linarith) d).le
  have xx' : X C' θ' ^ 2 = (1 - C') / den θ' := sq_sqrt (div_pos (by linarith) d').le
  have m := x1_M_lt h
  have m' := x1_M_lt h'
  have y : |X C θ * M θ| < X C θ := by rw [abs_mul, abs_of_pos x0]; exact mul_lt_of_lt_one_right x0 m
  have y' : |X C' θ' * M θ'| < X C' θ' := by rw [abs_mul, abs_of_pos x0']; exact mul_lt_of_lt_one_right x0' m'
  have key : X C θ = X C' θ' ∧ X C θ * M θ = X C' θ' * M θ' ∧ k = k' := by
    have y := abs_lt.mp y
    have y' := abs_lt.mp y'
    unfold spot at e
    simp only [Prod.mk.injEq] at e
    generalize X C θ * M θ = v at *
    generalize X C' θ' * M θ' = v' at *
    generalize X C θ = u at *
    generalize X C' θ' = u' at *
    obtain ⟨e1, e2⟩ := e
    rcases k <;> rcases k' <;> simp only [Area.x1c, Area.x1s] at e1 e2 <;>
      first
      | exact ⟨by linarith, by linarith, rfl⟩
      | (exfalso; linarith)
  obtain ⟨a, b, c⟩ := key
  rw [← a] at b
  have b := mul_left_cancel₀ x0.ne' b
  have ht : θ = θ' := x1_M_mono.injOn ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩ ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2.le⟩ b
  refine ⟨?_, ht, c⟩
  rw [a, xx', ← ht] at xx
  have := (div_left_inj' d.ne').mp xx
  linarith

/-- A face, from the cosine of the distance to its centre and from the direction around it. -/
private theorem x1_face_area (o : Qsc ℝ) (hs : o.ellipsoidal = false) {D : Set (ℝ × ℝ)} (C : ℝ × ℝ → ℝ)
    (H : ∀ p ∈ D, ∃ (k : Area) (Θ : ℝ × ℝ → ℝ) (cl cp tl tp : ℝ), |Θ p| < π / 4 ∧ C p < 1 ∧
      (∀ᶠ q in 𝓝 p, ∃ φ, cos φ = C q ∧ o.face_angles q.2 q.1 = (φ, Θ q, k)) ∧
      HasFDerivAt C (cl • ContinuousLinearMap.fst ℝ ℝ ℝ + cp • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      HasFDerivAt Θ (tl • ContinuousLinearMap.fst ℝ ℝ ℝ + tp • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧ |cl * tp - cp * tl| = cos p.2)
    (I : ∀ p ∈ D, ∀ q ∈ D, C p = C q → (o.face_angles p.2 p.1).2 = (o.face_angles q.2 q.1).2 → p = q) :
    Keeps o.forward D (6 / π) := by
  have hπ := pi_pos
  set F : ℝ × ℝ → ℝ × ℝ := fun q => spot (cos (o.face_angles q.2 q.1).1) (o.face_angles q.2 q.1).2.1 (o.face_angles q.2 q.1).2.2 with hF
  have key : ∀ p ∈ D, ∃ xl xp yl yp : ℝ, HasFDerivAt F
      ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧ |xl * yp - xp * yl| = 6 / π * cos p.2 := by
    intro p hp
    obtain ⟨k, Θ, cl, cp, tl, tp, h1, h2, ev, dC, dT, j⟩ := H p hp
    have h3 : |Θ p| < π / 2 := h1.trans (by linarith)
    have d0 := x1_den_pos h3
    have pos : 0 < (1 - C p) / den (Θ p) := div_pos (by linarith) d0
    have x0 : 0 < X (C p) (Θ p) := sqrt_pos.mpr pos
    have dd := (x1_den_diff h3).hasDerivAt.comp_hasFDerivAt p dT
    have dm : HasFDerivAt (fun q => M (Θ q)) _ p := (x1_M_deriv h3).comp_hasFDerivAt p dT
    have s := x1_unit k
    set α := 1 / (2 * X (C p) (Θ p)) * (-(den (Θ p))⁻¹) with hα
    set β := 1 / (2 * X (C p) (Θ p)) * ((1 - C p) * (-(den (Θ p) ^ 2)⁻¹ * deriv den (Θ p))) with hβ
    set m := X (C p) (Θ p) * (12 / π * den (Θ p)) with hm
    have dX : HasFDerivAt (fun q => X (C q) (Θ q)) (α • (cl • ContinuousLinearMap.fst ℝ ℝ ℝ + cp • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        β • (tl • ContinuousLinearMap.fst ℝ ℝ ℝ + tp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have d1 : HasFDerivAt (fun q => (1 - C q) / den (Θ q))
          ((-(den (Θ p))⁻¹) • (cl • ContinuousLinearMap.fst ℝ ℝ ℝ + cp • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            ((1 - C p) * (-(den (Θ p) ^ 2)⁻¹ * deriv den (Θ p))) • (tl • ContinuousLinearMap.fst ℝ ℝ ℝ + tp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
        have i : HasFDerivAt (fun q => (den (Θ q))⁻¹) _ p := (hasDerivAt_inv d0.ne').comp_hasFDerivAt p dd
        have := (dC.const_sub 1).fun_mul i
        simp only [← div_eq_mul_inv] at this
        refine this.congr_fderiv ?_
        ext <;> simp <;> ring
      refine (d1.sqrt pos.ne').congr_fderiv ?_
      rw [smul_add, smul_smul, smul_smul]
      rfl
    have dY := dX.fun_mul dm
    have ds := ((dX.const_mul k.x1c).fun_sub (dY.const_mul k.x1s)).prodMk ((dX.const_mul k.x1s).fun_add (dY.const_mul k.x1c))
    refine ⟨k.x1c * (α * cl + β * tl) - k.x1s * ((α * cl + β * tl) * M (Θ p) + m * tl),
      k.x1c * (α * cp + β * tp) - k.x1s * ((α * cp + β * tp) * M (Θ p) + m * tp),
      k.x1s * (α * cl + β * tl) + k.x1c * ((α * cl + β * tl) * M (Θ p) + m * tl),
      k.x1s * (α * cp + β * tp) + k.x1c * ((α * cp + β * tp) * M (Θ p) + m * tp), ?_, ?_⟩
    · refine (ds.congr_of_eventuallyEq ?_).congr_fderiv ?_
      · filter_upwards [ev] with q ⟨φ, hφ, hq⟩
        simp only [hF, hq, hφ, spot]
      · rw [hm]
        clear_value α β
        ext <;> simp <;> ring
    · have am : α * m = -(6 / π) := by rw [hα, hm]; field_simp; ring
      rw [show (k.x1c * (α * cl + β * tl) - k.x1s * ((α * cl + β * tl) * M (Θ p) + m * tl)) *
          (k.x1s * (α * cp + β * tp) + k.x1c * ((α * cp + β * tp) * M (Θ p) + m * tp)) -
          (k.x1c * (α * cp + β * tp) - k.x1s * ((α * cp + β * tp) * M (Θ p) + m * tp)) *
          (k.x1s * (α * cl + β * tl) + k.x1c * ((α * cl + β * tl) * M (Θ p) + m * tl)) = -(6 / π) * (cl * tp - cp * tl) by
        linear_combination (cl * tp - cp * tl) * am + (α * m * (cl * tp - cp * tl)) * s, abs_mul, j, abs_neg, abs_of_pos (by positivity)]
  choose! xl xp yl yp dF hJ using key
  refine x1_keeps F xl xp yl yp (by positivity) (fun p _ => x1_forward_eq o hs rfl) (fun p hp q hq e => ?_) dF hJ
  obtain ⟨k, Θ, -, -, -, -, h1, h2, ev, -⟩ := H p hp
  obtain ⟨k', Θ', -, -, -, -, h1', h2', ev', -⟩ := H q hq
  obtain ⟨φ, a, b⟩ := ev.self_of_nhds
  obtain ⟨φ', a', b'⟩ := ev'.self_of_nhds
  simp only [hF, b, b', a, a'] at e
  obtain ⟨c, t, kk⟩ := x1_spot_inj h2 h2' h1 h1' e
  exact I p hp q hq c (by rw [b, b', t, kk])

/-! ## The six faces -/

private theorem x1_equat {φ b c : ℝ} {k : Area} (hφ : 1.0e-10 ≤ φ) (h : |k.x1c * c - k.x1s * b| < k.x1c * b + k.x1s * c) :
    equat_theta φ c b = (arctan ((k.x1c * c - k.x1s * b) / (k.x1c * b + k.x1s * c)), k) := by
  have hπ := pi_pos
  set v := k.x1c * c - k.x1s * b with hv
  set u := k.x1c * b + k.x1s * c with hu
  have u0 : 0 < u := (abs_nonneg _).trans_lt h
  set t := arctan (v / u) with ht
  have h' := abs_lt.mp h
  have t1 : t < π / 4 := by
    rw [ht, ← arctan_one]; exact arctan_strictMono ((div_lt_one u0).mpr h'.2)
  have t2 : -(π / 4) < t := by
    rw [ht, ← arctan_one, ← arctan_neg]; exact arctan_strictMono (by rw [lt_div_iff₀ u0]; linarith)
  have c0 : 0 < cos t := cos_arctan_pos _
  have e : v = u / cos t * sin t := by
    have := tan_arctan (v / u)
    rw [← ht, tan_eq_sin_div_cos] at this
    field_simp at this ⊢; linarith
  have e' : u = u / cos t * cos t := by field_simp
  have r0 : 0 < u / cos t := by positivity
  have un := x1_unit k
  have hb : b = u / cos t * (k.x1c * cos t - k.x1s * sin t) := by linear_combination (-b) * un + k.x1c * e' - k.x1s * e + k.x1c * hu - k.x1s * hv
  have hc : c = u / cos t * (k.x1s * cos t + k.x1c * sin t) := by linear_combination (-c) * un + k.x1s * e' + k.x1c * e + k.x1s * hu + k.x1c * hv
  generalize u / cos t = r at *
  unfold equat_theta EPS10
  simp only [num_abs, num_atan2, fracPi2_real, fracPi4_real, num_pi, Id.run, pure, show (0.0 : ℝ) = 0 by norm_num]
  rw [ite_eq_right (not_lt.mpr hφ)]
  rcases k with _ | _ | _ | _ <;> simp only [Area.x1c, Area.x1s] at hb hc
  · rw [arg_of (θ := t) r0 (by rw [hb]; ring) (by rw [hc]; ring) (by linarith) (by linarith), ite_eq_left (abs_le.mpr ⟨t2.le, t1.le⟩)]
  · rw [arg_of (θ := t + π / 2) r0 (by rw [hb, cos_add_pi_div_two]; ring) (by rw [hc, sin_add_pi_div_two]; ring) (by linarith) (by linarith),
      ite_eq_right (by rw [not_le, lt_abs]; left; linarith), ite_eq_left ⟨by linarith, by linarith⟩, add_sub_cancel_right]
  · rcases le_or_gt t 0 with h0 | h0
    · rw [arg_of (θ := t + π) r0 (by rw [hb, cos_add_pi]; ring) (by rw [hc, sin_add_pi]; ring) (by linarith) (by linarith),
        ite_eq_right (by rw [not_le, lt_abs]; left; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left (.inl (by linarith)),
        ite_eq_left (show t + π ≥ 0 by linarith), add_sub_cancel_right]
    · rw [arg_of (θ := t - π) r0 (by rw [hb, cos_sub_pi]; ring) (by rw [hc, sin_sub_pi]; ring) (by linarith) (by linarith),
        ite_eq_right (by rw [not_le, lt_abs]; right; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_left (.inr (by linarith)),
        ite_eq_right (show ¬ t - π ≥ 0 by linarith), sub_add_cancel]
  · rw [arg_of (θ := t - π / 2) r0 (by rw [hb, cos_sub_pi_div_two]; ring) (by rw [hc, sin_sub_pi_div_two]; ring) (by linarith) (by linarith),
      ite_eq_right (by rw [not_le, lt_abs]; right; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith),
      ite_eq_right (by rintro (h | h) <;> linarith), sub_add_cancel]

private theorem x1_quarter {b c : ℝ} (h : |c| ≠ |b|) : ∃ k : Area, |k.x1c * c - k.x1s * b| < k.x1c * b + k.x1s * c := by
  rcases lt_or_gt_of_ne h with h | h
  · rcases le_or_gt 0 b with h0 | h0
    · exact ⟨.A0, by simpa [Area.x1c, Area.x1s, abs_of_nonneg h0] using h⟩
    · exact ⟨.A2, by simpa [Area.x1c, Area.x1s, abs_of_neg h0] using h⟩
  · rcases le_or_gt 0 c with h0 | h0
    · exact ⟨.A1, by simpa [Area.x1c, Area.x1s, abs_of_nonneg h0] using h⟩
    · exact ⟨.A3, by simpa [Area.x1c, Area.x1s, abs_of_neg h0] using h⟩

private theorem x1_shift_eq (l o : ℝ) : sin (shift_lon l o) = sin (l + o) ∧ cos (shift_lon l o) = cos (l + o) := by
  unfold shift_lon
  simp only [Id.run, pure, num_pi, tau_real, nadd, nneg, nsub]
  split_ifs
  · exact ⟨sin_add_two_pi _, cos_add_two_pi _⟩
  · exact ⟨sin_sub_two_pi _, cos_sub_two_pi _⟩
  · exact ⟨rfl, rfl⟩

private theorem x1_side_angles (o : Qsc ℝ) (ht : o.face ≠ .Top) (hb : o.face ≠ .Bottom) (l p : ℝ) :
    o.face_angles p l = (arccos (cos p * cos l), (equat_theta (arccos (cos p * cos l)) (sin p) (cos p * sin l)).1,
      (equat_theta (arccos (cos p * cos l)) (sin p) (cos p * sin l)).2) := by
  have a1 := x1_shift_eq l (π / 2)
  have a2 := x1_shift_eq l π
  have a3 := x1_shift_eq l (-(π / 2))
  rw [sin_add_pi_div_two, cos_add_pi_div_two] at a1
  rw [sin_add_pi, cos_add_pi] at a2
  rw [← sub_eq_add_neg, sin_sub_pi_div_two, cos_sub_pi_div_two] at a3
  unfold Qsc.face_angles
  rcases hf : o.face with _ | _ | _ | _ | _ | _
  · simp only [num_sin, num_cos, num_acos, nmul]
  · simp only [num_sin, num_cos, num_acos, nmul, nneg, fracPi2_real, a1, mul_neg, neg_neg]
  · simp only [num_sin, num_cos, num_acos, nmul, nneg, num_pi, a2, mul_neg, neg_neg]
  · simp only [num_sin, num_cos, num_acos, nmul, nneg, fracPi2_real, a3, mul_neg, neg_neg]
  · exact absurd hf ht
  · exact absurd hf hb

/-- **The four faces around the equator**, on the sphere: off the centre of the face and off the diagonals (where the formula
changes), no two points of the globe share a place and every region has on the map `6/π` times its area. -/
theorem x1_qsc_side (o : Qsc ℝ) (hs : o.ellipsoidal = false) (ht : o.face ≠ .Top) (hb : o.face ≠ .Bottom) :
    Keeps o.forward {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < arccos (cos p.2 * cos p.1) ∧ |sin p.2| ≠ |cos p.2 * sin p.1|} (6 / π) := by
  have len : ∀ l p : ℝ, (cos p * cos l) ^ 2 + (cos p * sin l) ^ 2 + sin p ^ 2 = 1 := fun l p => by
    linear_combination cos p ^ 2 * sin_sq_add_cos_sq l + sin_sq_add_cos_sq p
  have ac : ∀ l p : ℝ, cos (arccos (cos p * cos l)) = cos p * cos l := fun l p => by
    have h : |cos p * cos l| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul (abs_cos_le_one p) (abs_cos_le_one l) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  refine x1_face_area o hs (fun q => cos q.2 * cos q.1) (fun p hp => ?_) fun p hp q hq hC e => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨k, hk⟩ := x1_quarter h4
    have u0 := (abs_nonneg _).trans_lt hk
    have un := x1_unit k
    have hπ := pi_pos
    have c2 : HasFDerivAt (fun q : ℝ × ℝ => cos q.2) ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      x1_total (by fun_prop) (hasDerivAt_const p.1 (cos p.2)) (hasDerivAt_cos p.2)
    have c3 : HasFDerivAt (fun q : ℝ × ℝ => sin q.2) ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      x1_total (by fun_prop) (hasDerivAt_const p.1 (sin p.2)) (hasDerivAt_sin p.2)
    have dC : HasFDerivAt (fun q : ℝ × ℝ => cos q.2 * cos q.1) _ p :=
      x1_total (by fun_prop) ((hasDerivAt_cos p.1).const_mul (cos p.2)) ((hasDerivAt_cos p.2).mul_const (cos p.1))
    have db : HasFDerivAt (fun q : ℝ × ℝ => cos q.2 * sin q.1) _ p :=
      x1_total (by fun_prop) ((hasDerivAt_sin p.1).const_mul (cos p.2)) ((hasDerivAt_cos p.2).mul_const (sin p.1))
    set V : ℝ × ℝ → ℝ := fun q => k.x1c * sin q.2 - k.x1s * (cos q.2 * sin q.1) with hV
    set U : ℝ × ℝ → ℝ := fun q => k.x1c * (cos q.2 * sin q.1) + k.x1s * sin q.2 with hU
    have u0 : 0 < U p := u0
    have hk' : |V p| < U p := hk
    have dV : DifferentiableAt ℝ V p := by fun_prop
    have dU : DifferentiableAt ℝ U p := by fun_prop
    have dT : DifferentiableAt ℝ (fun q => arctan (V q / U q)) p := by
      have := dV.fun_mul (dU.fun_inv u0.ne')
      simp only [← div_eq_mul_inv] at this
      exact this.arctan
    have vl : HasDerivAt (fun l => V (l, p.2)) (-(k.x1s * (cos p.2 * cos p.1))) p.1 := by
      simpa [hV] using (((hasDerivAt_sin p.1).const_mul (cos p.2)).const_mul k.x1s).const_sub (k.x1c * sin p.2)
    have ul : HasDerivAt (fun l => U (l, p.2)) (k.x1c * (cos p.2 * cos p.1)) p.1 := by
      simpa [hU] using (((hasDerivAt_sin p.1).const_mul (cos p.2)).const_mul k.x1c).add_const (k.x1s * sin p.2)
    have vp : HasDerivAt (fun q => V (p.1, q)) (k.x1c * cos p.2 - k.x1s * (-sin p.2 * sin p.1)) p.2 :=
      ((hasDerivAt_sin p.2).const_mul k.x1c).fun_sub (((hasDerivAt_cos p.2).mul_const (sin p.1)).const_mul k.x1s)
    have up : HasDerivAt (fun q => U (p.1, q)) (k.x1c * (-sin p.2 * sin p.1) + k.x1s * cos p.2) p.2 :=
      (((hasDerivAt_cos p.2).mul_const (sin p.1)).const_mul k.x1c).fun_add ((hasDerivAt_sin p.2).const_mul k.x1s)
    refine ⟨k, fun q => arctan (V q / U q), _, _, _, _, ?_, ?_, ?_, dC, x1_total dT ((vl.div ul u0.ne').arctan) ((vp.div up u0.ne').arctan), ?_⟩
    · have h' := abs_lt.mp hk'
      rw [abs_lt]
      constructor
      · rw [← arctan_one, ← arctan_neg]; exact arctan_strictMono (by rw [lt_div_iff₀ u0]; linarith)
      · rw [← arctan_one]; exact arctan_strictMono ((div_lt_one u0).mpr h'.2)
    · show cos p.2 * cos p.1 < 1
      by_contra h
      have : arccos (cos p.2 * cos p.1) = 0 := arccos_eq_zero.mpr (not_lt.mp h)
      rw [this] at h3; norm_num at h3
    · have n1 : ∀ᶠ q in 𝓝 p, |V q| < U q := (dV.continuousAt.abs).eventually_lt dU.continuousAt hk'
      have n2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 1.0e-10 < arccos (cos q.2 * cos q.1) :=
        (continuous_arccos.comp ((continuous_cos.comp continuous_snd).mul (continuous_cos.comp continuous_fst))).continuousAt.eventually
          (lt_mem_nhds h3)
      filter_upwards [n1, n2] with q a b
      exact ⟨_, ac _ _, by rw [x1_side_angles o ht hb, x1_equat b.le a]⟩
    · have l1 := len p.1 p.2
      have py := sin_sq_add_cos_sq p.1
      have sq0 : U p ^ 2 + V p ^ 2 = 1 - (cos p.2 * cos p.1) ^ 2 := by
        simp only [hU, hV]; linear_combination l1 + ((cos p.2 * sin p.1) ^ 2 + sin p.2 ^ 2) * un
      have s0 : 0 < U p ^ 2 + V p ^ 2 := by positivity
      have eU : U p = k.x1c * (cos p.2 * sin p.1) + k.x1s * sin p.2 := rfl
      have eV : V p = k.x1c * sin p.2 - k.x1s * (cos p.2 * sin p.1) := rfl
      have hc := x1_cos h2
      rw [show ∀ x : ℝ, |x| = cos p.2 ↔ |x| = |-cos p.2| from fun x => by rw [abs_neg, abs_of_pos hc]]
      congr 1
      have u1 := u0.ne'
      have e1 : (1 + (V p / U p) ^ 2) = (U p ^ 2 + V p ^ 2) / U p ^ 2 := by field_simp
      have t : ∀ N, 1 / ((U p ^ 2 + V p ^ 2) / U p ^ 2) * (N / U p ^ 2) = N / (U p ^ 2 + V p ^ 2) := fun N => by field_simp
      have py2 := sin_sq_add_cos_sq p.2
      simp only [Pi.div_apply, Prod.mk.eta]
      rw [e1, t, t, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff s0.ne', sq0, eU, eV]
      linear_combination (-(cos p.2 * sin p.1 ^ 2 * (cos p.2 ^ 2 + sin p.2 ^ 2) + sin p.2 ^ 2 * cos p.1 ^ 2 * cos p.2)) * un -
        cos p.2 * (sin p.1 ^ 2 + cos p.1 ^ 2) * py2 - cos p.2 * py
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨h1', h2', h3', h4'⟩ := hq
    obtain ⟨k, hk⟩ := x1_quarter h4
    obtain ⟨k', hk'⟩ := x1_quarter h4'
    rw [x1_side_angles o ht hb, x1_side_angles o ht hb, x1_equat h3.le hk, x1_equat h3'.le hk'] at e
    simp only [Prod.mk.injEq] at e hC
    obtain ⟨e1, rfl⟩ := e
    have u0 := (abs_nonneg _).trans_lt hk
    have u0' := (abs_nonneg _).trans_lt hk'
    have e1 := arctan_injective e1
    have un := x1_unit k
    have l1 := len p.1 p.2
    have l2 := len q.1 q.2
    rw [hC] at l1
    set b := cos p.2 * sin p.1 with hb'
    set b' := cos q.2 * sin q.1 with hb''
    set v := k.x1c * sin p.2 - k.x1s * b with hv
    set u := k.x1c * b + k.x1s * sin p.2 with hu
    set v' := k.x1c * sin q.2 - k.x1s * b' with hv'
    set u' := k.x1c * b' + k.x1s * sin q.2 with hu'
    have s1 : u ^ 2 + v ^ 2 = u' ^ 2 + v' ^ 2 := by
      rw [hu, hv, hu', hv']; linear_combination l1 - l2 + (b ^ 2 + sin p.2 ^ 2 - b' ^ 2 - sin q.2 ^ 2) * un
    have s2 : v * u' = v' * u := by field_simp at e1; linarith
    have s3 : u = u' := by
      have a : (u ^ 2 - u' ^ 2) * (u ^ 2 + v ^ 2) = 0 := by linear_combination u ^ 2 * s1 - (v * u' + v' * u) * s2
      have a : u ^ 2 - u' ^ 2 = 0 := (mul_eq_zero.mp a).resolve_right (by positivity)
      have a : (u - u') * (u + u') = 0 := by linear_combination a
      linarith [(mul_eq_zero.mp a).resolve_right (by positivity)]
    have s4 : v = v' := by rw [← s3] at s2; exact mul_right_cancel₀ u0.ne' s2
    have t1 : b = b' := by linear_combination (-(b - b')) * un + k.x1c * s3 - k.x1s * s4 + k.x1c * hu - k.x1c * hu' - k.x1s * hv + k.x1s * hv'
    have t2 : sin p.2 = sin q.2 := by
      linear_combination (-(sin p.2 - sin q.2)) * un + k.x1s * s3 + k.x1c * s4 + k.x1s * hu - k.x1s * hu' + k.x1c * hv - k.x1c * hv'
    have := x1_point h1 h1' h2 h2' t2 hC t1
    exact Prod.ext this.1 this.2

private theorem x1_pole_face (o : Qsc ℝ) (hs : o.ellipsoidal = false) (s : ℝ) (h1 : s = 1 ∨ s = -1)
    (H : ∀ l, |l| < π → |l| ≠ π / 4 → |l| ≠ π / 2 + π / 4 → ∃ (k : Area) (c a b : ℝ), l ∈ Ioo a b ∧
      ∀ l' ∈ Ioo a b, |s * l' + c| < π / 4 ∧ ∀ p, o.face_angles p l' = (π / 2 - s * p, s * l' + c, k))
    (I : ∀ l l', |l| < π → |l'| < π → |l| ≠ π / 4 → |l| ≠ π / 2 + π / 4 → |l'| ≠ π / 4 → |l'| ≠ π / 2 + π / 4 →
      (o.face_angles 0 l).2 = (o.face_angles 0 l').2 → l = l') :
    Keeps o.forward {p | |p.1| < π ∧ |p.2| < π / 2 ∧ |p.1| ≠ π / 4 ∧ |p.1| ≠ π / 2 + π / 4} (6 / π) := by
  have ss : s * s = 1 := by rcases h1 with rfl | rfl <;> norm_num
  have sn : ∀ p, sin (s * p) = s * sin p := fun p => by rcases h1 with rfl | rfl <;> simp
  refine x1_face_area o hs (fun q => s * sin q.2) (fun p hp => ?_) fun p hp q hq hC e => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨k, c, a, b, hl, ev⟩ := H p.1 h1 h3 h4
    refine ⟨k, fun q => s * q.1 + c, 0, s * cos p.2, s, 0, (ev _ hl).1, ?_, ?_, x1_total (by fun_prop) (hasDerivAt_const p.1 (s * sin p.2)) ((hasDerivAt_sin p.2).const_mul s),
      x1_total (by fun_prop) (by simpa using ((hasDerivAt_id p.1).const_mul s).add_const c) (hasDerivAt_const p.2 (s * p.1 + c)), ?_⟩
    · have := abs_lt.mp (not_le.mp (abs_sin_lt h2))
      show s * sin p.2 < 1
      rcases ‹s = 1 ∨ s = -1› with rfl | rfl <;> linarith
    · filter_upwards [(continuous_fst.tendsto p).eventually (Ioo_mem_nhds hl.1 hl.2)] with q hq
      exact ⟨_, by rw [cos_pi_div_two_sub, sn], (ev _ hq).2 _⟩
    · rw [show 0 * 0 - s * cos p.2 * s = -cos p.2 by linear_combination (-cos p.2) * ss, abs_neg, abs_of_pos (x1_cos h2)]
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨h1', h2', h3', h4'⟩ := hq
    have a := abs_lt.mp h2
    have a' := abs_lt.mp h2'
    have e1 : p.2 = q.2 := injOn_sin ⟨a.1.le, a.2.le⟩ ⟨a'.1.le, a'.2.le⟩ (by
      linear_combination s * hC - (sin p.2 - sin q.2) * ss)
    obtain ⟨k, c, a, b, hl, ev⟩ := H p.1 h1 h3 h4
    obtain ⟨k', c', a', b', hl', ev'⟩ := H q.1 h1' h3' h4'
    refine Prod.ext (I p.1 q.1 h1 h1' h3 h4 h3' h4' ?_) e1
    rw [(ev _ hl).2, (ev' _ hl').2] at e ⊢
    exact e

private theorem x1_five {l : ℝ} (h : |l| < π) (h1 : |l| ≠ π / 4) (h2 : |l| ≠ π / 2 + π / 4) :
    l ∈ Ioo (π / 4) (π / 2 + π / 4) ∨ l ∈ Ioo (π / 2 + π / 4) π ∨ l ∈ Ioo (-π) (-(π / 2 + π / 4)) ∨
      l ∈ Ioo (-(π / 2 + π / 4)) (-(π / 4)) ∨ l ∈ Ioo (-(π / 4)) (π / 4) := by
  have hπ := pi_pos
  have h := abs_lt.mp h
  rcases le_total 0 l with h0 | h0
  · rw [abs_of_nonneg h0] at h1 h2
    rcases lt_or_gt_of_ne h1 with a | a
    · exact .inr (.inr (.inr (.inr ⟨by linarith, a⟩)))
    · rcases lt_or_gt_of_ne h2 with b | b
      · exact .inl ⟨a, b⟩
      · exact .inr (.inl ⟨b, h.2⟩)
  · rw [abs_of_nonpos h0] at h1 h2
    rcases lt_or_gt_of_ne h1 with a | a
    · exact .inr (.inr (.inr (.inr ⟨by linarith, by linarith⟩)))
    · rcases lt_or_gt_of_ne h2 with b | b
      · exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith⟩)))
      · exact .inr (.inr (.inl ⟨h.1, by linarith⟩))

/-- What the top face does with a longitude. -/
private theorem x1_top_angles (o : Qsc ℝ) (hf : o.face = .Top) (p l : ℝ) :
    (l ∈ Ioo (π / 4) (π / 2 + π / 4) → o.face_angles p l = (π / 2 - p, l - π / 2, .A0)) ∧
    (l ∈ Ioo (π / 2 + π / 4) π → o.face_angles p l = (π / 2 - p, l - π, .A1)) ∧
    (l ∈ Ioo (-π) (-(π / 2 + π / 4)) → o.face_angles p l = (π / 2 - p, l + π, .A1)) ∧
    (l ∈ Ioo (-(π / 2 + π / 4)) (-(π / 4)) → o.face_angles p l = (π / 2 - p, l + π / 2, .A2)) ∧
    (l ∈ Ioo (-(π / 4)) (π / 4) → o.face_angles p l = (π / 2 - p, l, .A3)) := by
  have hπ := pi_pos
  unfold Qsc.face_angles
  simp only [hf]
  num_goal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, b⟩
  · rw [ite_eq_left ⟨a.le, b.le⟩]
  · rw [ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left (.inl a), ite_eq_left (by linarith)]
  · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_left (.inr b.le), ite_eq_right (by linarith)]
  · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro (h | h) <;> linarith), ite_eq_left ⟨a, b.le⟩]
  · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro (h | h) <;> linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith)]

private theorem x1_bottom_angles (o : Qsc ℝ) (hf : o.face = .Bottom) (p l : ℝ) :
    (l ∈ Ioo (π / 4) (π / 2 + π / 4) → o.face_angles p l = (π / 2 + p, -l + π / 2, .A0)) ∧
    (l ∈ Ioo (π / 2 + π / 4) π → o.face_angles p l = (π / 2 + p, -l + π, .A3)) ∧
    (l ∈ Ioo (-π) (-(π / 2 + π / 4)) → o.face_angles p l = (π / 2 + p, -l - π, .A3)) ∧
    (l ∈ Ioo (-(π / 2 + π / 4)) (-(π / 4)) → o.face_angles p l = (π / 2 + p, -l - π / 2, .A2)) ∧
    (l ∈ Ioo (-(π / 4)) (π / 4) → o.face_angles p l = (π / 2 + p, -l, .A1)) := by
  have hπ := pi_pos
  unfold Qsc.face_angles
  simp only [hf]
  num_goal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, b⟩
  · rw [ite_eq_left ⟨a.le, b.le⟩]
  · rw [ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith),
      ite_eq_left (by linarith)]
  · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith),
      ite_eq_right (by linarith)]
  · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left ⟨b, a.le⟩]
  · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_left ⟨b, a.le⟩]

/-- **The two polar faces** on the sphere: off the diagonals, no two points of the globe share a place and every region has on the
map `6/π` times its area. -/
theorem x1_qsc_pole (o : Qsc ℝ) (hs : o.ellipsoidal = false) (hf : o.face = .Top ∨ o.face = .Bottom) :
    Keeps o.forward {p | |p.1| < π ∧ |p.2| < π / 2 ∧ |p.1| ≠ π / 4 ∧ |p.1| ≠ π / 2 + π / 4} (6 / π) := by
  have hπ := pi_pos
  rcases hf with hf | hf
  · have A := x1_top_angles o hf
    refine x1_pole_face o hs 1 (.inl rfl) (fun l h h1 h2 => ?_) (fun l l' h h' h1 h2 h1' h2' e => ?_)
    · rcases x1_five h h1 h2 with m | m | m | m | m
      · exact ⟨_, -(π / 2), _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1], by linarith [m.2]⟩, fun p => by rw [(A p l').1 m, one_mul, one_mul, sub_eq_add_neg l']⟩⟩
      · exact ⟨_, -π, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1], by linarith [m.2]⟩, fun p => by rw [(A p l').2.1 m, one_mul, one_mul, sub_eq_add_neg l']⟩⟩
      · exact ⟨_, π, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1], by linarith [m.2]⟩, fun p => by rw [(A p l').2.2.1 m, one_mul, one_mul]⟩⟩
      · exact ⟨_, π / 2, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1], by linarith [m.2]⟩, fun p => by rw [(A p l').2.2.2.1 m, one_mul, one_mul]⟩⟩
      · exact ⟨_, 0, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1], by linarith [m.2]⟩, fun p => by rw [(A p l').2.2.2.2 m, one_mul, one_mul, add_zero]⟩⟩
    · rcases x1_five h h1 h2 with m | m | m | m | m <;> rcases x1_five h' h1' h2' with m' | m' | m' | m' | m' <;>
        simp only [A 0 l, A 0 l', m, m', Prod.mk.injEq, reduceCtorEq, and_true, and_false] at e <;>
        obtain ⟨m1, m2⟩ := m <;> obtain ⟨m3, m4⟩ := m' <;> linarith
  · have A := x1_bottom_angles o hf
    refine x1_pole_face o hs (-1) (.inr rfl) (fun l h h1 h2 => ?_) (fun l l' h h' h1 h2 h1' h2' e => ?_)
    · rcases x1_five h h1 h2 with m | m | m | m | m
      · exact ⟨_, π / 2, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1, m.2], by linarith [m.1, m.2]⟩, fun p => by rw [(A p l').1 m, neg_one_mul, neg_one_mul, sub_neg_eq_add]⟩⟩
      · exact ⟨_, π, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1, m.2], by linarith [m.1, m.2]⟩, fun p => by rw [(A p l').2.1 m, neg_one_mul, neg_one_mul, sub_neg_eq_add]⟩⟩
      · exact ⟨_, -π, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1, m.2], by linarith [m.1, m.2]⟩, fun p => by rw [(A p l').2.2.1 m, neg_one_mul, neg_one_mul, sub_neg_eq_add, sub_eq_add_neg (-l')]⟩⟩
      · exact ⟨_, -(π / 2), _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1, m.2], by linarith [m.1, m.2]⟩, fun p => by rw [(A p l').2.2.2.1 m, neg_one_mul, neg_one_mul, sub_neg_eq_add, sub_eq_add_neg (-l')]⟩⟩
      · exact ⟨_, 0, _, _, m, fun l' m => ⟨abs_lt.mpr ⟨by linarith [m.1, m.2], by linarith [m.1, m.2]⟩, fun p => by rw [(A p l').2.2.2.2 m, neg_one_mul, neg_one_mul, sub_neg_eq_add, add_zero]⟩⟩
    · rcases x1_five h h1 h2 with m | m | m | m | m <;> rcases x1_five h' h1' h2' with m' | m' | m' | m' | m' <;>
        simp only [A 0 l, A 0 l', m, m', Prod.mk.injEq, reduceCtorEq, and_true, and_false] at e <;>
        obtain ⟨m1, m2⟩ := m <;> obtain ⟨m3, m4⟩ := m' <;> linarith

end ProjModel.Gen.projections.qsc
