import ProjProofs.LemmasA
import ProjModel.Gen.projections.interrupt.s02

/-! # Goode's interrupted maps: twelve lobes that together show the whole globe without changing an area -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X1Lobes

open Real MeasureTheory Set ProjModel.LotA Gen.projections Gen.projections.interrupt

/-- The area on the unit sphere of a region given in longitude and latitude. -/
noncomputable def sphereArea (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (cos p.2)

/-- The inverse `g` takes a region `R` of the plane one to one onto `D`, and every piece of it to a region of the same area. -/
def Draws {ε : Type} (g : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) : Prop :=
  ∃ (R : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ × ℝ), (∀ q ∈ R, g q.1 q.2 = .ok (G q)) ∧ BijOn G R D ∧
    ∀ T ⊆ R, MeasurableSet T → sphereArea (G '' T) = volume T

/-- The places between two meridians and two parallels, given by the sines of their latitudes. -/
def cell (lo hi a b : ℝ) : Set (ℝ × ℝ) := {p | (lo < p.1 ∧ p.1 < hi) ∧ |p.2| < π / 2 ∧ a < sin p.2 ∧ sin p.2 < b}

private theorem x1_det (a b c d : ℝ) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = a * d - b * c := by
  rw [← Matrix.toLin_finTwoProd_toContinuousLinearMap, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

/-- One lobe: an open region of the plane, one to one with its cell, by a map whose derivative keeps areas. -/
def Lobe (R : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsOpen R ∧ BijOn H R D ∧ ∀ q ∈ R, ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt H A q ∧ |A.det| * cos (H q).2 = 1

def plot (w : ℝ → ℝ) (c lo hi a b : ℝ) : Set (ℝ × ℝ) :=
  {q | (a < q.2 ∧ q.2 < b) ∧ (lo - c) * w q.2 < q.1 - c ∧ q.1 - c < (hi - c) * w q.2}

theorem x1_lobe {w s w' : ℝ → ℝ} {c lo hi a b : ℝ} (ab : a < b) (cw : Continuous w) (cs : ContinuousOn s (Icc a b))
    (hw : ∀ y, a < y → y < b → HasDerivAt w (w' y) y) (hs : ∀ y, a < y → y < b → HasDerivAt s (w y) y)
    (w0 : ∀ y, a < y → y < b → 0 < w y) (sa : -1 ≤ s a) (sb : s b ≤ 1) :
    Lobe (plot w c lo hi a b) (fun q => ((q.1 - c) * (w q.2)⁻¹ + c, arcsin (s q.2))) (cell lo hi (s a) (s b)) := by
  have mono : StrictMonoOn s (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cs fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hs y hy.1 hy.2).deriv]
    exact w0 y hy.1 hy.2
  have sine : ∀ y, a < y → y < b → s a < s y ∧ s y < s b := fun y h h' =>
    ⟨mono ⟨le_rfl, ab.le⟩ ⟨h.le, h'.le⟩ h, mono ⟨h.le, h'.le⟩ ⟨ab.le, le_rfl⟩ h'⟩
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold plot
    have c1 : Continuous fun q : ℝ × ℝ => w q.2 := cw.comp continuous_snd
    exact ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).inter
      ((isOpen_lt (continuous_const.mul c1) (continuous_fst.sub continuous_const)).inter
        (isOpen_lt (continuous_fst.sub continuous_const) (continuous_const.mul c1)))
  · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    have p := w0 y h1 h2
    have v := sine y h1 h2
    have r1 : -1 < s y := by linarith
    have r2 : s y < 1 := by linarith
    refine ⟨⟨?_, ?_⟩, abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr r1, arcsin_lt_pi_div_two.mpr r2⟩, ?_⟩
    · beta_reduce; rw [← sub_lt_iff_lt_add, ← div_eq_mul_inv, lt_div_iff₀ p]; exact h3
    · beta_reduce; rw [← lt_sub_iff_add_lt, ← div_eq_mul_inv, div_lt_iff₀ p]; exact h4
    · beta_reduce; rw [sin_arcsin r1.le r2.le]; exact v
  · rintro ⟨x, y⟩ h ⟨u, v⟩ k h'
    simp only [Prod.mk.injEq] at h'
    have h4 := sine _ h.1.1 h.1.2
    have k4 := sine _ k.1.1 k.1.2
    have hy : y = v := mono.injOn ⟨h.1.1.le, h.1.2.le⟩ ⟨k.1.1.le, k.1.2.le⟩
      (injOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h'.2)
    subst hy
    refine Prod.ext ?_ rfl
    have := mul_right_cancel₀ (inv_ne_zero (w0 _ h.1.1 h.1.2).ne') (add_right_cancel h'.1)
    show x = u
    linarith
  · rintro ⟨l, p⟩ ⟨⟨h1, h2⟩, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    obtain ⟨y, hy, hys⟩ := intermediate_value_Icc ab.le cs (show sin p ∈ Icc (s a) (s b) from ⟨h4.le, h5.le⟩)
    have ya : a < y := lt_of_le_of_ne hy.1 fun h => by rw [← h] at hys; linarith
    have yb : y < b := lt_of_le_of_ne hy.2 fun h => by rw [h] at hys; linarith
    have := w0 y ya yb
    refine ⟨((l - c) * w y + c, y), ⟨⟨ya, yb⟩, ?_, ?_⟩, Prod.ext ?_ ?_⟩
    · simp only [add_sub_cancel_right]; exact mul_lt_mul_of_pos_right (by linarith) this
    · simp only [add_sub_cancel_right]; exact mul_lt_mul_of_pos_right (by linarith) this
    · simp only [add_sub_cancel_right, mul_inv_cancel_right₀ this.ne', sub_add_cancel]
    · simp only [hys]; exact arcsin_sin (by linarith [(abs_lt.mp h3).1]) (by linarith [(abs_lt.mp h3).2])
  · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, -⟩
    simp only at h1 h2
    have p := w0 y h1 h2
    have v := sine y h1 h2
    have r1 : -1 < s y := by linarith
    have r2 : s y < 1 := by linarith
    have r3 : 0 < 1 - s y ^ 2 := by nlinarith
    have r4 := sqrt_pos.mpr r3
    have d1 : HasDerivAt (fun y => (w y)⁻¹) (-(w' y) / w y ^ 2) y := (hw y h1 h2).inv p.ne'
    have d2 : HasDerivAt (fun y => arcsin (s y)) (1 / √(1 - s y ^ 2) * w y) y :=
      HasDerivAt.comp (h₂ := arcsin) y (hasDerivAt_arcsin r1.ne' r2.ne) (hs y h1 h2)
    have e1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).sub_const c).mul
      (HasDerivAt.comp_hasFDerivAt (x, y) d1 (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))))).add_const c
    have e2 := HasDerivAt.comp_hasFDerivAt (x, y) d2 (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y)))
    refine ⟨((w y)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ((x - c) * (-(w' y) / w y ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / √(1 - s y ^ 2) * w y) • ContinuousLinearMap.snd ℝ ℝ ℝ),
      (e1.prodMk e2).congr_fderiv (by ext <;> simp), ?_⟩
    simp only [x1_det, cos_arcsin, mul_zero, sub_zero]
    rw [abs_of_pos (by positivity)]
    field_simp

theorem x1_lobes {ε ι : Type} {g : ℝ → ℝ → Except ε (ℝ × ℝ)} (R D : ι → Set (ℝ × ℝ)) (H : ι → ℝ × ℝ → ℝ × ℝ)
    (lobe : ∀ i, Lobe (R i) (H i) (D i)) (ok : ∀ i, ∀ q ∈ R i, g q.1 q.2 = .ok (H i q))
    (dis : ∀ i j, ∀ p, p ∈ D i → p ∈ D j → i = j) : Draws g (⋃ i, D i) := by
  set G : ℝ × ℝ → ℝ × ℝ := fun q => match g q.1 q.2 with | .ok v => v | .error _ => 0 with hG
  have e : ∀ i, ∀ q ∈ R i, G q = H i q := fun i q hq => by simp only [hG, ok i q hq]
  have inj : InjOn G (⋃ i, R i) := by
    intro p hp q hq h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    rw [e i p hi, e j q hj] at h
    have a := (lobe i).2.1.mapsTo hi
    have b := (lobe j).2.1.mapsTo hj
    rw [← h] at b
    obtain rfl := dis i j _ a b
    exact (lobe i).2.1.injOn hi hj h
  have der : ∀ q ∈ ⋃ i, R i, ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt G A q ∧ |A.det| * cos (G q).2 = 1 := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    obtain ⟨A, h1, h2⟩ := (lobe i).2.2 q hi
    refine ⟨A, h1.congr_of_eventuallyEq ?_, by rwa [e i q hi]⟩
    filter_upwards [(lobe i).1.mem_nhds hi] with p hp using e i p hp
  refine ⟨⋃ i, R i, G, fun q hq => ?_, ⟨fun q hq => ?_, inj, fun p hp => ?_⟩, fun T hT mT => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    rw [e i q hi]; exact ok i q hi
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    rw [e i q hi]; exact mem_iUnion.mpr ⟨i, (lobe i).2.1.mapsTo hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨q, hq, h⟩ := (lobe i).2.1.surjOn hi
    exact ⟨q, mem_iUnion.mpr ⟨i, hq⟩, by rw [e i q hq, h]⟩
  · choose! A hA using der
    rw [sphereArea, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mT
      (fun p hp => (hA p (hT hp)).1.hasFDerivWithinAt) (inj.mono hT), ← setLIntegral_one]
    refine setLIntegral_congr_fun mT fun p hp => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), (hA p (hT hp)).2, ENNReal.ofReal_one]

theorem x1_settle {ε : Type} (step : ℝ → ℝ) {tol z0 : ℝ} {n : ℤ} {f : ℕ → ℝ × ℤ → Except ε (ForInStep (ℝ × ℤ))}
    (hf : ∀ a s, f a s = if ¬ s.2 ≠ 0 then .ok (.done (s.1, s.2)) else
      if |step s.1| < tol then .ok (.done (s.1 - step s.1, s.2)) else .ok (.yield (s.1 - step s.1, s.2 - 1)))
    (I : ℝ → Prop) (h0 : I z0) (hI : ∀ z, I z → I (z - step z) ∧ |step (z - step z)| ≤ |step z| / 2) (N : ℕ)
    (small : |step z0| < tol * 2 ^ N) (hN : (N : ℤ) < n) (hN' : N < 1000000) :
    ∃ r : ℝ × ℤ, forIn [:Rs.loopFuel] (z0, n) f = .ok r ∧ r.2 ≠ 0 ∧ ∃ z, I z ∧ r.1 = z - step z ∧ |step z| < tol := by
  have key : ∀ (N : ℕ) (l : List ℕ) (z : ℝ) (k : ℤ), I z → |step z| < tol * 2 ^ N → (N : ℤ) < k → N < l.length →
      ∃ r : ℝ × ℤ, forIn l (z, k) f = .ok r ∧ r.2 ≠ 0 ∧ ∃ z, I z ∧ r.1 = z - step z ∧ |step z| < tol := by
    intro N
    induction N with
    | zero =>
      intro l z k hz hs hk hl
      match l, hl with
      | a :: l, _ =>
        rw [pow_zero, mul_one] at hs
        rw [List.forIn_cons, hf, ite_eq_right (by simp only [ne_eq, not_not]; omega), ite_eq_left hs]
        exact ⟨_, rfl, by simp only; omega, z, hz, rfl, hs⟩
    | succ N ih =>
      intro l z k hz hs hk hl
      match l, hl with
      | a :: l, hl =>
        rw [List.forIn_cons, hf, ite_eq_right (by simp only [ne_eq, not_not]; omega)]
        by_cases c : |step z| < tol
        · rw [ite_eq_left c]
          exact ⟨_, rfl, by simp only; omega, z, hz, rfl, c⟩
        · rw [ite_eq_right c]
          refine ih l _ (k - 1) (hI z hz).1 ((hI z hz).2.trans_lt ?_) (by push_cast at hk; omega) (by simpa using hl)
          rw [pow_succ] at hs; linarith
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact key N _ z0 n h0 small hN (by simpa [Rs.loopFuel, Std.Legacy.Range.size] using hN')

noncomputable def nudge (C z : ℝ) : ℝ := (z + sin z - C) / (1 + cos z)

theorem x1_newton {C z : ℝ} (hC : C ≤ 2.06) (z0 : 0.7 ≤ z) (z1 : z ≤ 1.2) (zC : z + sin z ≤ C) (zS : |nudge C z| ≤ 1 / 2) :
    (0.7 ≤ z - nudge C z ∧ z - nudge C z ≤ 1.2) ∧ z - nudge C z + sin (z - nudge C z) ≤ C ∧
      C - (z - nudge C z + sin (z - nudge C z)) ≤ 5 / 8 * |nudge C z| ^ 2 := by
  have h1 := pi_gt_three
  have cz : 0 ≤ cos z := cos_nonneg_of_mem_Icc ⟨by linarith, by norm_num at *; linarith⟩
  have cz1 := cos_le_one z
  have sz : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sz1 := sin_le_one z
  have e : nudge C z * (1 + cos z) = z + sin z - C := div_mul_cancel₀ _ (by linarith)
  have n : nudge C z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  obtain ⟨d, hd⟩ : ∃ d, d = -nudge C z := ⟨_, rfl⟩
  have ab : |nudge C z| = d := by rw [abs_of_nonpos n, hd]
  rw [ab] at zS ⊢
  have d0 : 0 ≤ d := by linarith
  have e' : d * (1 + cos z) = C - z - sin z := by rw [hd]; linarith
  rw [show z - nudge C z = z + d by rw [hd]; ring, sin_add]
  have c1 := one_sub_sq_div_two_le_cos (x := d)
  have c2 := cos_le_one d
  have s1 := sin_le d0
  have s2 : d - d ^ 3 / 6 ≤ sin d := by
    rcases eq_or_lt_of_le d0 with h | h
    · rw [← h]; simp
    · exact (sin_gt_sub_cube h).le
  have d3 : d ^ 3 ≤ d ^ 2 / 2 := by nlinarith [sq_nonneg d]
  have m1 := mul_le_mul_of_nonneg_left c1 sz
  have m2 := mul_le_mul_of_nonneg_left c2 sz
  have m3 := mul_le_mul_of_nonneg_left s1 cz
  have m4 := mul_le_mul_of_nonneg_left s2 cz
  have m5 : sin z * d ^ 2 ≤ d ^ 2 := mul_le_of_le_one_left (sq_nonneg d) sz1
  have m6 : cos z * d ^ 3 ≤ d ^ 3 := mul_le_of_le_one_left (by positivity) cz1
  have up : z + d + (sin z * cos d + cos z * sin d) ≤ C := by linarith
  refine ⟨⟨by linarith, ?_⟩, up, by linarith [sq_nonneg d]⟩
  by_contra h
  rw [not_le] at h
  rw [← sin_add] at up
  have g := sin_gt_sub_cube (x := z + d) (by linarith)
  have g1 := mul_nonneg (mul_nonneg (show 0 ≤ z + d - 1.2 by linarith) (show 0 ≤ 1.7 - (z + d) by norm_num at *; linarith)) (show 0 ≤ z + d + 2.9 by linarith)
  have g2 : (z + d - 1.2) * (1.7 - (z + d)) * (z + d + 2.9) = -(z + d) ^ 3 + 6.37 * (z + d) - 5.916 := by ring
  rw [g2] at g1
  norm_num at *; linarith

theorem x1_gap : ∃ t : ℝ, 0.35 ≤ t ∧ t ≤ 0.65 ∧ raw_y_gap = PHI_B - √2 * sin t ∧
    2 * t + sin (2 * t) ≤ π * sin PHI_B := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = PHI_B := ⟨_, rfl⟩
  have b1 : (0.7109 : ℝ) < B ∧ B < 0.711 := by rw [hB]; unfold PHI_B DEG; norm_num
  obtain ⟨C, hC⟩ : ∃ C, C = π * sin B := ⟨_, rfl⟩
  rw [← hB, ← hC]
  have sB1 : sin B ≤ 0.654 := by
    have := (abs_le.mp (sin_bound (x := B) (by rw [abs_le]; constructor <;> linarith))).2
    rw [abs_of_pos (by linarith : (0 : ℝ) < B)] at this
    have p3 : (0.7109 : ℝ) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by norm_num) b1.1.le 3
    have p5 : B ^ 5 ≤ 0.711 ^ 5 := pow_le_pow_left₀ (by linarith) b1.2.le 5
    norm_num at *; linarith
  have sB2 : 0.65 ≤ sin B := by
    have := sin_gt_sub_cube (x := B) (by linarith)
    have p3 : B ^ 3 ≤ 0.711 ^ 3 := pow_le_pow_left₀ (by linarith) b1.2.le 3
    norm_num at *; linarith
  have C1 : C ≤ 2.055 := by
    have := mul_le_mul h2.le sB1 (by linarith) (by norm_num)
    rw [hC]; norm_num at *; linarith
  have C2 : 2.04 ≤ C := by
    have := mul_le_mul h1.le sB2 (by norm_num) (by linarith)
    rw [hC]; norm_num at *; linarith
  have step := fun z => x1_newton (C := C) (z := z) (by norm_num at *; linarith)
  have half : ∀ z, 0.7 ≤ z → z ≤ 1.2 → z + sin z ≤ C → C - (z + sin z) ≤ 1 → |nudge C z| ≤ C - (z + sin z) := by
    intro z z0 z1 zC _
    have cz : 0 ≤ cos z := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    simp only [nudge]
    rw [abs_div, abs_of_nonpos (by linarith : z + sin z - C ≤ 0), abs_of_pos (by linarith : 0 < 1 + cos z), div_le_iff₀ (by linarith)]
    nlinarith
  have start : |nudge C B| ≤ 1 / 2 := by
    have c := one_sub_sq_div_two_le_cos (x := B)
    have p2 : B ^ 2 ≤ 0.711 ^ 2 := pow_le_pow_left₀ (by linarith) b1.2.le 2
    simp only [nudge]
    rw [abs_div, abs_of_nonpos (by norm_num at *; linarith : B + sin B - C ≤ 0), abs_of_pos (by norm_num at *; linarith : 0 < 1 + cos B),
      div_le_iff₀ (by norm_num at *; linarith)]
    norm_num at *; linarith
  obtain ⟨r, hr, r0, z, ⟨z0, z1, zC, zS⟩, rz, small⟩ := x1_settle (ε := Gen.engine.TransformError) (nudge C) (tol := 1.0e-7)
    (n := 30) (z0 := B) (f := fun a s => if ¬ s.2 ≠ 0 then .ok (.done (s.1, s.2)) else
      if |nudge C s.1| < 1.0e-7 then .ok (.done (s.1 - nudge C s.1, s.2)) else .ok (.yield (s.1 - nudge C s.1, s.2 - 1))) (fun a s => rfl)
    (fun z => 0.7 ≤ z ∧ z ≤ 1.2 ∧ z + sin z ≤ C ∧ |nudge C z| ≤ 1 / 2)
    ⟨by norm_num at *; linarith, by norm_num at *; linarith, by norm_num at *; linarith, start⟩ (fun z ⟨z0, z1, zC, zS⟩ => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := step z z0 z1 zC zS
      have p := abs_nonneg (nudge C z)
      have q : 5 / 8 * |nudge C z| ^ 2 ≤ |nudge C z| / 2 := by nlinarith
      have := half _ a1 a2 a3 (by linarith)
      exact ⟨⟨a1, a2, a3, by linarith⟩, by linarith⟩) 23 (by refine start.trans_lt ?_; norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := step z z0 z1 zC zS
  rw [← rz] at a1 a2 a3 a4
  refine ⟨r.1 * (1 / 2), by norm_num at *; linarith, by norm_num at *; linarith, ?_, ?_⟩
  · unfold raw_y_gap sphere2.mollweide_forward sphere2.Moll.forward
    simp only [num_sin, num_cos, num_abs, num_sqrt, num_pi, lit0, lit1, lit2, litHalf, fracPi2_real, pure_ok, sin_pi_div_two, add_halves, sin_pi, add_zero, mul_one, div_one]
    simp only [nudge, hC] at hr
    rw [← hB, hr]
    simp only [ok_bind, r0, ite_false, Except.toOption, Option.getD_some]
    rw [show 2 * π / π = 2 by field_simp]
  · rw [show 2 * (r.1 * (1 / 2)) = r.1 by ring]; exact a3

/-- The parallel of the seam in Mollweide's map, in the place that the stored gap gives it. -/
theorem x1_seam : ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ 2 * t + sin (2 * t) = π * sin PHI_B ∧ PHI_B ≤ raw_y_gap + √2 * sin t ∧
    raw_y_gap < (PHI_B : ℝ) ∧ PHI_B < raw_y_gap + √2 := by
  obtain ⟨t, t0, t1, g, h⟩ := x1_gap
  have hπ := pi_gt_three
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have st : 0 < sin t := sin_pos_of_pos_of_lt_pi (by norm_num at *; linarith) (by norm_num at *; linarith)
  have st1 : sin t < 1 := by
    have := sin_lt (show 0 < t by norm_num at *; linarith)
    norm_num at *; linarith
  obtain ⟨u, ⟨u0, u1⟩, hu⟩ := intermediate_value_Icc (f := fun t => 2 * t + sin (2 * t)) (show t ≤ π / 2 by norm_num at *; linarith)
    (by fun_prop) (show π * sin PHI_B ∈ Icc _ _ from ⟨h, by
      rw [mul_div_cancel₀ _ (two_ne_zero), sin_pi, add_zero]; exact mul_le_of_le_one_right (by linarith) (sin_le_one _)⟩)
  have hB : sin (PHI_B : ℝ) < 1 := by
    have b : (0 : ℝ) < PHI_B ∧ (PHI_B : ℝ) < 1 := by unfold PHI_B DEG; norm_num
    exact (sin_lt b.1).trans b.2
  have u2 : u < π / 2 := lt_of_le_of_ne u1 fun e => by
    simp only [e] at hu
    rw [mul_div_cancel₀ _ (two_ne_zero), sin_pi, add_zero] at hu
    have := mul_lt_mul_of_pos_left hB (show 0 < π by linarith)
    linarith
  have m := mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two (show -(π / 2) ≤ t by norm_num at *; linarith) u1 u0) r2.le
  have m1 := mul_lt_mul_of_pos_left st1 r2
  have m2 := mul_pos r2 st
  exact ⟨u, by norm_num at *; linarith, u2, hu, by linarith, by linarith, by linarith⟩

noncomputable def tilt (v : ℝ) : ℝ := arcsin (v * (1 / √2))

noncomputable def girth (v : ℝ) : ℝ := 2 * √2 / π * cos (tilt v)

noncomputable def rise (v : ℝ) : ℝ := (2 * tilt v + sin (2 * tilt v)) / π

theorem x1_girth {v : ℝ} (h : |v| < √2) : 0 < cos (tilt v) ∧ 0 < girth v ∧ girth v ≤ 1 ∧ HasDerivAt tilt (1 / √2 / cos (tilt v)) v ∧
    HasDerivAt girth (2 * √2 / π * (-sin (tilt v) * (1 / √2 / cos (tilt v)))) v ∧ HasDerivAt rise (girth v) v := by
  have hπ := pi_gt_three
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rr : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have b : |v * (1 / √2)| < 1 := by rwa [mul_one_div, abs_div, abs_of_pos r2, div_lt_one r2]
  have ha := abs_lt.mp b
  have c : 0 < cos (tilt v) := cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arcsin.mpr ha.1, arcsin_lt_pi_div_two.mpr ha.2⟩
  have dt : HasDerivAt tilt (1 / √2 / cos (tilt v)) v := by
    have d := HasDerivAt.comp (h₂ := arcsin) v (hasDerivAt_arcsin ha.1.ne' ha.2.ne) ((hasDerivAt_id v).mul_const (1 / √2))
    refine HasDerivAt.congr_deriv (f := tilt) d ?_
    unfold tilt
    rw [cos_arcsin]; simp only [id]; ring
  have k : 2 * √2 / π ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : √(2 : ℝ) ≤ 1.5 := by rw [sqrt_le_left (by norm_num)]; norm_num
    norm_num at *; linarith
  refine ⟨c, mul_pos (by positivity) c, (mul_le_of_le_one_left c.le k).trans (cos_le_one _), dt, (dt.cos).const_mul _, ?_⟩
  have d := ((dt.const_mul 2).add (dt.const_mul 2).sin).div_const π
  refine HasDerivAt.congr_deriv (f := rise) d ?_
  unfold girth
  rw [cos_two_mul]
  generalize cos (tilt v) = k at *
  field_simp; linear_combination (-k ^ 2) * rr

theorem x1_rise (t : ℝ) (h0 : -(π / 2) ≤ t) (h1 : t ≤ π / 2) : rise (√2 * sin t) = (2 * t + sin (2 * t)) / π := by
  have r2 : √(2 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  unfold rise tilt
  rw [mul_one_div, mul_div_cancel_left₀ _ r2, arcsin_sin h0 h1]

theorem x1_cap {c lo hi a b y0 : ℝ} (ab : a < b) (ha : -√2 ≤ a - y0) (hb : b - y0 ≤ √2) :
    Lobe (plot (fun y => girth (y - y0)) c lo hi a b) (fun q => ((q.1 - c) * (girth (q.2 - y0))⁻¹ + c, arcsin (rise (q.2 - y0))))
      (cell lo hi (rise (a - y0)) (rise (b - y0))) := by
  have hπ := pi_pos
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have small : ∀ y, a < y → y < b → |y - y0| < √2 := fun y h h' => abs_lt.mpr ⟨by linarith, by linarith⟩
  have d : ∀ y, HasDerivAt (fun y => y - y0) 1 y := fun y => (hasDerivAt_id y).sub_const y0
  have bound : ∀ v, |rise v| ≤ 1 := fun v => by
    unfold rise
    have t1 := neg_pi_div_two_le_arcsin (v * (1 / √2))
    have t2 := arcsin_le_pi_div_two (v * (1 / √2))
    have u1 := sin_le (show 0 ≤ π - 2 * tilt v by unfold tilt; linarith)
    have u2 := sin_le (show 0 ≤ π + 2 * tilt v by unfold tilt; linarith)
    rw [sin_pi_sub] at u1
    rw [add_comm, sin_add_pi] at u2
    rw [abs_div, abs_of_pos hπ, div_le_one hπ, abs_le]
    constructor <;> linarith
  refine x1_lobe (w := fun y => girth (y - y0)) (s := fun y => rise (y - y0)) ab ?_ ?_
    (fun y h h' => HasDerivAt.comp (h₂ := girth) y (x1_girth (small y h h')).2.2.2.2.1 (d y))
    (fun y h h' => ?_) (fun y h h' => (x1_girth (small y h h')).2.1) (abs_le.mp (bound _)).1 (abs_le.mp (bound _)).2
  · unfold girth tilt; fun_prop
  · unfold rise tilt; fun_prop
  · refine HasDerivAt.congr_deriv (f := fun y => rise (y - y0)) (HasDerivAt.comp (h₂ := rise) y (x1_girth (small y h h')).2.2.2.2.2 (d y)) (mul_one _)

theorem x1_low {c lo hi a b : ℝ} (ab : a < b) (ha : -(π / 2) ≤ a) (hb : b ≤ π / 2) :
    Lobe (plot cos c lo hi a b) (fun q => ((q.1 - c) * (cos q.2)⁻¹ + c, arcsin (sin q.2))) (cell lo hi (sin a) (sin b)) :=
  x1_lobe ab continuous_cos continuous_sin.continuousOn (fun y _ _ => hasDerivAt_cos y) (fun y _ _ => hasDerivAt_sin y)
    (fun y h h' => cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (neg_one_le_sin _) (sin_le_one _)

/-- In a lobe the abscissa stays between the meridians that bound it. -/
theorem x1_plot {w : ℝ → ℝ} {c lo hi a b x y : ℝ} (h : (x, y) ∈ plot w c lo hi a b) (w0 : 0 < w y) (w1 : w y ≤ 1) (h1 : lo < c) (h2 : c < hi) :
    (lo < x ∧ x < hi) ∧ lo < (x - c) * (w y)⁻¹ + c ∧ (x - c) * (w y)⁻¹ + c < hi := by
  obtain ⟨-, h3, h4⟩ := h
  simp only at h3 h4
  have m1 := mul_nonneg (show 0 ≤ c - lo by linarith) (sub_nonneg.mpr w1)
  have m2 := mul_nonneg (show 0 ≤ hi - c by linarith) (sub_nonneg.mpr w1)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [← sub_lt_iff_lt_add, ← div_eq_mul_inv, lt_div_iff₀ w0]; exact h3
  · rw [← lt_sub_iff_add_lt, ← div_eq_mul_inv, div_lt_iff₀ w0]; exact h4

theorem x1_zone_low (c x y : ℝ) (h0 : -(π / 2) ≤ y) (h1 : y ≤ π / 2) :
    zone_inverse (lobe false c 0.0) x y = .ok ((x - deg c) * (cos y)⁻¹ + deg c, arcsin (sin y)) := by
  unfold zone_inverse lobe
  simp only [Bool.false_eq_true, ite_false, num_cos, lit0, sub_zero, pure_ok]
  rw [arcsin_sin h0 h1, div_eq_mul_inv]

theorem x1_zone_cap (c x y y0 : ℝ) (h0 : |y - y0| < √2) (h1 : |(x - deg c) * (girth (y - y0))⁻¹| ≤ π) :
    zone_inverse (lobe true c y0) x y = .ok ((x - deg c) * (girth (y - y0))⁻¹ + deg c, arcsin (rise (y - y0))) := by
  have hπ := pi_pos
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have aor : ∀ {v : ℝ}, |v| ≤ 1 → sphere2.asin_or v = .ok (arcsin v) := fun h => by
    unfold sphere2.asin_or; rw [aasin_of_le_one h]; rfl
  have ht : ∀ {l : ℝ}, |l| ≤ π → Gen.projmath.half_turn l = .ok l := fun {l} h => by
    unfold Gen.projmath.half_turn
    simp only [num_abs, num_pi]
    rw [ite_eq_left (show |l| ≤ π + 1.0e-9 by norm_num; linarith), clampF_eq h]
  have b : |(y - y0) * (1 / √2)| ≤ 1 := by rw [mul_one_div, abs_div, abs_of_pos r2, div_le_one r2]; exact h0.le
  unfold zone_inverse lobe sphere2.mollweide_inverse sphere2.Moll.inverse
  simp only [ite_true, num_cos, num_sin, num_sqrt, num_pi, fracPi2_real, sin_pi_div_two, add_halves, sin_pi, add_zero, lit2, mul_one, div_one]
  rw [show 2 * π / π = 2 by field_simp, div_eq_mul_one_div (y - y0), aor b]
  simp only [ok_bind]
  have e : (x - deg c) / (2 * √2 / π * cos (arcsin ((y - y0) * (1 / √2)))) = (x - deg c) * (girth (y - y0))⁻¹ := div_eq_mul_inv _ _
  rw [e, ht h1]
  simp only [mapError_ok, ok_bind, ← two_mul]
  have g : (2 * arcsin ((y - y0) * (1 / √2)) + sin (2 * arcsin ((y - y0) * (1 / √2)))) / π = rise (y - y0) := rfl
  rw [g, aor]
  · rfl
  · unfold rise
    have t1 := neg_pi_div_two_le_arcsin ((y - y0) * (1 / √2))
    have t2 := arcsin_le_pi_div_two ((y - y0) * (1 / √2))
    have u1 := sin_le (show 0 ≤ π - 2 * tilt (y - y0) by unfold tilt; linarith)
    have u2 := sin_le (show 0 ≤ π + 2 * tilt (y - y0) by unfold tilt; linarith)
    rw [sin_pi_sub] at u1
    rw [add_comm, sin_add_pi] at u2
    rw [abs_div, abs_of_pos hπ, div_le_one hπ, abs_le]
    constructor <;> linarith

theorem x1_covers {l lo hi : ℝ} (h1 : lo ≤ l) (h2 : l ≤ hi) : covers l lo hi = true := by
  unfold covers EPS
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> norm_num <;> linarith

theorem x1_unit : 0 < (DEG : ℝ) ∧ 179 * DEG < π ∧ π < 180 * DEG ∧ 0 < (PHI_B : ℝ) ∧ PHI_B < π / 2 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  unfold PHI_B DEG
  exact ⟨by norm_num, by norm_num at *; linarith, by norm_num at *; linarith, by norm_num, by norm_num at *; linarith⟩

private theorem x1_e20 : deg (20.0 : ℝ) = 20 * DEG ∧ deg (-20.0 : ℝ) = -(20 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e30 : deg (30.0 : ℝ) = 30 * DEG ∧ deg (-30.0 : ℝ) = -(30 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e40 : deg (40.0 : ℝ) = 40 * DEG ∧ deg (-40.0 : ℝ) = -(40 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e60 : deg (60.0 : ℝ) = 60 * DEG ∧ deg (-60.0 : ℝ) = -(60 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e80 : deg (80.0 : ℝ) = 80 * DEG ∧ deg (-80.0 : ℝ) = -(80 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e100 : deg (100.0 : ℝ) = 100 * DEG ∧ deg (-100.0 : ℝ) = -(100 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e140 : deg (140.0 : ℝ) = 140 * DEG ∧ deg (-140.0 : ℝ) = -(140 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e160 : deg (160.0 : ℝ) = 160 * DEG ∧ deg (-160.0 : ℝ) = -(160 * DEG) := by unfold deg DEG; constructor <;> norm_num

private theorem x1_e180 : deg (180.0 : ℝ) = 180 * DEG ∧ deg (-180.0 : ℝ) = -(180 * DEG) := by unfold deg DEG; constructor <;> norm_num

/-- The places between two meridians and two parallels. -/
def box (lo hi a b : ℝ) : Set (ℝ × ℝ) := {p | (lo < p.1 ∧ p.1 < hi) ∧ a < p.2 ∧ p.2 < b}

theorem x1_box {lo hi a b : ℝ} (ab : a ≤ b) (ha : -(π / 2) ≤ a) (hb : b ≤ π / 2) : cell lo hi (sin a) (sin b) = box lo hi a b := by
  ext ⟨l, p⟩
  simp only [cell, box, mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h1 := abs_lt.mp h1
    constructor <;> by_contra h <;> rw [not_lt] at h
    · exact absurd (sin_le_sin_of_le_of_le_pi_div_two h1.1.le (by linarith) h) (not_le.mpr h2)
    · exact absurd (sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1.2.le h) (not_le.mpr h3)
  · exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, sin_lt_sin_of_lt_of_le_pi_div_two ha (by linarith) h1,
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hb h2⟩

theorem x1_north {c lo hi t : ℝ} (t0 : 0 < t) (t1 : t < π / 2) (e : 2 * t + sin (2 * t) = π * sin PHI_B) :
    Lobe (plot (fun y => girth (y - raw_y_gap)) c lo hi (raw_y_gap + √2 * sin t) (raw_y_gap + √2))
      (fun q => ((q.1 - c) * (girth (q.2 - raw_y_gap))⁻¹ + c, arcsin (rise (q.2 - raw_y_gap)))) (box lo hi PHI_B (π / 2)) := by
  have hB : (0.7 : ℝ) < PHI_B ∧ (PHI_B : ℝ) < 0.72 := by unfold PHI_B DEG; norm_num
  have hπ := pi_gt_three
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have st : 0 < sin t := sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have s1 : sin t < 1 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl t1; rwa [sin_pi_div_two] at this
  have m := mul_lt_mul_of_pos_left s1 r2
  have m' := mul_pos r2 st
  have := x1_cap (c := c) (lo := lo) (hi := hi) (y0 := raw_y_gap) (a := raw_y_gap + √2 * sin t) (b := raw_y_gap + √2)
    (by linarith) (by linarith) (by linarith)
  rw [add_sub_cancel_left, add_sub_cancel_left, x1_rise t (by linarith) t1.le, e, mul_div_cancel_left₀ _ (by linarith : π ≠ 0),
    show rise √2 = sin (π / 2) by
      have := x1_rise (π / 2) (by linarith) le_rfl
      rw [sin_pi_div_two, mul_one] at this
      rw [this, mul_div_cancel₀ _ two_ne_zero, sin_pi, add_zero, sin_pi_div_two, div_self (by linarith)],
    x1_box (by norm_num at hB; linarith) (by norm_num at hB; linarith) le_rfl] at this
  exact this

theorem x1_south {c lo hi t : ℝ} (t0 : 0 < t) (t1 : t < π / 2) (e : 2 * t + sin (2 * t) = π * sin PHI_B) :
    Lobe (plot (fun y => girth (y - -raw_y_gap)) c lo hi (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t))
      (fun q => ((q.1 - c) * (girth (q.2 - -raw_y_gap))⁻¹ + c, arcsin (rise (q.2 - -raw_y_gap)))) (box lo hi (-(π / 2)) (-PHI_B)) := by
  have hB : (0.7 : ℝ) < PHI_B ∧ (PHI_B : ℝ) < 0.72 := by unfold PHI_B DEG; norm_num
  have hπ := pi_gt_three
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have st : 0 < sin t := sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have s1 : sin t < 1 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl t1; rwa [sin_pi_div_two] at this
  have m := mul_lt_mul_of_pos_left s1 r2
  have m' := mul_pos r2 st
  have := x1_cap (c := c) (lo := lo) (hi := hi) (y0 := -raw_y_gap) (a := -raw_y_gap - √2) (b := -raw_y_gap - √2 * sin t)
    (by linarith) (by linarith) (by linarith)
  rw [show -raw_y_gap - √2 - -raw_y_gap = √2 * sin (-(π / 2)) by rw [sin_neg, sin_pi_div_two]; ring,
    show -raw_y_gap - √2 * sin t - -raw_y_gap = √2 * sin (-t) by rw [sin_neg]; ring, x1_rise _ le_rfl (by linarith),
    x1_rise (-t) (by linarith) (by linarith), show 2 * -(π / 2) + sin (2 * -(π / 2)) = -π by
      rw [show 2 * -(π / 2) = -π by ring, sin_neg, sin_pi]; ring,
    show 2 * -t + sin (2 * -t) = -(π * sin PHI_B) by rw [← e, mul_neg, sin_neg]; ring, neg_div, neg_div,
    mul_div_cancel_left₀ _ (by linarith : π ≠ 0), div_self (by linarith : π ≠ 0), ← sin_neg,
    show (-1 : ℝ) = sin (-(π / 2)) by rw [sin_neg, sin_pi_div_two], x1_box (by norm_num at hB; linarith) le_rfl (by norm_num at hB; linarith)] at this
  exact this

/-- The globe without its poles and its date line, and off the seams: the equator, the two parallels of 40 degrees 44 minutes
where the sinusoidal map meets Mollweide's, and the meridians `N` that cut the north and `S` that cut the south. -/
def offSeams (N S : List ℝ) : Set (ℝ × ℝ) := {p | |p.1| < π ∧ |p.2| < π / 2 ∧ |p.2| ≠ PHI_B ∧
  (0 < p.2 ∧ (∀ d ∈ N, p.1 ≠ deg d) ∨ p.2 < 0 ∧ ∀ d ∈ S, p.1 ≠ deg d)}

private theorem x1_igh0 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot (fun y => girth (y - raw_y_gap)) (deg (-100.0)) (-π) (deg (-40.0)) (raw_y_gap + √2 * sin t) (raw_y_gap + √2), Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (-100.0)) * (girth (q.2 - raw_y_gap))⁻¹ + deg (-100.0), arcsin (rise (q.2 - raw_y_gap)))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e40 := x1_e40
  have x1_e100 := x1_e100
  have x1_e180 := x1_e180
  have G := (x1_girth (v := y - raw_y_gap) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := fun y => girth (y - raw_y_gap)) h G.2.1 G.2.2.1 (by linarith) (by linarith)
  have x0 : ¬(x > -deg (40.0)) := by rw [not_lt]; linarith
  have p0 : (y ≥ PHI_B) := by linarith
  have p1 : (y ≥ 0) := by linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-180.0) ≤ (x - deg (-100.0)) * (girth (y - raw_y_gap))⁻¹ + deg (-100.0) by linarith) (show (x - deg (-100.0)) * (girth (y - raw_y_gap))⁻¹ + deg (-100.0) ≤ deg (-40.0) by linarith)
  have zi : zone_inverse (lobe true (-100.0) raw_y_gap) x y = .ok ((fun q => ((q.1 - deg (-100.0)) * (girth (q.2 - raw_y_gap))⁻¹ + deg (-100.0), arcsin (rise (q.2 - raw_y_gap)))) (x, y)) :=
    x1_zone_cap _ _ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (0) = lobe true (-100.0) raw_y_gap := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 p0 p1 p2 ⊢
  simp only [n1, x0, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left (by rw [cov]; rfl)

private theorem x1_igh1 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot (fun y => girth (y - raw_y_gap)) (deg (30.0)) (deg (-40.0)) (π) (raw_y_gap + √2 * sin t) (raw_y_gap + √2), Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (30.0)) * (girth (q.2 - raw_y_gap))⁻¹ + deg (30.0), arcsin (rise (q.2 - raw_y_gap)))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e30 := x1_e30
  have x1_e40 := x1_e40
  have x1_e180 := x1_e180
  have G := (x1_girth (v := y - raw_y_gap) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := fun y => girth (y - raw_y_gap)) h G.2.1 G.2.2.1 (by linarith) (by linarith)
  have x0 : (x > -deg (40.0)) := by linarith
  have p0 : (y ≥ PHI_B) := by linarith
  have p1 : (y ≥ 0) := by linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-40.0) ≤ (x - deg (30.0)) * (girth (y - raw_y_gap))⁻¹ + deg (30.0) by linarith) (show (x - deg (30.0)) * (girth (y - raw_y_gap))⁻¹ + deg (30.0) ≤ deg (180.0) by linarith)
  have zi : zone_inverse (lobe true (30.0) raw_y_gap) x y = .ok ((fun q => ((q.1 - deg (30.0)) * (girth (q.2 - raw_y_gap))⁻¹ + deg (30.0), arcsin (rise (q.2 - raw_y_gap)))) (x, y)) :=
    x1_zone_cap _ _ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (1) = lobe true (30.0) raw_y_gap := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 p0 p1 p2 ⊢
  simp only [n1, x0, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left (by rw [cov]; rfl)

private theorem x1_igh2 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot cos (deg (-100.0)) (-π) (deg (-40.0)) 0 PHI_B, Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (-100.0)) * (cos q.2)⁻¹ + deg (-100.0), arcsin (sin q.2))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e40 := x1_e40
  have x1_e100 := x1_e100
  have x1_e180 := x1_e180
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := cos) h (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (cos_le_one _) (by linarith) (by linarith)
  have x0 : ¬(x > -deg (40.0)) := by rw [not_lt]; linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : (y ≥ 0) := by linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-180.0) ≤ (x - deg (-100.0)) * (cos y)⁻¹ + deg (-100.0) by linarith) (show (x - deg (-100.0)) * (cos y)⁻¹ + deg (-100.0) ≤ deg (-40.0) by linarith)
  have zi : zone_inverse (lobe false (-100.0) 0.0) x y = .ok ((fun q => ((q.1 - deg (-100.0)) * (cos q.2)⁻¹ + deg (-100.0), arcsin (sin q.2))) (x, y)) :=
    x1_zone_low _ _ _ (by linarith) (by linarith)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (2) = lobe false (-100.0) 0.0 := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 p0 p1 p2 ⊢
  simp only [n1, x0, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh3 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot cos (deg (30.0)) (deg (-40.0)) (π) 0 PHI_B, Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (30.0)) * (cos q.2)⁻¹ + deg (30.0), arcsin (sin q.2))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e30 := x1_e30
  have x1_e40 := x1_e40
  have x1_e180 := x1_e180
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := cos) h (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (cos_le_one _) (by linarith) (by linarith)
  have x0 : (x > -deg (40.0)) := by linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : (y ≥ 0) := by linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-40.0) ≤ (x - deg (30.0)) * (cos y)⁻¹ + deg (30.0) by linarith) (show (x - deg (30.0)) * (cos y)⁻¹ + deg (30.0) ≤ deg (180.0) by linarith)
  have zi : zone_inverse (lobe false (30.0) 0.0) x y = .ok ((fun q => ((q.1 - deg (30.0)) * (cos q.2)⁻¹ + deg (30.0), arcsin (sin q.2))) (x, y)) :=
    x1_zone_low _ _ _ (by linarith) (by linarith)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (2 + 1) = lobe false (30.0) 0.0 := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 p0 p1 p2 ⊢
  simp only [n1, x0, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh4 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot cos (deg (-160.0)) (-π) (deg (-100.0)) (-PHI_B) 0, Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (-160.0)) * (cos q.2)⁻¹ + deg (-160.0), arcsin (sin q.2))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  have x1_e160 := x1_e160
  have x1_e180 := x1_e180
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := cos) h (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (cos_le_one _) (by linarith) (by linarith)
  have x0 : (x ≤ deg (-100.0)) := by linarith
  have x1 : (x ≤ deg (-20.0)) := by linarith
  have x2 : (x ≤ deg (80.0)) := by linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-180.0) ≤ (x - deg (-160.0)) * (cos y)⁻¹ + deg (-160.0) by linarith) (show (x - deg (-160.0)) * (cos y)⁻¹ + deg (-160.0) ≤ deg (-100.0) by linarith)
  have zi : zone_inverse (lobe false (-160.0) 0.0) x y = .ok ((fun q => ((q.1 - deg (-160.0)) * (cos q.2)⁻¹ + deg (-160.0), arcsin (sin q.2))) (x, y)) :=
    x1_zone_low _ _ _ (by linarith) (by linarith)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (4) = lobe false (-160.0) 0.0 := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh5 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot cos (deg (-60.0)) (deg (-100.0)) (deg (-20.0)) (-PHI_B) 0, Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (-60.0)) * (cos q.2)⁻¹ + deg (-60.0), arcsin (sin q.2))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e60 := x1_e60
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := cos) h (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (cos_le_one _) (by linarith) (by linarith)
  have x0 : ¬(x ≤ deg (-100.0)) := by rw [not_le]; linarith
  have x1 : (x ≤ deg (-20.0)) := by linarith
  have x2 : (x ≤ deg (80.0)) := by linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-100.0) ≤ (x - deg (-60.0)) * (cos y)⁻¹ + deg (-60.0) by linarith) (show (x - deg (-60.0)) * (cos y)⁻¹ + deg (-60.0) ≤ deg (-20.0) by linarith)
  have zi : zone_inverse (lobe false (-60.0) 0.0) x y = .ok ((fun q => ((q.1 - deg (-60.0)) * (cos q.2)⁻¹ + deg (-60.0), arcsin (sin q.2))) (x, y)) :=
    x1_zone_low _ _ _ (by linarith) (by linarith)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (5) = lobe false (-60.0) 0.0 := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh6 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot cos (deg (20.0)) (deg (-20.0)) (deg (80.0)) (-PHI_B) 0, Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (20.0)) * (cos q.2)⁻¹ + deg (20.0), arcsin (sin q.2))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := cos) h (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (cos_le_one _) (by linarith) (by linarith)
  have x0 : ¬(x ≤ deg (-100.0)) := by rw [not_le]; linarith
  have x1 : ¬(x ≤ deg (-20.0)) := by rw [not_le]; linarith
  have x2 : (x ≤ deg (80.0)) := by linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-20.0) ≤ (x - deg (20.0)) * (cos y)⁻¹ + deg (20.0) by linarith) (show (x - deg (20.0)) * (cos y)⁻¹ + deg (20.0) ≤ deg (80.0) by linarith)
  have zi : zone_inverse (lobe false (20.0) 0.0) x y = .ok ((fun q => ((q.1 - deg (20.0)) * (cos q.2)⁻¹ + deg (20.0), arcsin (sin q.2))) (x, y)) :=
    x1_zone_low _ _ _ (by linarith) (by linarith)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (6) = lobe false (20.0) 0.0 := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh7 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot cos (deg (140.0)) (deg (80.0)) (π) (-PHI_B) 0, Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (140.0)) * (cos q.2)⁻¹ + deg (140.0), arcsin (sin q.2))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  have x1_e140 := x1_e140
  have x1_e180 := x1_e180
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := cos) h (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (cos_le_one _) (by linarith) (by linarith)
  have x0 : ¬(x ≤ deg (-100.0)) := by rw [not_le]; linarith
  have x1 : ¬(x ≤ deg (-20.0)) := by rw [not_le]; linarith
  have x2 : ¬(x ≤ deg (80.0)) := by rw [not_le]; linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : (y ≥ -PHI_B) := by linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (80.0) ≤ (x - deg (140.0)) * (cos y)⁻¹ + deg (140.0) by linarith) (show (x - deg (140.0)) * (cos y)⁻¹ + deg (140.0) ≤ deg (180.0) by linarith)
  have zi : zone_inverse (lobe false (140.0) 0.0) x y = .ok ((fun q => ((q.1 - deg (140.0)) * (cos q.2)⁻¹ + deg (140.0), arcsin (sin q.2))) (x, y)) :=
    x1_zone_low _ _ _ (by linarith) (by linarith)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (7) = lobe false (140.0) 0.0 := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh8 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot (fun y => girth (y - -raw_y_gap)) (deg (-160.0)) (-π) (deg (-100.0)) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t), Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (-160.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (-160.0), arcsin (rise (q.2 - -raw_y_gap)))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  have x1_e160 := x1_e160
  have x1_e180 := x1_e180
  have G := (x1_girth (v := y - -raw_y_gap) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := fun y => girth (y - -raw_y_gap)) h G.2.1 G.2.2.1 (by linarith) (by linarith)
  have x0 : (x ≤ deg (-100.0)) := by linarith
  have x1 : (x ≤ deg (-20.0)) := by linarith
  have x2 : (x ≤ deg (80.0)) := by linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : ¬(y ≥ -PHI_B) := by rw [not_le]; linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-180.0) ≤ (x - deg (-160.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (-160.0) by linarith) (show (x - deg (-160.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (-160.0) ≤ deg (-100.0) by linarith)
  have zi : zone_inverse (lobe true (-160.0) (-raw_y_gap)) x y = .ok ((fun q => ((q.1 - deg (-160.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (-160.0), arcsin (rise (q.2 - -raw_y_gap)))) (x, y)) :=
    x1_zone_cap _ _ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (8) = lobe true (-160.0) (-raw_y_gap) := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh9 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot (fun y => girth (y - -raw_y_gap)) (deg (-60.0)) (deg (-100.0)) (deg (-20.0)) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t), Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (-60.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (-60.0), arcsin (rise (q.2 - -raw_y_gap)))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e60 := x1_e60
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  have G := (x1_girth (v := y - -raw_y_gap) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := fun y => girth (y - -raw_y_gap)) h G.2.1 G.2.2.1 (by linarith) (by linarith)
  have x0 : ¬(x ≤ deg (-100.0)) := by rw [not_le]; linarith
  have x1 : (x ≤ deg (-20.0)) := by linarith
  have x2 : (x ≤ deg (80.0)) := by linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : ¬(y ≥ -PHI_B) := by rw [not_le]; linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-100.0) ≤ (x - deg (-60.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (-60.0) by linarith) (show (x - deg (-60.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (-60.0) ≤ deg (-20.0) by linarith)
  have zi : zone_inverse (lobe true (-60.0) (-raw_y_gap)) x y = .ok ((fun q => ((q.1 - deg (-60.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (-60.0), arcsin (rise (q.2 - -raw_y_gap)))) (x, y)) :=
    x1_zone_cap _ _ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (9) = lobe true (-60.0) (-raw_y_gap) := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh10 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot (fun y => girth (y - -raw_y_gap)) (deg (20.0)) (deg (-20.0)) (deg (80.0)) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t), Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (20.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (20.0), arcsin (rise (q.2 - -raw_y_gap)))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  have G := (x1_girth (v := y - -raw_y_gap) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := fun y => girth (y - -raw_y_gap)) h G.2.1 G.2.2.1 (by linarith) (by linarith)
  have x0 : ¬(x ≤ deg (-100.0)) := by rw [not_le]; linarith
  have x1 : ¬(x ≤ deg (-20.0)) := by rw [not_le]; linarith
  have x2 : (x ≤ deg (80.0)) := by linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : ¬(y ≥ -PHI_B) := by rw [not_le]; linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (-20.0) ≤ (x - deg (20.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (20.0) by linarith) (show (x - deg (20.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (20.0) ≤ deg (80.0) by linarith)
  have zi : zone_inverse (lobe true (20.0) (-raw_y_gap)) x y = .ok ((fun q => ((q.1 - deg (20.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (20.0), arcsin (rise (q.2 - -raw_y_gap)))) (x, y)) :=
    x1_zone_cap _ _ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (10) = lobe true (20.0) (-raw_y_gap) := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private theorem x1_igh11 {t : ℝ} (st : 0 < sin t) (sb : PHI_B ≤ raw_y_gap + √2 * sin t) (g0 : raw_y_gap < (PHI_B : ℝ)) (g1 : PHI_B < raw_y_gap + √2) :
    ∀ q ∈ plot (fun y => girth (y - -raw_y_gap)) (deg (140.0)) (deg (80.0)) (π) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t), Igh.inverse Igh.new q.1 q.2 = .ok ((fun q => ((q.1 - deg (140.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (140.0), arcsin (rise (q.2 - -raw_y_gap)))) q) := by
  rintro ⟨x, y⟩ h
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rs := mul_pos r2 st
  have ⟨⟨y0, y1⟩, _⟩ := h
  simp only at y0 y1
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  have x1_e140 := x1_e140
  have x1_e180 := x1_e180
  have G := (x1_girth (v := y - -raw_y_gap) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := x1_plot (w := fun y => girth (y - -raw_y_gap)) h G.2.1 G.2.2.1 (by linarith) (by linarith)
  have x0 : ¬(x ≤ deg (-100.0)) := by rw [not_le]; linarith
  have x1 : ¬(x ≤ deg (-20.0)) := by rw [not_le]; linarith
  have x2 : ¬(x ≤ deg (80.0)) := by rw [not_le]; linarith
  have p0 : ¬(y ≥ PHI_B) := by rw [not_le]; linarith
  have p1 : ¬(y ≥ 0) := by rw [not_le]; linarith
  have p2 : ¬(y ≥ -PHI_B) := by rw [not_le]; linarith
  have n1 : ¬ (y > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ y < -((Igh.new : Igh ℝ).dy0 + √2) - 1.0e-10) := by
    rw [show (Igh.new : Igh ℝ).dy0 = raw_y_gap from rfl, not_or, not_lt, not_lt]; constructor <;> linarith
  have cov := x1_covers (show deg (80.0) ≤ (x - deg (140.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (140.0) by linarith) (show (x - deg (140.0)) * (girth (y - -raw_y_gap))⁻¹ + deg (140.0) ≤ deg (180.0) by linarith)
  have zi : zone_inverse (lobe true (140.0) (-raw_y_gap)) x y = .ok ((fun q => ((q.1 - deg (140.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (140.0), arcsin (rise (q.2 - -raw_y_gap)))) (x, y)) :=
    x1_zone_cap _ _ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have hs : Rs.idx (Igh.new : Igh ℝ).zones (11) = lobe true (140.0) (-raw_y_gap) := rfl
  unfold Igh.inverse EPS
  simp only [num_sqrt, lit0, lit2, hneg, gt_iff_lt] at n1 x0 x1 x2 p0 p1 p2 ⊢
  simp only [n1, x0, x1, x2, p0, p1, p2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  simp only [hs, zi, ok_bind]
  exact ite_eq_left cov

private noncomputable def ighRank (p : ℝ × ℝ) : Fin 12 :=
  if 0 < p.2 then (if p.2 < PHI_B then (if p.1 < deg (-40.0) then 2 else 3) else (if p.1 < deg (-40.0) then 0 else 1))
  else (if p.2 < -PHI_B then (if p.1 < deg (-100.0) then 8 else if p.1 < deg (-20.0) then 9 else if p.1 < deg (80.0) then 10 else 11) else (if p.1 < deg (-100.0) then 4 else if p.1 < deg (-20.0) then 5 else if p.1 < deg (80.0) then 6 else 7))

private theorem x1_ighRank0 (p : ℝ × ℝ) (h : p ∈ box (-π) (deg (-40.0)) PHI_B (π / 2)) : ighRank p = 0 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank1 (p : ℝ × ℝ) (h : p ∈ box (deg (-40.0)) π PHI_B (π / 2)) : ighRank p = 1 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem x1_ighRank2 (p : ℝ × ℝ) (h : p ∈ box (-π) (deg (-40.0)) 0 PHI_B) : ighRank p = 2 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank3 (p : ℝ × ℝ) (h : p ∈ box (deg (-40.0)) π 0 PHI_B) : ighRank p = 3 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith)]

private theorem x1_ighRank4 (p : ℝ × ℝ) (h : p ∈ box (-π) (deg (-100.0)) (-PHI_B) 0) : ighRank p = 4 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank5 (p : ℝ × ℝ) (h : p ∈ box (deg (-100.0)) (deg (-20.0)) (-PHI_B) 0) : ighRank p = 5 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank6 (p : ℝ × ℝ) (h : p ∈ box (deg (-20.0)) (deg (80.0)) (-PHI_B) 0) : ighRank p = 6 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank7 (p : ℝ × ℝ) (h : p ∈ box (deg (80.0)) π (-PHI_B) 0) : ighRank p = 7 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem x1_ighRank8 (p : ℝ × ℝ) (h : p ∈ box (-π) (deg (-100.0)) (-(π / 2)) (-PHI_B)) : ighRank p = 8 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank9 (p : ℝ × ℝ) (h : p ∈ box (deg (-100.0)) (deg (-20.0)) (-(π / 2)) (-PHI_B)) : ighRank p = 9 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank10 (p : ℝ × ℝ) (h : p ∈ box (deg (-20.0)) (deg (80.0)) (-(π / 2)) (-PHI_B)) : ighRank p = 10 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]

private theorem x1_ighRank11 (p : ℝ × ℝ) (h : p ∈ box (deg (80.0)) π (-(π / 2)) (-PHI_B)) : ighRank p = 11 := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  unfold ighRank
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem x1_ighUnion : (⋃ i : Fin 12, (![box (-π) (deg (-40.0)) PHI_B (π / 2),
    box (deg (-40.0)) π PHI_B (π / 2),
    box (-π) (deg (-40.0)) 0 PHI_B,
    box (deg (-40.0)) π 0 PHI_B,
    box (-π) (deg (-100.0)) (-PHI_B) 0,
    box (deg (-100.0)) (deg (-20.0)) (-PHI_B) 0,
    box (deg (-20.0)) (deg (80.0)) (-PHI_B) 0,
    box (deg (80.0)) π (-PHI_B) 0,
    box (-π) (deg (-100.0)) (-(π / 2)) (-PHI_B),
    box (deg (-100.0)) (deg (-20.0)) (-(π / 2)) (-PHI_B),
    box (deg (-20.0)) (deg (80.0)) (-(π / 2)) (-PHI_B),
    box (deg (80.0)) π (-(π / 2)) (-PHI_B)] : Fin 12 → Set (ℝ × ℝ)) i) = offSeams [-40.0] [-100.0, -20.0, 80.0] := by
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have x1_e20 := x1_e20
  have x1_e40 := x1_e40
  have x1_e80 := x1_e80
  have x1_e100 := x1_e100
  ext p
  constructor
  · intro h
    obtain ⟨i, h⟩ := mem_iUnion.mp h
    match i, h with
    | 0, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_pos (by linarith)]; exact h3.ne',
        Or.inl ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; intro z; linarith⟩⟩
    | 1, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_pos (by linarith)]; exact h3.ne',
        Or.inl ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; intro z; linarith⟩⟩
    | 2, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_pos h3]; exact h4.ne,
        Or.inl ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; intro z; linarith⟩⟩
    | 3, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_pos h3]; exact h4.ne,
        Or.inl ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; intro z; linarith⟩⟩
    | 4, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg h4]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
    | 5, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg h4]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
    | 6, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg h4]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
    | 7, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg h4]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
    | 8, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg (by linarith)]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
    | 9, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg (by linarith)]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
    | 10, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg (by linarith)]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
    | 11, h =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_neg (by linarith)]; intro z; linarith,
        Or.inr ⟨by linarith, by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; refine ⟨?_, ?_, ?_⟩ <;> intro z <;> linarith⟩⟩
  · rintro ⟨h1, h2, h3, h⟩
    have h1 := abs_lt.mp h1
    have h2 := abs_lt.mp h2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
    rcases h with ⟨a, s⟩ | ⟨a, s⟩
    · rw [abs_of_pos a] at h3
      rcases lt_or_gt_of_ne h3 with c | c
      · rcases lt_or_gt_of_ne (s) with g0 | g0
        · exact mem_iUnion.mpr ⟨2, ⟨h1.1, g0⟩, a, c⟩
        · exact mem_iUnion.mpr ⟨3, ⟨g0, h1.2⟩, a, c⟩
      · rcases lt_or_gt_of_ne (s) with g0 | g0
        · exact mem_iUnion.mpr ⟨0, ⟨h1.1, g0⟩, c, h2.2⟩
        · exact mem_iUnion.mpr ⟨1, ⟨g0, h1.2⟩, c, h2.2⟩
    · rw [abs_of_neg a] at h3
      rcases lt_or_gt_of_ne h3 with c | c
      · rcases lt_or_gt_of_ne (s.1) with g0 | g0
        · exact mem_iUnion.mpr ⟨4, ⟨h1.1, g0⟩, by linarith, a⟩
        · rcases lt_or_gt_of_ne (s.2.1) with g1 | g1
          · exact mem_iUnion.mpr ⟨5, ⟨g0, g1⟩, by linarith, a⟩
          · rcases lt_or_gt_of_ne (s.2.2) with g2 | g2
            · exact mem_iUnion.mpr ⟨6, ⟨g1, g2⟩, by linarith, a⟩
            · exact mem_iUnion.mpr ⟨7, ⟨g2, h1.2⟩, by linarith, a⟩
      · rcases lt_or_gt_of_ne (s.1) with g0 | g0
        · exact mem_iUnion.mpr ⟨8, ⟨h1.1, g0⟩, h2.1, by linarith⟩
        · rcases lt_or_gt_of_ne (s.2.1) with g1 | g1
          · exact mem_iUnion.mpr ⟨9, ⟨g0, g1⟩, h2.1, by linarith⟩
          · rcases lt_or_gt_of_ne (s.2.2) with g2 | g2
            · exact mem_iUnion.mpr ⟨10, ⟨g1, g2⟩, h2.1, by linarith⟩
            · exact mem_iUnion.mpr ⟨11, ⟨g2, h1.2⟩, h2.1, by linarith⟩

/-- **`igh` by name**, the homolosine map of Goode, interrupted over the oceans: the inverse takes a region of the plane, the twelve
lobes together, one to one onto the globe off its seams, and every piece of the map has exactly the area of what it shows. -/
theorem _root_.ProjModel.Gen.projections.interrupt.x1_igh (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) :
    ∃ K : Gen.engine.Kernel ℝ, build "igh" params frame = .ok (some (Gen.engine.classic_step frame K)) ∧
      Draws K.inverse (offSeams [-40.0] [-100.0, -20.0, 80.0]) := by
  refine ⟨(Igh.new : Igh ℝ).toKernel, rfl, ?_⟩
  show Draws (Igh.inverse Igh.new) _
  obtain ⟨t, t0, t1, e, sb, g0, g1⟩ := x1_seam
  obtain ⟨u0, u1, u2, b0, b1⟩ := x1_unit
  have st : 0 < sin t := sin_pos_of_pos_of_lt_pi t0 (by linarith)
  rw [← x1_ighUnion]
  refine x1_lobes (![plot (fun y => girth (y - raw_y_gap)) (deg (-100.0)) (-π) (deg (-40.0)) (raw_y_gap + √2 * sin t) (raw_y_gap + √2),
    plot (fun y => girth (y - raw_y_gap)) (deg (30.0)) (deg (-40.0)) (π) (raw_y_gap + √2 * sin t) (raw_y_gap + √2),
    plot cos (deg (-100.0)) (-π) (deg (-40.0)) 0 PHI_B,
    plot cos (deg (30.0)) (deg (-40.0)) (π) 0 PHI_B,
    plot cos (deg (-160.0)) (-π) (deg (-100.0)) (-PHI_B) 0,
    plot cos (deg (-60.0)) (deg (-100.0)) (deg (-20.0)) (-PHI_B) 0,
    plot cos (deg (20.0)) (deg (-20.0)) (deg (80.0)) (-PHI_B) 0,
    plot cos (deg (140.0)) (deg (80.0)) (π) (-PHI_B) 0,
    plot (fun y => girth (y - -raw_y_gap)) (deg (-160.0)) (-π) (deg (-100.0)) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t),
    plot (fun y => girth (y - -raw_y_gap)) (deg (-60.0)) (deg (-100.0)) (deg (-20.0)) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t),
    plot (fun y => girth (y - -raw_y_gap)) (deg (20.0)) (deg (-20.0)) (deg (80.0)) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t),
    plot (fun y => girth (y - -raw_y_gap)) (deg (140.0)) (deg (80.0)) (π) (-raw_y_gap - √2) (-raw_y_gap - √2 * sin t)] : Fin 12 → Set (ℝ × ℝ)) _ (![(fun q => ((q.1 - deg (-100.0)) * (girth (q.2 - raw_y_gap))⁻¹ + deg (-100.0), arcsin (rise (q.2 - raw_y_gap)))),
    (fun q => ((q.1 - deg (30.0)) * (girth (q.2 - raw_y_gap))⁻¹ + deg (30.0), arcsin (rise (q.2 - raw_y_gap)))),
    (fun q => ((q.1 - deg (-100.0)) * (cos q.2)⁻¹ + deg (-100.0), arcsin (sin q.2))),
    (fun q => ((q.1 - deg (30.0)) * (cos q.2)⁻¹ + deg (30.0), arcsin (sin q.2))),
    (fun q => ((q.1 - deg (-160.0)) * (cos q.2)⁻¹ + deg (-160.0), arcsin (sin q.2))),
    (fun q => ((q.1 - deg (-60.0)) * (cos q.2)⁻¹ + deg (-60.0), arcsin (sin q.2))),
    (fun q => ((q.1 - deg (20.0)) * (cos q.2)⁻¹ + deg (20.0), arcsin (sin q.2))),
    (fun q => ((q.1 - deg (140.0)) * (cos q.2)⁻¹ + deg (140.0), arcsin (sin q.2))),
    (fun q => ((q.1 - deg (-160.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (-160.0), arcsin (rise (q.2 - -raw_y_gap)))),
    (fun q => ((q.1 - deg (-60.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (-60.0), arcsin (rise (q.2 - -raw_y_gap)))),
    (fun q => ((q.1 - deg (20.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (20.0), arcsin (rise (q.2 - -raw_y_gap)))),
    (fun q => ((q.1 - deg (140.0)) * (girth (q.2 - -raw_y_gap))⁻¹ + deg (140.0), arcsin (rise (q.2 - -raw_y_gap))))] : Fin 12 → ℝ × ℝ → ℝ × ℝ) (fun i => ?_) (fun i => ?_) (fun i j p hi hj => ?_)
  · match i with
    | 0 => exact x1_north (c := deg (-100.0)) (lo := (-π)) (hi := (deg (-40.0))) t0 t1 e
    | 1 => exact x1_north (c := deg (30.0)) (lo := (deg (-40.0))) (hi := π) t0 t1 e
    | 2 => exact by have := x1_low (c := deg (-100.0)) (lo := (-π)) (hi := (deg (-40.0))) (show (0 : ℝ) < PHI_B by linarith) (by linarith) (by linarith); rwa [x1_box (by linarith) (by linarith) (by linarith)] at this
    | 3 => exact by have := x1_low (c := deg (30.0)) (lo := (deg (-40.0))) (hi := π) (show (0 : ℝ) < PHI_B by linarith) (by linarith) (by linarith); rwa [x1_box (by linarith) (by linarith) (by linarith)] at this
    | 4 => exact by have := x1_low (c := deg (-160.0)) (lo := (-π)) (hi := (deg (-100.0))) (show -(PHI_B : ℝ) < 0 by linarith) (by linarith) (by linarith); rwa [x1_box (by linarith) (by linarith) (by linarith)] at this
    | 5 => exact by have := x1_low (c := deg (-60.0)) (lo := (deg (-100.0))) (hi := (deg (-20.0))) (show -(PHI_B : ℝ) < 0 by linarith) (by linarith) (by linarith); rwa [x1_box (by linarith) (by linarith) (by linarith)] at this
    | 6 => exact by have := x1_low (c := deg (20.0)) (lo := (deg (-20.0))) (hi := (deg (80.0))) (show -(PHI_B : ℝ) < 0 by linarith) (by linarith) (by linarith); rwa [x1_box (by linarith) (by linarith) (by linarith)] at this
    | 7 => exact by have := x1_low (c := deg (140.0)) (lo := (deg (80.0))) (hi := π) (show -(PHI_B : ℝ) < 0 by linarith) (by linarith) (by linarith); rwa [x1_box (by linarith) (by linarith) (by linarith)] at this
    | 8 => exact x1_south (c := deg (-160.0)) (lo := (-π)) (hi := (deg (-100.0))) t0 t1 e
    | 9 => exact x1_south (c := deg (-60.0)) (lo := (deg (-100.0))) (hi := (deg (-20.0))) t0 t1 e
    | 10 => exact x1_south (c := deg (20.0)) (lo := (deg (-20.0))) (hi := (deg (80.0))) t0 t1 e
    | 11 => exact x1_south (c := deg (140.0)) (lo := (deg (80.0))) (hi := π) t0 t1 e
  · match i with
    | 0 => exact x1_igh0 st sb g0 g1
    | 1 => exact x1_igh1 st sb g0 g1
    | 2 => exact x1_igh2 st sb g0 g1
    | 3 => exact x1_igh3 st sb g0 g1
    | 4 => exact x1_igh4 st sb g0 g1
    | 5 => exact x1_igh5 st sb g0 g1
    | 6 => exact x1_igh6 st sb g0 g1
    | 7 => exact x1_igh7 st sb g0 g1
    | 8 => exact x1_igh8 st sb g0 g1
    | 9 => exact x1_igh9 st sb g0 g1
    | 10 => exact x1_igh10 st sb g0 g1
    | 11 => exact x1_igh11 st sb g0 g1
  · have r : ∀ i, p ∈ (![box (-π) (deg (-40.0)) PHI_B (π / 2),
    box (deg (-40.0)) π PHI_B (π / 2),
    box (-π) (deg (-40.0)) 0 PHI_B,
    box (deg (-40.0)) π 0 PHI_B,
    box (-π) (deg (-100.0)) (-PHI_B) 0,
    box (deg (-100.0)) (deg (-20.0)) (-PHI_B) 0,
    box (deg (-20.0)) (deg (80.0)) (-PHI_B) 0,
    box (deg (80.0)) π (-PHI_B) 0,
    box (-π) (deg (-100.0)) (-(π / 2)) (-PHI_B),
    box (deg (-100.0)) (deg (-20.0)) (-(π / 2)) (-PHI_B),
    box (deg (-20.0)) (deg (80.0)) (-(π / 2)) (-PHI_B),
    box (deg (80.0)) π (-(π / 2)) (-PHI_B)] : Fin 12 → Set (ℝ × ℝ)) i → ighRank p = i := fun i h => match i, h with
      | 0, h => x1_ighRank0 p h
      | 1, h => x1_ighRank1 p h
      | 2, h => x1_ighRank2 p h
      | 3, h => x1_ighRank3 p h
      | 4, h => x1_ighRank4 p h
      | 5, h => x1_ighRank5 p h
      | 6, h => x1_ighRank6 p h
      | 7, h => x1_ighRank7 p h
      | 8, h => x1_ighRank8 p h
      | 9, h => x1_ighRank9 p h
      | 10, h => x1_ighRank10 p h
      | 11, h => x1_ighRank11 p h
    rw [← r i hi, ← r j hj]

end ProjModel.X1Lobes
