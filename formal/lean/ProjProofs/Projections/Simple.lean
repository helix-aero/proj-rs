import ProjProofs.Projections.Globe
import ProjProofs.LemmasA
import ProjModel.Gen.projections.simple.s01
import ProjModel.Gen.projections.simple.s02

/-! # `simple`: the pseudocylindrical and cylindrical projections in closed form -/

namespace ProjModel.Gen.projections.simple

open Real ProjModel.LotA

theorem Cc.forward_error_iff (self : Cc) (lam phi : ℝ) :
    Cc.forward self lam phi = .error .OutsideDomain ↔ |(|phi| - π / 2)| ≤ 1.0e-10 := by
  unfold Cc.forward EPS10
  simp only [num_abs, num_tan, fracPi2_real]
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

theorem Cc.inverse_forward (self : Cc) (x y : ℝ) (h : |(|arctan y| - π / 2)| > 1.0e-10) :
    ∃ lam phi, Cc.inverse self x y = .ok (lam, phi) ∧ |phi| < π / 2 ∧ Cc.forward self lam phi = .ok (x, y) := by
  refine ⟨_, _, rfl, abs_lt.mpr ⟨neg_pi_div_two_lt_arctan y, arctan_lt_pi_div_two y⟩, ?_⟩
  unfold Cc.forward EPS10
  simp only [num_abs, num_tan, fracPi2_real, num_atan]
  rw [ite_eq_right (not_le.mpr h), tan_arctan]; rfl

theorem collg_fwd (self : Collg) (lam phi : ℝ) : Collg.forward self lam phi =
    .ok (1.12837916709551257390 * lam * √(1 - sin phi), 1.77245385090551602729 * (1 - √(1 - sin phi))) := by
  unfold Collg.forward
  have : (if 1.0 - sin phi ≤ 0.0 then (0.0 : ℝ) else √(1.0 - sin phi)) = √(1 - sin phi) := by
    norm_num
    intro h; exact (sqrt_eq_zero_of_nonpos (by linarith)).symm
  simp only [num_sin, num_sqrt]
  rw [this]; norm_num

theorem Collg.round_trip (self : Collg) (lam phi x y : ℝ) (h : |phi| < π / 2)
    (ok : Collg.forward self lam phi = .ok (x, y)) : Collg.inverse self x y = .ok (lam, phi) := by
  have hs : |sin phi| < 1 := abs_sin_lt_one h
  have hs1 := abs_lt.mp hs
  have hw2 : √(1 - sin phi) * √(1 - sin phi) = 1 - sin phi := mul_self_sqrt (by linarith)
  have hw3 : 0 < √(1 - sin phi) := sqrt_pos.mpr (by linarith)
  rw [collg_fwd] at ok; cases ok
  have e : (1.0 : ℝ) - (1.77245385090551602729 * (1 - √(1 - sin phi)) / 1.77245385090551602729 - 1.0) *
      (1.77245385090551602729 * (1 - √(1 - sin phi)) / 1.77245385090551602729 - 1.0) = sin phi := by
    rw [mul_div_cancel_left₀ _ (by norm_num)]; norm_num; linarith
  unfold Collg.inverse
  simp only [num_abs, num_asin, num_sin, num_sqrt]
  rw [e, arcsin_sin_abs h.le]
  norm_num [hs, not_le.mpr hs1.2]
  field_simp

theorem Collg.pole (self : Collg) (lam : ℝ) : ∃ x y, Collg.forward self lam (π / 2) = .ok (x, y) ∧
    Collg.inverse self x y = .ok (0, π / 2) := by
  refine ⟨_, _, collg_fwd _ _ _, ?_⟩
  unfold Collg.inverse
  simp only [num_abs, num_asin, num_sin, num_sqrt, fracPi2_real, sin_pi_div_two, ONEEPS]
  norm_num

theorem Collg.area (self : Collg) (lam phi : ℝ) (h : |phi| < π / 2) :
    ∃ k, AreaScale (Collg.forward self) lam phi k ∧ |k - 1| < 1e-18 := by
  have hs1 := abs_lt.mp (abs_sin_lt_one h)
  have hw3 : 0 < √(1 - sin phi) := sqrt_pos.mpr (by linarith)
  have hd := ((hasDerivAt_sin phi).const_sub 1).sqrt (by linarith)
  refine ⟨1.12837916709551257390 * 1.77245385090551602729 / 2, .of_pseudo (fun l => .of_forall fun p => ?_)
    (hd.const_mul 1.12837916709551257390) ((hd.const_sub 1).const_mul 1.77245385090551602729) ?_, by norm_num [abs_lt]⟩
  · rw [collg_fwd]; congr 2; ring
  · field_simp

noncomputable def comillF (t : ℝ) : ℝ := t * (0.9902 + t * t * (0.1604 + -0.03054 * (t * t)))

noncomputable def comillF' (t : ℝ) : ℝ := 0.9902 + t * t * (3.0 * 0.1604 + 5.0 * -0.03054 * (t * t))

theorem comill_deriv (t : ℝ) : HasDerivAt comillF (comillF' t) t := by
  have : comillF = fun t : ℝ => 0.9902 * t + 0.1604 * t ^ 3 - 0.03054 * t ^ 5 := by
    funext t; unfold comillF; ring
  rw [this]
  refine ((((hasDerivAt_id t).const_mul 0.9902).add ((hasDerivAt_pow 3 t).const_mul 0.1604)).sub
    ((hasDerivAt_pow 5 t).const_mul 0.03054)).congr_deriv ?_
  unfold comillF'; norm_num; ring

/-- `comill` has no closed inverse: the Newton iteration converges for every latitude up to 89.95 degrees. -/
theorem Comill.round_trip (self : Comill) (lam phi x y : ℝ) (h : |phi| ≤ 1.57)
    (ok : Comill.forward self lam phi = .ok (x, y)) :
    ∃ phi', Comill.inverse self x y = .ok (lam, phi') ∧ |phi' - phi| ≤ 1e-11 := by
  have hf : Comill.forward self lam phi = .ok (lam, comillF phi) := rfl
  rw [hf] at ok; cases ok
  have hp0 : phi ^ 2 ≤ 24649 / 10000 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
  have h3 : |(0.1604 + -0.03054 * (phi * phi)) * (phi * phi)- 0.0098| ≤ 0.2004 := by
    rw [abs_le]; norm_num; constructor <;>
      nlinarith [sq_nonneg phi, mul_nonneg (sq_nonneg phi) (sub_nonneg.mpr hp0)]
  have hR : |comillF phi - phi| ≤ 0.31463 := by
    have e : comillF phi - phi = phi * ((0.1604 + -0.03054 * (phi * phi)) * (phi * phi)- 0.0098) := by
      unfold comillF; norm_num; ring
    rw [e, abs_mul]
    exact (mul_le_mul h h3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hy : |comillF phi| ≤ 1.8849 := by
    have := abs_add_le (comillF phi - phi) phi
    rw [sub_add_cancel] at this
    norm_num at h hR ⊢; linarith
  have hz : ∀ z, |z - phi| ≤ |comillF phi - phi| → 0 ≤ z ^ 2 * (35537 / 10000 - z ^ 2) ∧ z ^ 2 ≤ 35537 / 10000 := by
    intro z hz
    have := abs_add_le (z - phi) phi
    rw [sub_add_cancel] at this
    have h4 : |z| ≤ 1.88463 := by norm_num at h hR ⊢; linarith
    have h5 : z ^ 2 ≤ 35537 / 10000 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans (by norm_num)
    exact ⟨mul_nonneg (sq_nonneg z) (by linarith), h5⟩
  unfold Comill.inverse
  simp only [num_abs, num_pi]
  rw [clampF_eq (hy.trans (by have := pi_gt_d4; norm_num at this ⊢; linarith))]
  generalize hm : (forIn (Rs.rangeI 0 100) _ _ : Except Gen.engine.TransformError _) = m
  obtain ⟨r, hr, hr2⟩ : ∃ r, m = .ok (r, true) ∧ |r - phi| ≤ 0.7743 * 1.0e-11 := by
    rw [← hm]
    refine newton_loop (Rs.rangeI 0 100) (F := comillF) (F' := comillF') (m := 0.7718) (R := |comillF phi - phi|) (fun a s => ?_) comill_deriv
      (by norm_num) (by norm_num) le_rfl (fun z h => ?_) (fun z _ => ?_) (by rw [size_rangeI]; norm_num) ?_
    · rfl
    · obtain ⟨h4, h5⟩ := hz z h; unfold comillF'; norm_num; nlinarith [sq_nonneg z]
    · unfold comillF'; norm_num; nlinarith [sq_nonneg (z ^ 2 - 1.5756)]
    · rw [size_rangeI]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by norm_num)) (by norm_num)) ?_
      norm_num
  subst hr
  exact ⟨r, rfl, hr2.trans (by norm_num)⟩

/-! ## `eck1`, `eck2` -/

theorem Eck1.round_trip (self : Eck1) (lam phi x y : ℝ) (h : |phi| ≤ π / 2)
    (ok : Eck1.forward self lam phi = .ok (x, y)) : Eck1.inverse self x y = .ok (lam, phi) := by
  cases ok
  have hp := pi_lt_d2
  have : 0 < 1.0 - 0.31830988618379067154 * |phi| := by norm_num at hp ⊢; linarith
  unfold Eck1.inverse
  simp only [num_abs]
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  refine globe.on_globe_ok h ?_ rfl; field_simp

theorem Mill.round_trip (self : Mill) (lam phi x y : ℝ) (h : |phi| ≤ π / 2)
    (ok : Mill.forward self lam phi = .ok (x, y)) : Mill.inverse self x y = .ok (lam, phi) := by
  cases ok
  have hp := abs_le.mp h
  have hpi := pi_pos
  unfold Mill.inverse Rs.fracPi4
  simp only [num_ln, num_tan, num_atan, num_exp, num_pi]
  have e : (0.8 : ℝ) * (log (tan (π / 4.0 + phi * 0.4)) * 1.25) = log (tan (π / 4.0 + phi * 0.4)) := by
    norm_num; ring
  rw [e, exp_log, arctan_tan]
  · refine globe.on_globe_ok h rfl ?_; norm_num; ring
  · norm_num; linarith
  · norm_num; linarith
  · apply tan_pos_of_pos_of_lt_pi_div_two <;> norm_num <;> linarith

theorem Wag2.round_trip (self : Wag2) (lam phi x y : ℝ) (h : |phi| ≤ π / 2)
    (ok : Wag2.forward self lam phi = .ok (x, y)) : Wag2.inverse self x y = .ok (lam, phi) := by
  have hs : |0.88022 * sin (0.88550 * phi)| < 1 := by
    rw [abs_mul]; have := abs_sin_le_one (0.88550 * phi); norm_num [abs_of_pos] at this ⊢; linarith
  unfold Wag2.forward asin_proj at ok
  simp only [num_sin] at ok
  rw [aasin_of_le_one hs.le] at ok
  simp only [mapError_ok, ok_bind, pure_ok, num_cos] at ok
  cases ok
  have hs' := abs_lt.mp hs
  have hc : 0 < cos (arcsin (0.88022 * sin (0.88550 * phi))) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr hs'.1, arcsin_lt_pi_div_two.mpr hs'.2⟩
  unfold Wag2.inverse asin_proj
  simp only [num_sin, num_cos]
  rw [mul_div_cancel_left₀ _ (by norm_num), sin_arcsin hs'.1.le hs'.2.le, mul_div_cancel_left₀ _ (by norm_num),
    aasin_of_le_one (abs_sin_le_one _)]
  simp only [mapError_ok, ok_bind, pure_ok]
  rw [arcsin_sin_abs, mul_div_cancel_left₀ _ (by norm_num)]
  · refine globe.on_globe_ok h ?_ rfl; field_simp
  · rw [abs_mul]; norm_num [abs_of_pos]; linarith [abs_nonneg phi]

theorem Wag3.round_trip (self : Wag3 ℝ) (lam phi x y : ℝ) (hc : self.cx ≠ 0) (h : |phi| ≤ π / 2)
    (ok : Wag3.forward self lam phi = .ok (x, y)) : Wag3.inverse self x y = .ok (lam, phi) := by
  cases ok
  have : 0 < cos (0.6666666666666666666667 * phi) := by
    apply cos_pos_of_abs; rw [abs_mul]; norm_num [abs_of_pos]; linarith [abs_nonneg phi, pi_pos]
  unfold Wag3.inverse
  simp only [num_cos]
  refine globe.on_globe_ok h ?_ rfl; field_simp

theorem Wink1.round_trip (self : Wink1 ℝ) (lam phi x y : ℝ) (h : self.cosphi1 + cos phi ≠ 0) (hp : |phi| ≤ π / 2)
    (ok : Wink1.forward self lam phi = .ok (x, y)) : Wink1.inverse self x y = .ok (lam, phi) := by
  cases ok
  unfold Wink1.inverse
  simp only [num_cos]
  refine globe.on_globe_ok hp ?_ rfl; norm_num; field_simp

theorem eck2_fwd (self : Eck2) (lam phi : ℝ) : Eck2.forward self lam phi =
    .ok (0.46065886596178063902 * lam * √(4 - 3 * sin |phi|),
      if phi < 0 then -(1.44720250911653531871 * (2 - √(4 - 3 * sin |phi|)))
      else 1.44720250911653531871 * (2 - √(4 - 3 * sin |phi|))) := by
  unfold Eck2.forward
  norm_num
  split <;> rfl

theorem Eck2.round_trip (self : Eck2) (lam phi x y : ℝ) (h : |phi| ≤ π / 2)
    (ok : Eck2.forward self lam phi = .ok (x, y)) :
    ∃ phi', Eck2.inverse self x y = .ok (lam, phi') ∧ sin phi' = 0.99999999999999999999 * sin phi ∧
      |phi' - phi| ≤ 1e-9 := by
  rw [eck2_fwd] at ok; cases ok
  have hpi := pi_pos
  have hs0 : 0 ≤ sin (|phi|) := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
  have hs1 := sin_le_one (|phi|)
  have hw2 : √(4 - 3 * sin (|phi|)) * √(4 - 3 * sin (|phi|)) = 4 - 3 * sin (|phi|) := mul_self_sqrt (by linarith)
  have hw1 : 1 ≤ √(4 - 3 * sin (|phi|)) := by apply le_sqrt_of_sq_le; linarith
  set w := √(4 - 3 * sin (|phi|)) with hw
  have hw3 : w ≤ 2 := by nlinarith
  have hs2 : abs (0.99999999999999999999 * sin (|phi|)) < 1 := by
    rw [abs_of_nonneg (by positivity)]; norm_num; linarith
  have hs3 := abs_lt.mp hs2
  have key : Eck2.inverse self (0.46065886596178063902 * lam * w) (if phi < 0 then -(1.44720250911653531871 * (2 - w))
      else 1.44720250911653531871 * (2 - w)) = .ok (lam, arcsin (0.99999999999999999999 * sin phi)) := by
    have hy : abs (if phi < 0 then -(1.44720250911653531871 * (2 - w)) else 1.44720250911653531871 * (2 - w))
        = 1.44720250911653531871 * (2 - w) := by
      have : 0 ≤ 1.44720250911653531871 * (2 - w) := mul_nonneg (by norm_num) (by linarith)
      split
      · rw [abs_neg, abs_of_nonneg this]
      · rw [abs_of_nonneg this]
    have e1 : (2.0 : ℝ) - 1.44720250911653531871 * (2 - w) / 1.44720250911653531871 = w := by
      rw [mul_div_cancel_left₀ _ (by norm_num)]; norm_num
    have e2 : ((4.0 : ℝ) - w * w) * 0.33333333333333333333 = 0.99999999999999999999 * sin (|phi|) := by
      rw [hw2]; norm_num; ring
    have e3 : 0.46065886596178063902 * lam * w / (0.46065886596178063902 * w) = lam := by field_simp
    unfold Eck2.inverse
    simp only [num_abs, num_asin, hy, e1, e2, e3]
    rw [ite_eq_right (show ¬ abs (0.99999999999999999999 * sin (|phi|)) ≥ 1.0 by norm_num at hs2 ⊢; exact hs2)]
    by_cases hp : phi < 0
    · rw [ite_eq_left hp]
      have hw4 : 0 < 2 - w := by
        have : 0 < sin (|phi|) := sin_pos_of_pos_of_lt_pi (abs_pos.mpr hp.ne) (by linarith)
        nlinarith
      rw [ite_eq_left (by norm_num; linarith), abs_of_neg hp, sin_neg, mul_neg, arcsin_neg, neg_neg]; rfl
    · rw [ite_eq_right hp, ite_eq_right (by norm_num; linarith), abs_of_nonneg (not_lt.mp hp)]; rfl
  refine ⟨_, key, ?_, ?_⟩
  · have := abs_le.mp (abs_sin_le_one phi)
    apply sin_arcsin <;> norm_num <;> linarith
  · have h1 : |sin phi| ≤ 1 := abs_sin_le_one phi
    have h2 : |0.99999999999999999999 * sin phi| ≤ 1 := by rw [abs_mul]; norm_num [abs_of_pos] at h1 ⊢; linarith
    refine (abs_arcsin_sub_self_le h2 h).trans ?_
    have h3 : |0.99999999999999999999 * sin phi - sin phi| ≤ 1e-20 :=
      (abs_scale_sub_le (e := 1e-20) (by norm_num [abs_le])).trans (by linarith)
    have h4 : √(|0.99999999999999999999 * sin phi - sin phi| / 2) ≤ 1e-10 :=
      sqrt_le_iff.mpr ⟨by norm_num, by norm_num at h3 ⊢; linarith⟩
    have := pi_lt_d2
    calc _ ≤ 3.15 * 1e-10 := mul_le_mul this.le h4 (sqrt_nonneg _) (by norm_num)
      _ ≤ 1e-9 := by norm_num

theorem Eck2.area (self : Eck2) (lam phi : ℝ) (h : 0 < phi) :
    ∃ k, AreaScale (Eck2.forward self) lam phi k ∧ |k - 1| < 1e-18 := by
  have hs1 := sin_le_one phi
  have hw3 : 0 < √(4 - 3 * sin phi) := sqrt_pos.mpr (by linarith)
  have hd := (((hasDerivAt_sin phi).const_mul 3).const_sub 4).sqrt (by linarith)
  refine ⟨0.46065886596178063902 * 1.44720250911653531871 * 3 / 2, .of_pseudo (fun l => ?_)
    (hd.const_mul 0.46065886596178063902) ((hd.const_sub 2).const_mul 1.44720250911653531871) ?_, by norm_num [abs_lt]⟩
  · filter_upwards [lt_mem_nhds h] with p hp
    rw [eck2_fwd, abs_of_pos hp, ite_eq_right (not_lt.mpr hp.le)]; congr 2; ring
  · field_simp

theorem Gall.round_trip (self : Gall) (lam phi x y : ℝ) (h : |phi| ≤ π / 2)
    (ok : Gall.forward self lam phi = .ok (x, y)) :
    ∃ lam' phi', Gall.inverse self x y = .ok (lam', phi') ∧ |lam' - lam| ≤ 1e-19 * |lam| ∧ |phi' - phi| ≤ 1e-19 := by
  cases ok
  suffices s : ∃ l p, Gall.inverse self _ _ = globe.on_globe l p ∧ |l - lam| ≤ 1e-19 * |lam| ∧ |p - phi| ≤ 1e-19 by
    obtain ⟨l, p, e, a, b⟩ := s
    have near : |p| ≤ π / 2 + 1e-9 := by
      have c := abs_add_le (p - phi) phi
      rw [sub_add_cancel] at c
      have g := pi_gt_three
      norm_num at b h g ⊢; linarith
    exact ⟨l, globe.cap p, e.trans (globe.on_globe_cap near), a, (globe.cap_near p (h.trans le_rfl)).trans b⟩
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [← mul_assoc]; exact abs_scale_sub_le (by norm_num [abs_le])
  · simp only [num_tan, num_atan]
    have hp := abs_le.mp h
    have hpi := pi_pos
    have e1 : (0.5 : ℝ) * phi = phi / 2 := by norm_num; ring
    have e0 : phi = 2.0 * arctan (tan (phi / 2)) := by
      rw [arctan_tan] <;> norm_num <;> linarith
    have ht := abs_tan_half_le_one h
    rw [e1]
    set t := tan (phi / 2)
    rw [e0, ← mul_sub, abs_mul]
    have h1 := abs_arctan_sub_le (1.70710678118654752440 * t * 0.58578643762690495119) t
    have h2 : |1.70710678118654752440 * 0.58578643762690495119 * t - t| ≤ 2e-20 * |t| :=
      abs_scale_sub_le (by norm_num [abs_le])
    rw [show 1.70710678118654752440 * 0.58578643762690495119 * t = 1.70710678118654752440 * t * 0.58578643762690495119 by ring] at h2
    have h3 := h1.trans h2
    rw [show |(2.0 : ℝ)| = 2 by norm_num]
    have h4 : 2e-20 * |t| ≤ 2e-20 := by linarith
    calc _ ≤ 2 * (2e-20 : ℝ) := mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num)
      _ ≤ _ := by norm_num

theorem Eck5.round_trip (self : Eck5) (lam phi x y : ℝ) (h : |phi| ≤ π / 2)
    (ok : Eck5.forward self lam phi = .ok (x, y)) :
    ∃ lam' phi', Eck5.inverse self x y = .ok (lam', phi') ∧ |lam' - lam| ≤ 1e-18 * |lam| ∧ |phi' - phi| ≤ 1e-19 := by
  cases ok
  suffices s : ∃ l p, Eck5.inverse self _ _ = globe.on_globe l p ∧ |l - lam| ≤ 1e-18 * |lam| ∧ |p - phi| ≤ 1e-19 by
    obtain ⟨l, p, e, a, b⟩ := s
    have near : |p| ≤ π / 2 + 1e-9 := by
      have c := abs_add_le (p - phi) phi
      rw [sub_add_cancel] at c
      have g := pi_gt_three
      norm_num at b h g ⊢; linarith
    exact ⟨l, globe.cap p, e.trans (globe.on_globe_cap near), a, (globe.cap_near p (h.trans le_rfl)).trans b⟩
  have h2 : |1.13375401361911319568 * 0.88202554344910296438 * phi - phi| ≤ 1e-20 * |phi| :=
      abs_scale_sub_le (by norm_num [abs_le])
  have hpi := pi_lt_d2
  have h3 : |1.13375401361911319568 * (0.88202554344910296438 * phi) - phi| ≤ 2e-20 := by
    rw [← mul_assoc]; refine h2.trans ?_; norm_num at hpi ⊢; linarith
  refine ⟨_, _, rfl, ?_, h3.trans (by norm_num)⟩
  simp only [num_cos, lit1]
  set p := 1.13375401361911319568 * (0.88202554344910296438 * phi)
  have h4 : |(1 + cos phi) - (1 + cos p)| ≤ 2e-20 := by
    rw [add_sub_add_left_eq_sub]; refine (abs_cos_sub_le _ _).trans ?_; rw [abs_sub_comm]; exact h3
  have h5 : 1 / 2 ≤ 1 + cos p := by
    have := cos_nonneg_of_abs h
    have h7 := (abs_le.mp h4).2
    linarith
  have h6 := abs_lon_sub_le (lam := lam) (C := 2.26750802723822639137 * 0.44101277172455148219) (e := 1e-20)
    (by norm_num [abs_le]) h4 (by norm_num) h5
  rw [show 2.26750802723822639137 * (0.44101277172455148219 * (1 + cos phi) * lam) / (1 + cos p) =
    lam * (2.26750802723822639137 * 0.44101277172455148219 * (1 + cos phi) / (1 + cos p)) by ring]
  refine h6.trans ?_
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

theorem Tcc.forward_error_iff (self : Tcc) (lam phi : ℝ) :
    Tcc.forward self lam phi = .error .OutsideDomain ↔ 1 - (cos phi * sin lam) ^ 2 < 1.0e-10 := by
  unfold Tcc.forward EPS10
  simp only [num_cos, num_sin, lit1, ← sq]
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

/-- What `tcc` puts on the plane: the point of the sphere, seen from the centre on the cylinder tangent along the
central meridian, axis pointing at `lam = 90`. -/
theorem Tcc.on_cylinder (self : Tcc) (lam phi x y : ℝ) (h : |phi| < π / 2) (hl : |lam| < π / 2)
    (ok : Tcc.forward self lam phi = .ok (x, y)) :
    ∃ r > 0, r * cos phi * sin lam = x ∧ r * cos phi * cos lam = cos y ∧ r * sin phi = sin y := by
  unfold Tcc.forward EPS10 at ok
  simp only [num_cos, num_sin, num_sqrt, num_atan2, num_tan, lit1, ← sq] at ok
  split at ok
  · cases ok
  · next h1 =>
    cases ok
    have hc := cos_pos_of_abs h
    have hl := cos_pos_of_abs hl
    have h2 : (0 : ℝ) < 1 - (cos phi * sin lam) ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h1)
    have e0 : (1 : ℝ) - (cos phi * sin lam) ^ 2 = (cos phi * cos lam) ^ 2 + sin phi ^ 2 := by
      nlinarith [sin_sq_add_cos_sq lam, sin_sq_add_cos_sq phi]
    refine ⟨1 / √(1 - (cos phi * sin lam) ^ 2), by positivity, by ring, ?_, ?_⟩
    all_goals
      have e1 : (⟨cos phi * cos lam, sin phi⟩ : ℂ) = (cos phi : ℝ) * ⟨cos lam, tan phi⟩ := by
        apply Complex.ext <;> simp [tan_eq_sin_div_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        field_simp
      have e2 : √(1 - (cos phi * sin lam) ^ 2) = ‖(⟨cos phi * cos lam, sin phi⟩ : ℂ)‖ := by
        rw [Complex.norm_def, Complex.normSq_mk, e0]; congr 1; ring
      have h3 : 0 < ‖(⟨cos phi * cos lam, sin phi⟩ : ℂ)‖ := e2 ▸ sqrt_pos.mpr h2
      rw [← Complex.arg_real_mul _ hc, ← e1, e2]
    · rw [Complex.cos_arg (norm_pos_iff.mp h3)]; simp only; ring
    · rw [Complex.sin_arg]; simp only; ring

theorem EckFamily.round_trip (self : EckFamily ℝ) (lam phi x y : ℝ) (hx : self.cx ≠ 0) (hy : self.cy ≠ 0)
    (h : self.a + √(1 - self.b * phi ^ 2) ≠ 0) (hp : |phi| ≤ π / 2)
    (ok : EckFamily.forward self lam phi = .ok (x, y)) : EckFamily.inverse self x y = .ok (lam, phi) := by
  cases ok
  unfold EckFamily.inverse
  simp only [asqrt_eq, num_eq, lit0, lit1]
  rw [mul_div_cancel_left₀ _ hy]
  have h : self.a + √(1 - self.b * phi * phi) ≠ 0 := by rw [mul_assoc, ← sq]; exact h
  rw [ite_eq_right (mul_ne_zero hx h)]
  refine globe.on_globe_ok hp ?_ rfl; field_simp

/-- The four projections of the family, with the constants of `build`: the hypothesis of `round_trip` holds up to
the pole, excluded for `putp1`. -/
theorem EckFamily.eck3 {phi : ℝ} : (1.0 : ℝ) + √(1 - 0.4052847345693510857755 * phi ^ 2) ≠ 0 := by
  have := sqrt_nonneg (1 - 0.4052847345693510857755 * phi ^ 2)
  rw [lit1]; linarith

theorem EckFamily.kav7_wag6 {phi : ℝ} (h : |phi| ≤ π / 2) : (0.0 : ℝ) + √(1 - 0.30396355092701331433 * phi ^ 2) ≠ 0 := by
  have h1 : phi ^ 2 ≤ (π / 2) ^ 2 := by rw [← sq_abs phi]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have : 0 < 1 - 0.30396355092701331433 * phi ^ 2 := by
    have := pi_lt_d2; have := pi_pos; norm_num at *; nlinarith
  rw [lit0, zero_add]; exact (sqrt_pos.mpr this).ne'

theorem EckFamily.putp1 {phi : ℝ} (h : |phi| < π / 2) : (-0.5 : ℝ) + √(1 - 0.30396355092701331433 * phi ^ 2) ≠ 0 := by
  have h1 : phi ^ 2 < (π / 2) ^ 2 := by rw [← sq_abs phi]; exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
  have h2 : π ^ 2 < 3.14159265358979323847 ^ 2 := pow_lt_pow_left₀ pi_lt_d20 pi_pos.le (by norm_num)
  have : 1 / 2 < √(1 - 0.30396355092701331433 * phi ^ 2) := by
    apply lt_sqrt_of_sq_lt; norm_num at h2 ⊢; nlinarith
  norm_num at this ⊢; linarith

theorem Fahey.round_trip (self : Fahey) (lam phi x y : ℝ) (h : |phi| < π / 2) (h1 : 1e-6 ≤ cos phi)
    (ok : Fahey.forward self lam phi = .ok (x, y)) : Fahey.inverse self x y = .ok (lam, phi) := by
  cases ok
  unfold Fahey.inverse
  have e1 : (0.5 : ℝ) * phi = phi / 2 := by norm_num; ring
  simp only [asqrt_eq, num_abs, num_atan, num_sqrt, num_tan, e1, lit0, lit1, lit2]
  have hc : 0 < cos (phi / 2) := cos_pos_of_abs (by rw [abs_div, abs_two]; linarith [abs_nonneg phi, pi_pos])
  have h2 := tan_half_sq h
  have h3 : 1e-6 ≤ 1 - tan (phi / 2) ^ 2 := by
    rw [h2, le_div_iff₀ (by positivity)]
    have := cos_sq_le_one (phi / 2)
    norm_num at h1 ⊢; linarith
  have hp := abs_lt.mp h
  rw [mul_div_cancel_left₀ _ (by norm_num), ← sq, arctan_tan (by linarith) (by linarith),
    abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1e-6).trans h3), ite_eq_right (not_lt.mpr (le_trans (by norm_num) h3))]
  have : 0 < √(1 - tan (phi / 2) ^ 2) := sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) h3)
  refine globe.on_globe_ok h.le ?_ ?_
  · field_simp
  · ring

theorem cos_one_lower : (0.538 : ℝ) ≤ cos 1 := by
  have h1 := one_sub_sq_div_two_le_cos (x := 1 / 4)
  have h2 : cos (1 / 2) = 2 * cos (1 / 4) ^ 2 - 1 := by rw [← cos_two_mul]; norm_num
  have h3 : cos 1 = 2 * cos (1 / 2) ^ 2 - 1 := by rw [← cos_two_mul]; norm_num
  have h4 : (0.8769 : ℝ) ≤ cos (1 / 2) := by rw [h2]; norm_num at h1 ⊢; nlinarith [mul_self_nonneg (cos (1 / 4) - 31 / 32)]
  rw [h3]; norm_num at h4 ⊢; nlinarith

theorem crast_width {p : ℝ} (h : |p| ≤ 1) : 0.07 ≤ 2 * cos p - 1 := by
  have h1 : cos 1 ≤ cos p := by
    rw [← cos_abs p]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three]) h
  have := cos_one_lower
  norm_num at this ⊢; linarith

/-- Up to 85 degrees: the constants of the two directions are inverse to 18 digits only, and the parallel
shrinks to a point at the pole. -/
theorem Crast.round_trip (self : Crast) (lam phi x y : ℝ) (h : |phi| ≤ 1.49)
    (ok : Crast.forward self lam phi = .ok (x, y)) :
    ∃ lam' phi', Crast.inverse self x y = .ok (lam', phi') ∧ |lam' - lam| ≤ 1e-15 * |lam| ∧ |phi' - phi| ≤ 1e-17 := by
  cases ok
  suffices s : ∃ l p, Crast.inverse self _ _ = globe.on_globe l p ∧ |l - lam| ≤ 1e-15 * |lam| ∧ |p - phi| ≤ 1e-17 by
    obtain ⟨l, p, e, a, b⟩ := s
    have near : |p| ≤ π / 2 + 1e-9 := by
      have c := abs_add_le (p - phi) phi
      rw [sub_add_cancel] at c
      have g := pi_gt_three
      norm_num at b h g ⊢; linarith
    exact ⟨l, globe.cap p, e.trans (globe.on_globe_cap near), a, (globe.cap_near p (h.trans (by have g := pi_gt_three; norm_num at g ⊢; linarith))).trans b⟩
  refine ⟨_, _, rfl, ?_⟩
  simp only [num_cos, num_sin, num_asin, lit1, lit2, lit3]
  set r := phi * 0.333333333333333333 with hr
  have hr1 : |r| ≤ 0.4967 := by rw [hr, abs_mul]; norm_num [abs_of_pos] at h ⊢; linarith
  have hs : |sin r| ≤ 0.4967 := (abs_sin_le_abs (x := r)).trans hr1
  have hpi := pi_gt_three
  have h1 : |3.06998012383946546542 * sin r * 0.32573500793527994772 - sin r| ≤ 1e-20 := by
    rw [mul_right_comm]
    exact (abs_scale_sub_le (e := 2e-20) (by norm_num [abs_le])).trans (by norm_num at hs ⊢; linarith)
  have h2 : |3.06998012383946546542 * sin r * 0.32573500793527994772| ≤ 0.866 := by
    have := abs_add_le (3.06998012383946546542 * sin r * 0.32573500793527994772 - sin r) (sin r)
    rw [sub_add_cancel] at this
    norm_num at h1 hs this ⊢; linarith
  have h3 := abs_arcsin_sub_le_two h2 (hs.trans (by norm_num))
  rw [arcsin_sin_abs (hr1.trans (by norm_num; linarith))] at h3
  set a := arcsin (3.06998012383946546542 * sin r * 0.32573500793527994772)
  have h4 : |a - r| ≤ 2e-20 := h3.trans (by norm_num at h1 ⊢; linarith)
  have e1 : 3 * a - phi = 3 * (a - r) + (3 * 0.333333333333333333 * phi - phi) := by rw [hr]; ring
  have h5 : |3 * a - phi| ≤ 1.6e-18 := by
    have h6 : |3 * 0.333333333333333333 * phi - phi| ≤ 1e-18 * |phi| := abs_scale_sub_le (by norm_num [abs_le])
    rw [e1]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    norm_num at h4 h6 h ⊢; linarith
  refine ⟨?_, h5.trans (by norm_num)⟩
  set q := (3 * a + 3 * a) * 0.333333333333333333 with hq
  have e2 : r + r - q = -(2 * 0.333333333333333333 * (3 * a - phi)) := by rw [hq, hr]; ring
  have h7 : |r + r - q| ≤ 2e-18 := by
    rw [e2, abs_neg, abs_mul, abs_of_pos (by norm_num)]; norm_num at h5 ⊢; linarith
  have h8 : |(2 * cos (r + r) - 1) - (2 * cos q - 1)| ≤ 4e-18 := by
    have := (abs_cos_sub_le (r + r) q).trans h7
    rw [show (2 * cos (r + r) - 1) - (2 * cos q - 1) = 2 * (cos (r + r) - cos q) by ring, abs_mul, abs_two]
    norm_num at this ⊢; linarith
  have h9 : |q| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub q (r + r)
    rw [abs_sub_comm] at this
    have h10 : |r + r| = 2 * |r| := by rw [← two_mul, abs_mul, abs_two]
    norm_num at h7 hr1 ⊢; linarith
  have h11 := abs_lon_sub_le (lam := lam) (C := 0.97720502380583984317 * 1.02332670794648848847) (e := 2e-20)
    (by norm_num [abs_le]) h8 (by norm_num) (crast_width h9)
  rw [show 0.97720502380583984317 * lam * (2 * cos (r + r) - 1) * 1.02332670794648848847 / (2 * cos q - 1) =
    lam * (0.97720502380583984317 * 1.02332670794648848847 * (2 * cos (r + r) - 1) / (2 * cos q - 1)) by ring]
  refine h11.trans ?_
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-! ## `fouc_s` -/

theorem FoucS.area (self : FoucS ℝ) (lam phi : ℝ) (h : self.n + self.n1 * cos phi ≠ 0) :
    AreaScale (FoucS.forward self) lam phi 1 := by
  have hc : ∀ᶠ p in nhds phi, self.n + self.n1 * cos p ≠ 0 :=
    (continuous_const.add (continuous_const.mul continuous_cos)).continuousAt.eventually_ne h
  refine .of_pseudo (g := fun p => cos p / (self.n + self.n1 * cos p)) (h := fun p => self.n * p + self.n1 * sin p)
    (fun l => .of_forall fun p => ?_) ((hasDerivAt_cos phi).div (((hasDerivAt_cos phi).const_mul _).const_add _) h)
    (((hasDerivAt_id phi).const_mul _).add ((hasDerivAt_sin phi).const_mul _)) ?_
  · unfold FoucS.forward; simp only [num_cos, num_sin]; congr 2; ring
  · rw [div_mul_eq_mul_div, one_mul, mul_one, mul_div_assoc, div_self h, mul_one]

theorem FoucS.round_trip_zero (self : FoucS ℝ) (lam phi x y : ℝ) (hn : self.n = 0) (hn1 : self.n1 = 1)
    (h : |phi| < π / 2) (ok : FoucS.forward self lam phi = .ok (x, y)) :
    FoucS.inverse self x y = .ok (lam, phi) := by
  cases ok
  have hc := cos_pos_of_abs h
  unfold FoucS.inverse asin_proj
  simp only [num_eq, hn, hn1, lit0, num_cos, num_sin, ite_true, zero_mul, zero_add, one_mul]
  rw [aasin_of_le_one (abs_sin_le_one _)]
  simp only [mapError_ok, ok_bind, pure_ok, arcsin_sin_abs h.le]
  refine globe.on_globe_ok h.le ?_ rfl; field_simp

/-- Away from `n = 0` the latitude comes from Newton's method, ten rounds at most: the answer is a pole when it
does not settle, else a point the forward sends back to `x` exactly and to `y` within `1e-14`. -/
theorem FoucS.inverse_exit (self : FoucS ℝ) (x y lam phi : ℝ) (h0 : 0 < self.n) (h1 : self.n ≤ 1)
    (hn1 : self.n1 = 1 - self.n) (h : FoucS.inverse self x y = .ok (lam, phi)) :
    phi = -(π / 2) ∨ phi = π / 2 ∨ ∃ X Y, FoucS.forward self lam phi = .ok (X, Y) ∧
      (cos phi ≠ 0 → self.n + self.n1 * cos phi ≠ 0 → X = x) ∧ (|Y - y| ≤ 1e-14 ∨ self.n + self.n1 * cos phi = 0) := by
  unfold FoucS.inverse at h
  simp only [num_eq, h0.ne', num_cos, num_sin, num_abs, lit0, fracPi2_real, ite_false, pure_ok] at h
  generalize hm : (forIn [:Rs.loopFuel] _ _ : Except Gen.engine.TransformError _) = m at h
  rcases m with e | s
  · cases h
  have inv := range_inv _ _ (fun s => s.2.2 = false) (fun s => s.2.2 = false ∨
      ∃ z, s.1 = z - (self.n * z + self.n1 * sin z - y) / (self.n + self.n1 * cos z) ∧
        |(self.n * z + self.n1 * sin z - y) / (self.n + self.n1 * cos z)| < 1.0e-7) ?_ ?_ _ s rfl hm
  · by_cases hs : s.2.2 = true
    · simp only [ok_bind, hs, not_true_eq_false, ite_false] at h
      obtain ⟨hl, hc, -⟩ := globe.on_globe_sound h
      rcases globe.cap_cases s.1 with ⟨-, e⟩ | e | e
      rotate_left
      · exact .inl (hc.symm.trans e)
      · exact .inr (.inl (hc.symm.trans e))
      have hp := e.symm.trans hc
      obtain ⟨z, e, hz⟩ : ∃ z, s.1 = z - (self.n * z + self.n1 * sin z - y) / (self.n + self.n1 * cos z) ∧
        |(self.n * z + self.n1 * sin z - y) / (self.n + self.n1 * cos z)| < 1.0e-7 := by
        rcases inv with h | h | h
        · rw [hs] at h; cases h
        · rw [hs] at h; cases h
        · exact h
      rw [hp] at hl e
      right; right
      refine ⟨_, _, rfl, fun hc hn => ?_, ?_⟩
      · simp only [num_cos]; rw [← hl]; field_simp
      · by_cases hz0 : self.n + self.n1 * cos z = 0
        · right; rw [hz0, div_zero, sub_zero] at e; rw [e]; exact hz0
        · left
          have := newton_quad (G := fun t => self.n * t + self.n1 * sin t) (G' := fun t => self.n + self.n1 * cos t)
            (fun t => (((hasDerivAt_id t).const_mul self.n).add ((hasDerivAt_sin t).const_mul self.n1)).congr_deriv (by ring))
            (K := 1) (fun a b => ?_) (z := z) (p := y) hz0
          · rw [← e] at this
            refine this.trans ?_
            rw [one_mul, ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hz.le 2).trans (by norm_num)
          · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
            refine mul_le_mul ?_ (abs_cos_sub_le a b) (abs_nonneg _) (by norm_num)
            rw [hn1, abs_le]; constructor <;> linarith
    · rw [ok_bind, ite_eq_left hs] at h
      split at h
      · rw [← (globe.on_globe_sound h).2.1]
        rcases globe.cap_cases (-(π / 2)) with ⟨-, e⟩ | e | e <;> rw [e]
        exacts [.inl rfl, .inl rfl, .inr (.inl rfl)]
      · rw [← (globe.on_globe_sound h).2.1]
        rcases globe.cap_cases (π / 2) with ⟨-, e⟩ | e | e <;> rw [e]
        exacts [.inr (.inl rfl), .inl rfl, .inr (.inl rfl)]
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · cases e
    · split at e
      · cases e
      · cases e; exact hs
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · cases e; exact .inl hs
    · split at e
      · next h => cases e; exact .inr ⟨_, rfl, h⟩
      · cases e

/-! ## `eck4` -/

theorem asin_proj_ok {v : ℝ} (h : |v| ≤ 1.00000000000001) : asin_proj v = .ok (arcsin v) := by
  unfold asin_proj; rw [aasin_ok h]; rfl

/-- No longitude past 180 degrees comes out of the inverse, unless `+over` asks for them. -/
theorem Eck4.inverse_range (self : Eck4) (x y lam phi : ℝ) (ho : self.over = false)
    (h : Eck4.inverse self x y = .ok (lam, phi)) : |lam| ≤ π := by
  unfold Eck4.inverse at h
  simp only [num_abs, num_pi, ho, Bool.false_eq_true, not_false_eq_true, ite_true, lit0, pure_ok, throw_error] at h
  have key : ∀ p : ℝ × ℝ, (if |p.1| - π > 0 then
      (if |p.1| - π > 1.0e-10 then (.error .OutsideDomain : Except Gen.engine.TransformError (ℝ × ℝ))
        else .ok (if p.1 > 0 then π else -π, p.2)) else .ok (p.1, p.2)) = .ok (lam, phi) → |lam| ≤ π := by
    intro p hp
    split at hp
    · split at hp
      · cases hp
      · cases hp
        split
        · rw [abs_of_pos pi_pos]
        · rw [abs_neg, abs_of_pos pi_pos]
    · next h => cases hp; linarith
  split at h
  · exact key (_, _) h
  · match h1 : asin_proj (y * 0.75386330736002178205) with
    | .error e => rw [h1] at h; cases h
    | .ok t =>
      match h2 : asin_proj ((t + y * 0.75386330736002178205 * (Num.cos t + 2.0)) * 0.28004957675577868795) with
      | .error e => rw [h1] at h; simp only [ok_bind, h2] at h; split at h <;> cases h
      | .ok p =>
        rw [h1] at h
        simp only [ok_bind, h2] at h
        exact key (_, _) h

theorem Eck4.area (self : Eck4) (x y : ℝ) (h : |y * 0.75386330736002178205| < 1 - 1.0e-12)
    (hl : |x / (0.42223820031577120149 * (1 + cos (arcsin (y * 0.75386330736002178205))))| < π)
    (h1 : |(arcsin (y * 0.75386330736002178205) + y * 0.75386330736002178205 * (cos (arcsin (y * 0.75386330736002178205)) + 2))
      * 0.28004957675577868795| < 1) :
    ∃ k, InvAreaScale (Eck4.inverse self) x y k ∧ |k - 1| ≤ 1e-19 := by
  refine ⟨0.75386330736002178205 * 0.28004957675577868795 * 2 / 0.42223820031577120149, ?_, by norm_num [abs_le]⟩
  have h' := abs_lt.mp (h.trans (by norm_num : (1 : ℝ) - 1.0e-12 < 1))
  have hc : 0 < cos (arcsin (y * 0.75386330736002178205)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr h'.1, arcsin_lt_pi_div_two.mpr h'.2⟩
  have hne : 0.42223820031577120149 * (1 + cos (arcsin (y * 0.75386330736002178205))) ≠ 0 :=
    (mul_pos (by norm_num) (by linarith)).ne'
  have hdy : HasDerivAt (fun v : ℝ => v * 0.75386330736002178205) 0.75386330736002178205 y := by
    simpa using (hasDerivAt_id y).mul_const (0.75386330736002178205 : ℝ)
  have ht := (hasDerivAt_arcsin h'.1.ne' h'.2.ne).comp y hdy
  have key : ∀ u v, |v * 0.75386330736002178205| < 1 - 1.0e-12 →
      |u / (0.42223820031577120149 * (1 + cos (arcsin (v * 0.75386330736002178205))))| < π →
      |(arcsin (v * 0.75386330736002178205) + v * 0.75386330736002178205 * (cos (arcsin (v * 0.75386330736002178205)) + 2))
        * 0.28004957675577868795| < 1 →
      Eck4.inverse self u v = .ok (u * (1 / (0.42223820031577120149 * (1 + cos (arcsin (v * 0.75386330736002178205))))),
        arcsin ((arcsin (v * 0.75386330736002178205) + v * 0.75386330736002178205 * (cos (arcsin (v * 0.75386330736002178205)) + 2))
        * 0.28004957675577868795)) := by
    intro u v h1 h2 h3
    unfold Eck4.inverse
    simp only [num_abs, num_pi, num_cos, lit0, lit1, lit2, pure_ok, throw_error]
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le]; intro _; linarith),
      asin_proj_ok (h1.le.trans (by norm_num))]
    simp only [ok_bind]
    rw [asin_proj_ok (h3.le.trans (by norm_num))]
    simp only [ok_bind]
    rw [ite_eq_right (show ¬ (|u / (0.42223820031577120149 * (1 + cos (arcsin (v * 0.75386330736002178205))))| - π > 0) by linarith)]
    split <;> (congr 2; ring)
  refine .of_arcsin' (g := fun v => 1 / (0.42223820031577120149 * (1 + cos (arcsin (v * 0.75386330736002178205)))))
    (s := fun v => (arcsin (v * 0.75386330736002178205) + v * 0.75386330736002178205 * (cos (arcsin (v * 0.75386330736002178205)) + 2)) * 0.28004957675577868795)
    ?_ ?_ (((ht.cos.const_add 1).const_mul 0.42223820031577120149).fun_inv hne |>.congr_of_eventuallyEq (.of_forall fun _ => one_div _))
    ((ht.add (hdy.mul (ht.cos.add_const 2))).mul_const _) h1 ?_
  · have : ContinuousAt (fun u => u / (0.42223820031577120149 * (1 + cos (arcsin (y * 0.75386330736002178205))))) x := by fun_prop
    filter_upwards [eventually_abs_lt this hl] with u hu
    exact key u y h hu h1
  · have c1 : ContinuousAt (fun v : ℝ => v * 0.75386330736002178205) y := by fun_prop
    have c2 : ContinuousAt (fun v => x / (0.42223820031577120149 * (1 + cos (arcsin (v * 0.75386330736002178205))))) y :=
      continuousAt_const.div (by fun_prop) hne
    have c3 : ContinuousAt (fun v : ℝ => (arcsin (v * 0.75386330736002178205) + v * 0.75386330736002178205 * (cos (arcsin (v * 0.75386330736002178205)) + 2)) * 0.28004957675577868795) y := by
      fun_prop
    filter_upwards [eventually_abs_lt c1 h, eventually_abs_lt c2 hl, eventually_abs_lt c3 h1] with v h1 h2 h3
    exact key x v h1 h2 h3
  · have e : √(1 - (y * 0.75386330736002178205) ^ 2) = cos (arcsin (y * 0.75386330736002178205)) := (cos_arcsin _).symm
    have e2 : sin (arcsin (y * 0.75386330736002178205)) = y * 0.75386330736002178205 := sin_arcsin h'.1.le h'.2.le
    have e3 := sin_sq_add_cos_sq (arcsin (y * 0.75386330736002178205))
    simp only [Function.comp_apply, e, e2] at e3 ⊢
    generalize cos (arcsin (y * 0.75386330736002178205)) = c at *
    generalize y * 0.75386330736002178205 = s at *
    have e4 : s * s = 1 - c * c := by linarith
    field_simp
    linear_combination -e3

/-- What the forward answers when it settles in its six rounds: the point of an auxiliary angle `t` that solves the
equal-area equation within `6e-14`. Else it answers the pole line. -/
theorem Eck4.forward_exit (self : Eck4) (lam phi x y : ℝ) (ok : Eck4.forward self lam phi = .ok (x, y)) :
    (x = 0.42223820031577120149 * lam ∧ |y| = 1.32650042817700232218) ∨
    ∃ t, x = 0.42223820031577120149 * lam * (1 + cos t) ∧ y = 1.32650042817700232218 * sin t ∧
      (1 + cos t * (cos t + 2) - sin t * sin t = 0 ∨
        |t + sin t * (cos t + 2) - 3.57079632679489661922 * sin phi| ≤ 6e-14) := by
  unfold Eck4.forward at ok
  simp only [num_cos, num_sin, num_abs, pure_ok, lit0, lit1, lit2] at ok
  generalize hm : (forIn (Rs.rangeI 0 6) _ _ : Except Gen.engine.TransformError _) = m at ok
  rcases m with e | s
  · cases ok
  have inv := array_inv _ _ (fun s => s.2.2 = false) (fun s => ∃ z, s.2.1 = z -
      (z + sin z * (cos z + 2) - 3.57079632679489661922 * sin phi) / (1 + cos z * (cos z + 2) - sin z * sin z) ∧
      |(z + sin z * (cos z + 2) - 3.57079632679489661922 * sin phi) / (1 + cos z * (cos z + 2) - sin z * sin z)| < 1.0e-7)
    ?_ ?_ _ s rfl hm
  · simp only [ok_bind] at ok
    split at ok
    · next hs =>
      right
      cases ok
      refine ⟨_, rfl, rfl, ?_⟩
      rcases inv with h | ⟨z, e, hz⟩
      · rw [hs] at h; cases h
      · by_cases h0 : 1 + cos z * (cos z + 2) - sin z * sin z = 0
        · left; rw [h0, div_zero, sub_zero] at e; rw [e]; exact h0
        · right
          have hq := newton_quad (G := fun t => t + sin t * (cos t + 2)) (G' := fun t => 1 + cos t * (cos t + 2) - sin t * sin t) (K := 6)
            (fun t => ((hasDerivAt_id t).add ((hasDerivAt_sin t).mul ((hasDerivAt_cos t).add_const 2))).congr_deriv (by ring))
            (fun a b => ?_) (z := z) (p := 3.57079632679489661922 * sin phi) h0
          · rw [← e] at hq
            refine hq.trans ?_
            rw [← sq_abs]
            calc _ ≤ 6 * (1.0e-7 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz.le 2) (by norm_num)
              _ ≤ _ := by norm_num
          · have e1 : 1 + cos a * (cos a + 2) - sin a * sin a - (1 + cos b * (cos b + 2) - sin b * sin b) =
                2 * (cos a + cos b + 1) * (cos a - cos b) := by
              linear_combination sin_sq_add_cos_sq b - sin_sq_add_cos_sq a
            rw [e1, abs_mul]
            refine mul_le_mul ?_ (abs_cos_sub_le a b) (abs_nonneg _) (by norm_num)
            have h1 := cos_le_one a; have h2 := cos_le_one b; have h3 := neg_one_le_cos a; have h4 := neg_one_le_cos b
            rw [abs_le]; constructor <;> linarith
    · left
      split at ok <;> cases ok <;> refine ⟨rfl, ?_⟩
      · rw [abs_neg, abs_of_pos (by norm_num)]
      · rw [abs_of_pos (by norm_num)]
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · cases e
    · cases e; exact hs
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · next h => cases e; exact ⟨_, rfl, h⟩
    · cases e

/-- The transverse equal-area cylinder is undone exactly. -/
theorem Tcea.round_trip (self : Tcea ℝ) (lam phi x y : ℝ) (hk : self.k0 ≠ 0) (h : |phi| < π / 2)
    (h1 : -π < lam) (h2 : lam ≤ π)
    (ok : Tcea.forward self lam phi = .ok (x, y)) : Tcea.inverse self x y = .ok (lam, phi) := by
  cases ok
  have hc := cos_pos_of_abs h
  unfold Tcea.inverse
  simp only [num_cos, num_sin, num_atan2, num_tan, num_sqrt, num_asin, pure_ok]
  have e1 : self.k0 * (Complex.arg ⟨cos lam, tan phi⟩ - self.phi0) / self.k0 + self.phi0 =
      Complex.arg ⟨cos phi * cos lam, sin phi⟩ := by
    have : (⟨cos phi * cos lam, sin phi⟩ : ℂ) = (cos phi : ℝ) * ⟨cos lam, tan phi⟩ := by
      apply Complex.ext <;> simp [tan_eq_sin_div_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      field_simp
    rw [this, Complex.arg_real_mul _ hc]; field_simp; ring
  have e2 : cos phi * sin lam / self.k0 * self.k0 = cos phi * sin lam := by field_simp
  have e3 : √(1.0 - cos phi * sin lam * (cos phi * sin lam)) = ‖(⟨cos phi * cos lam, sin phi⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    norm_num
    nlinarith [sin_sq_add_cos_sq lam, sin_sq_add_cos_sq phi]
  rw [e1, e2, e3, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  simp only
  rw [arg_polar hc h1 h2, arcsin_sin_abs h.le]

end ProjModel.Gen.projections.simple
