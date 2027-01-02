import ProjProofs.LemmasA
import ProjModel.Gen.projections.misc.s01

/-! # `misc`: `nell`, `putp2` and the projections that have no inverse -/

namespace ProjModel.Gen.projections.misc

open Real ProjModel.LotA

theorem asin_or_ok {v : ℝ} (h : |v| ≤ 1.00000000000001) : asin_or v = .ok (arcsin v) := by
  unfold asin_or; rw [aasin_ok h]; rfl

theorem no_inverse_eq : (no_inverse : Except Gen.engine.TransformError (ℝ × ℝ)) = .error .NoInverse := rfl

/-! ## Symmetries: the two hemispheres and the two halves are images of each other -/

theorem August.odd (self : August) (lam phi x y : ℝ) (h : August.forward self lam phi = .ok (x, y)) :
    August.forward self (-lam) (-phi) = .ok (-x, -y) := by
  unfold August.forward at *
  simp only [num_tan, num_cos, num_sin, num_sqrt, pure_ok, Except.ok.injEq, Prod.mk.injEq, mul_neg, neg_mul, tan_neg, sin_neg, cos_neg,
    neg_neg, neg_div] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem Denoy.odd (self : Denoy) (lam phi x y : ℝ) (h : Denoy.forward self lam phi = .ok (x, y)) :
    Denoy.forward self (-lam) (-phi) = .ok (-x, -y) := by
  unfold Denoy.forward at *
  simp only [num_abs, num_cos, Except.ok.injEq, Prod.mk.injEq, abs_neg, mul_neg, neg_mul, neg_neg, cos_neg] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem Larr.odd (self : Larr) (lam phi x y : ℝ) (h : Larr.forward self lam phi = .ok (x, y)) :
    Larr.forward self (-lam) (-phi) = .ok (-x, -y) := by
  unfold Larr.forward at *
  simp only [num_sqrt, num_cos, Except.ok.injEq, Prod.mk.injEq, mul_neg, neg_mul, cos_neg, neg_div] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem Lask.odd (self : Lask) (lam phi x y : ℝ) (h : Lask.forward self lam phi = .ok (x, y)) :
    Lask.forward self (-lam) (-phi) = .ok (-x, -y) := by
  unfold Lask.forward at *
  simp only [Except.ok.injEq, Prod.mk.injEq, mul_neg, neg_mul, neg_neg] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem Wag7.odd (self : Wag7) (lam phi x y : ℝ) (h : Wag7.forward self lam phi = .ok (x, y)) :
    Wag7.forward self (-lam) (-phi) = .ok (-x, -y) := by
  unfold Wag7.forward at *
  simp only [num_sin, num_asin, num_cos, num_sqrt, pure_ok, Except.ok.injEq, Prod.mk.injEq, mul_neg, neg_mul, sin_neg, cos_neg,
    neg_div, arcsin_neg] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- `denoy` and `larr` are symmetric about both axes. -/
theorem Denoy.even_lon (self : Denoy) (lam phi x y : ℝ) (h : Denoy.forward self lam phi = .ok (x, y)) :
    Denoy.forward self (-lam) phi = .ok (-x, y) := by
  unfold Denoy.forward at *
  simp only [num_abs, num_cos, Except.ok.injEq, Prod.mk.injEq, abs_neg, neg_mul] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- `wag7` is the Hammer projection of the sphere shrunk by `cos 25` in latitude and 3 in longitude: every point is within
the disc of an azimuthal equal-area map. -/
theorem Wag7.on_ellipse (self : Wag7) (lam phi x y : ℝ) (h : |lam| < π) (ok : Wag7.forward self lam phi = .ok (x, y)) :
    (x / 2.66723) ^ 2 + (y / 1.24104) ^ 2 ≤ 2 := by
  unfold Wag7.forward at ok
  simp only [num_sin, num_asin, num_cos, num_sqrt, lit1, lit3, litHalf, pure_ok] at ok
  cases ok
  set s := 0.90630778703664996 * sin phi with hs
  have hs1 : |s| < 1 := by
    rw [hs, abs_mul]; have := abs_sin_le_one phi; norm_num [abs_of_pos] at this ⊢; linarith
  have hs2 := abs_lt.mp hs1
  have hc0 := cos_arcsin_nonneg s
  have hc2 : cos (arcsin s) ^ 2 = 1 - s ^ 2 := by rw [cos_arcsin, sq_sqrt (by nlinarith)]
  have hl : 0 < cos (lam / 3) := by
    apply cos_pos_of_abs; rw [abs_div, show |(3 : ℝ)| = 3 by norm_num]; linarith [pi_pos]
  generalize cos (arcsin s) = c at *
  have hD : 0 < 1 / 2 * (1 + c * cos (lam / 3)) := by positivity
  have hd2 : √(1 / 2 * (1 + c * cos (lam / 3))) * √(1 / 2 * (1 + c * cos (lam / 3))) = 1 / 2 * (1 + c * cos (lam / 3)) := mul_self_sqrt hD.le
  have e : (2.66723 * c * sin (lam / 3) * (1 / √(1 / 2 * (1 + c * cos (lam / 3)))) / 2.66723) ^ 2 +
      (s * (1.24104 * (1 / √(1 / 2 * (1 + c * cos (lam / 3))))) / 1.24104) ^ 2 =
      ((c * sin (lam / 3)) ^ 2 + s ^ 2) / (√(1 / 2 * (1 + c * cos (lam / 3))) * √(1 / 2 * (1 + c * cos (lam / 3)))) := by
    have := (sqrt_pos.mpr hD).ne'
    field_simp
  rw [e, hd2, div_le_iff₀ hD]
  have h3 := sin_sq_add_cos_sq (lam / 3)
  have h4 : (c * sin (lam / 3)) ^ 2 + s ^ 2 = (1 - c * cos (lam / 3)) * (1 + c * cos (lam / 3)) := by
    linear_combination c ^ 2 * h3 + hc2
  rw [h4]
  have : 0 ≤ c * cos (lam / 3) := by positivity
  nlinarith

/-! ## `nell` -/

/-- The forward puts the auxiliary angle itself in `y`: the inverse gives the longitude back exactly, however far the
iteration went, and the latitude that solves `2 sin phi = y + sin y`. -/
theorem Nell.round_trip_lon (self : Nell) (lam phi x y : ℝ) (ok : Nell.forward self lam phi = .ok (x, y)) (hy : 1 + cos y ≠ 0)
    (h : |1 / 2 * (y + sin y)| ≤ 1) :
    ∃ phi', Nell.inverse self x y = .ok (lam, phi') ∧ 2 * sin phi' = y + sin y := by
  have h' := abs_le.mp h
  have hx : x = 1 / 2 * lam * (1 + cos y) := by
    unfold Nell.forward at ok
    simp only [num_sin, num_cos, lit1, litHalf] at ok
    generalize (forIn (Rs.rangeI 0 10) _ _ : Except Gen.engine.TransformError _) = m at ok
    match m with
    | .error e => cases ok
    | .ok r => cases ok; rfl
  refine ⟨arcsin (1 / 2 * (y + sin y)), ?_, by rw [sin_arcsin h'.1 h'.2]; ring⟩
  unfold Nell.inverse
  simp only [num_sin, num_cos, lit1, lit2, litHalf]
  rw [asin_or_ok (h.trans (by norm_num)), hx]
  simp only [ok_bind, pure_ok]
  congr 2; field_simp

/-- `nell` keeps areas exactly, seen from the inverse. -/
theorem Nell.area (self : Nell) (x y : ℝ) (hy : 1 + cos y ≠ 0) (h : |1 / 2 * (y + sin y)| < 1) :
    InvAreaScale (Nell.inverse self) x y 1 := by
  refine .of_arcsin (g := fun v => 2 / (1 + cos v)) (s := fun v => 1 / 2 * (v + sin v)) (fun u => ?_)
    ((hasDerivAt_const y (2 : ℝ)).div ((hasDerivAt_cos y).const_add 1) hy)
    (((hasDerivAt_id y).add (hasDerivAt_sin y)).const_mul _) h (by field_simp)
  have : ContinuousAt (fun v : ℝ => 1 / 2 * (v + sin v)) y := by fun_prop
  filter_upwards [eventually_abs_lt this h] with v hv
  unfold Nell.inverse
  simp only [num_sin, num_cos, lit1, lit2, litHalf]
  rw [asin_or_ok (hv.le.trans (by norm_num))]
  simp only [ok_bind, pure_ok]
  congr 2; ring

/-! ## `putp2` -/

/-- `putp2` keeps areas to the six digits of its constants. -/
theorem Putp2.area (self : Putp2) (x y : ℝ) (h : |y / 1.71848| < 1) (h0 : cos (arcsin (y / 1.71848)) ≠ 1 / 2)
    (h1 : |(arcsin (y / 1.71848) + sin (arcsin (y / 1.71848)) * (cos (arcsin (y / 1.71848)) - 1)) / 0.6141848493043784| < 1) :
    ∃ k, InvAreaScale (Putp2.inverse self) x y k ∧ |k - 1| ≤ 3e-7 := by
  refine ⟨2 / (1.89490 * 1.71848 * 0.6141848493043784), ?_, by norm_num [abs_le]⟩
  have h' := abs_lt.mp h
  have hc : 0 < cos (arcsin (y / 1.71848)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr h'.1, arcsin_lt_pi_div_two.mpr h'.2⟩
  have hdy : HasDerivAt (fun v : ℝ => v / 1.71848) (1 / 1.71848) y := (hasDerivAt_id y).div_const _
  have ht := (hasDerivAt_arcsin h'.1.ne' h'.2.ne).comp y hdy
  have hne : 1.89490 * (cos (arcsin (y / 1.71848)) - 1 / 2) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h0)
  refine .of_arcsin (g := fun v => 1 / (1.89490 * (cos (arcsin (v / 1.71848)) - 1 / 2)))
    (s := fun v => (arcsin (v / 1.71848) + sin (arcsin (v / 1.71848)) * (cos (arcsin (v / 1.71848)) - 1)) / 0.6141848493043784)
    (fun u => ?_) ((hasDerivAt_const y (1 : ℝ)).div ((ht.cos.sub_const _).const_mul _) hne)
    ((ht.add (ht.sin.mul (ht.cos.sub_const 1))).div_const _) h1 ?_
  · have c1 : ContinuousAt (fun v : ℝ => v / 1.71848) y := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => (arcsin (v / 1.71848) + sin (arcsin (v / 1.71848)) * (cos (arcsin (v / 1.71848)) - 1)) / 0.6141848493043784) y := by
      fun_prop
    filter_upwards [eventually_abs_lt c1 h, eventually_abs_lt c2 h1] with v h3 h4
    unfold Putp2.inverse
    simp only [num_sin, num_cos, lit1, litHalf]
    rw [asin_or_ok (h3.le.trans (by norm_num))]
    simp only [ok_bind]
    rw [asin_or_ok (h4.le.trans (by norm_num))]
    simp only [ok_bind, pure_ok]
    congr 2; ring
  · have e : √(1 - (y / 1.71848) ^ 2) = cos (arcsin (y / 1.71848)) := (cos_arcsin _).symm
    have e3 := sin_sq_add_cos_sq (arcsin (y / 1.71848))
    have h0 := sub_ne_zero.mpr h0
    simp only [Function.comp_apply, e]
    generalize cos (arcsin (y / 1.71848)) = c at *
    generalize sin (arcsin (y / 1.71848)) = s at *
    have e4 : (1 / c * (1 / 1.71848) + (c * (1 / c * (1 / 1.71848)) * (c - 1) + s * (-s * (1 / c * (1 / 1.71848))))) / 0.6141848493043784 =
        2 * (c - 1 / 2) / (1.71848 * 0.6141848493043784) := by
      field_simp
      linear_combination -e3
    rw [e4]
    generalize c - 1 / 2 = d at h0 ⊢
    field_simp

end ProjModel.Gen.projections.misc
