import ProjProofs.LemmasC
import ProjProofs.Core.Frame
import ProjModel.Gen.projections.affine.s02

/-! # `affine`, `geogoffset`, `vertoffset` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.affine

open LotC

noncomputable def Coeffs.matrix (c : Coeffs ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c.s11, c.s12, c.s13; c.s21, c.s22, c.s23; c.s31, c.s32, c.s33]

/-- `inverse_coeffs` refuses the singular matrices and the zero time scale, and nothing else; its answer is the
inverse matrix. -/
theorem inverse_coeffs_spec (c : Coeffs ℝ) :
    (inverse_coeffs c = none ↔ c.matrix.det = 0 ∨ c.tscale = 0) ∧
      ∀ r, inverse_coeffs c = some r → r.matrix * c.matrix = 1 ∧ c.matrix * r.matrix = 1 ∧ r.tscale * c.tscale = 1 := by
  have hdet : c.matrix.det = c.s11 * (c.s22 * c.s33 - c.s23 * c.s32) + c.s12 * -(c.s21 * c.s33 - c.s23 * c.s31) +
      c.s13 * (c.s21 * c.s32 - c.s22 * c.s31) := by
    simp [Coeffs.matrix, Matrix.det_fin_three]; ring
  constructor
  · simp only [inverse_coeffs, num_isFinite, not_true_eq_false, or_false, id_run, id_pure, num_eq, num_ofScientific, zero_lit, num_add, num_sub, num_mul, num_neg, hdet]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by simp) h
  · intro r hr
    simp only [inverse_coeffs, num_isFinite, not_true_eq_false, or_false, id_run, id_pure, num_eq, num_ofScientific, zero_lit, one_lit, num_add, num_sub, num_mul, num_neg, num_div] at hr
    split_ifs at hr with h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    cases hr
    have h3 : c.matrix.det ≠ 0 := by rw [hdet]; exact h1
    have key : ∀ a : Coeffs ℝ, a.matrix * c.matrix = 1 → a.matrix * c.matrix = 1 ∧ c.matrix * a.matrix = 1 :=
      fun a ha => ⟨ha, mul_eq_one_comm.mp ha⟩
    generalize hD : c.s11 * (c.s22 * c.s33 - c.s23 * c.s32) + c.s12 * -(c.s21 * c.s33 - c.s23 * c.s31) +
      c.s13 * (c.s21 * c.s32 - c.s22 * c.s31) = D at h1 ⊢
    refine ⟨(key _ ?_).1, (key _ ?_).2, by simp only; field_simp⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Coeffs.matrix, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;>
        first
          | ring1
          | linear_combination hD

/-- `affine`: where the code has an inverse, it gives the point back, time included. -/
theorem Affine.round_trip (self : Affine ℝ) (hr : self.reverse = inverse_coeffs self.forward) (ha : self.angular = false)
    (hd : self.forward.matrix.det ≠ 0) (ht : self.forward.tscale ≠ 0) (c q : Gen.engine.Coord ℝ)
    (ok : self.forward' c = .ok q) : self.inverse q = .ok c := by
  obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.mp
    (mt (inverse_coeffs_spec self.forward).1.mp (by push Not; exact ⟨hd, ht⟩))
  obtain ⟨h1, -, h2⟩ := (inverse_coeffs_spec self.forward).2 r hr'
  have e (i j : Fin 3) := congrFun (congrFun h1 i) j
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp [Coeffs.matrix, Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  obtain ⟨x, y, z, t⟩ := c
  simp only [forward', ha, Bool.false_eq_true, if_false, forward_raw, apply_forward, num_add, num_mul] at ok
  cases ok
  simp only [inverse, ha, Bool.false_eq_true, if_false, inverse_raw, hr, hr', apply_reverse, num_add, num_sub, num_mul]
  show Except.ok _ = _
  congr 2
  · linear_combination x * e00 + y * e01 + z * e02
  · linear_combination x * e10 + y * e11 + z * e12
  · linear_combination x * e20 + y * e21 + z * e22
  · linear_combination t * h2

/-- Without an inverse matrix the inverse is an error, never a wrong point. -/
theorem Affine.no_inverse (self : Affine ℝ) (hr : self.reverse = none) (c : Gen.engine.Coord ℝ) :
    self.inverse_raw c = .error .NoInverse := by
  simp only [inverse_raw, hr]; rfl

/-- `vertoffset` gives latitude, height and time back, and the longitude up to whole turns, for any central meridian, prime meridian, vertical
unit and `+lon_wrap`, with `+over` or not, but for the meridian opposite to `+lon_0` when there is a wrap: the slope in longitude has a step
there. The longitude is the same one without `+over`, and with it when it was in the turn of the wrap. PROJ 9.9.1 loses the height by the slope
over a whole turn as soon as the wrap moves the longitude. -/
theorem VertOffset.round_trip (self : VertOffset ℝ) (c q : Gen.engine.Coord ℝ) (hr : self.frame.prepare = .Run) (hg : self.frame.geoc = false)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1)
    (hw : self.frame.lon_wrap = none ∨ |angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0)| < Real.pi - 1.0e-12)
    (h1 : |c.x| < Real.pi - 1.0e-12) (h2 : |c.y| ≤ Real.pi / 2) (ok : self.forward c = .ok q) :
    ∃ k : ℤ, self.inverse q = .ok { c with x := c.x + 2 * Real.pi * k } ∧
      (self.frame.over = false ∨ (∀ w, self.frame.lon_wrap = some w → |c.x - self.frame.from_greenwich - w| < Real.pi) → k = 0) := by
  obtain ⟨x, y, z, t⟩ := c
  simp only at h1 h2 hw
  have hp := Gen.engine.prepare_forward_ok self.frame x y hr hg (by norm_num at h1 ⊢; linarith) h2
  have hf := Gen.engine.finish_prepare self.frame x y _ _ hr hg h1 h2 hp
  obtain ⟨lam, hl⟩ : ∃ l, l = (if self.frame.over = true then x - self.frame.from_greenwich - self.frame.lam0
    else angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0)) := ⟨_, rfl⟩
  rw [← hl] at hp hf
  simp only [forward, hp, bind, Except.bind, pure, Except.pure] at ok
  cases ok
  obtain ⟨m, hm, m0⟩ : ∃ m : ℤ, engine.wrap_longitude self.frame.lon_wrap (lam + self.frame.lam0) = lam + self.frame.lam0 + 2 * Real.pi * m ∧
      ((∀ w, self.frame.lon_wrap = some w → |lam + self.frame.lam0 - w| < Real.pi) → m = 0) := by
    cases hc : self.frame.lon_wrap with
    | none => exact ⟨0, by simp [engine.wrap_longitude], fun _ => rfl⟩
    | some w =>
      by_cases h : |lam + self.frame.lam0 - w| < Real.pi
      · refine ⟨0, ?_, fun _ => rfl⟩
        have e : engine.wrap_longitude (some w) (lam + self.frame.lam0) = w + angle.adjlon (lam + self.frame.lam0 - w) := by
          simp [engine.wrap_longitude]
        rw [e, angle.adjlon_of_lt _ h]; push_cast; ring
      · obtain ⟨k, hk⟩ := (Gen.engine.wrap_longitude_spec w (lam + self.frame.lam0)).1
        exact ⟨-k, by rw [hk]; push_cast; ring, fun h' => absurd (h' w rfl) h⟩
  obtain ⟨i, back, same, i0, i1⟩ : ∃ i : ℤ, (if ¬ self.frame.over = true then angle.adjlon (lam + 2 * Real.pi * m) else lam + 2 * Real.pi * m) =
      lam + 2 * Real.pi * i ∧ self.offset y (lam + 2 * Real.pi * i) = self.offset y lam ∧ (self.frame.over = false → i = 0) ∧
      (self.frame.over = true → i = m) := by
    obtain ⟨j, hj⟩ := angle.adjlon_congr (x - self.frame.from_greenwich - self.frame.lam0)
    rcases hw with hw | hw
    · have : m = 0 := m0 (by simp [hw])
      subst this
      refine ⟨0, ?_, by simp, fun _ => rfl, fun _ => rfl⟩
      cases ho : self.frame.over
      · simp only [ho, Bool.false_eq_true, if_false] at hl
        simp only [Bool.false_eq_true, not_false_eq_true, if_true, Int.cast_zero, mul_zero, add_zero]
        rw [hl, angle.adjlon_idem]
      · simp
    · obtain ⟨r, hr'⟩ : ∃ r, r = angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0) := ⟨_, rfl⟩
      rw [← hr'] at hw hj
      cases ho : self.frame.over
      · simp only [ho, Bool.false_eq_true, if_false] at hl
        rw [← hr'] at hl
        refine ⟨0, ?_, by simp, fun _ => rfl, by simp⟩
        simp only [Bool.false_eq_true, not_false_eq_true, if_true, Int.cast_zero, mul_zero, add_zero]
        rw [hl, angle.adjlon_add_turns r m hw]
      · simp only [ho, if_true] at hl
        refine ⟨m, by simp, ?_, by simp, fun _ => rfl⟩
        have e0 : angle.adjlon lam = r := by
          rw [show lam = r + 2 * Real.pi * (j : ℝ) by rw [hl, hj]; ring, angle.adjlon_add_turns r j hw]
        have e1 : angle.adjlon (lam + 2 * Real.pi * m) = r := by
          rw [show lam + 2 * Real.pi * m = r + 2 * Real.pi * ((j + m : ℤ) : ℝ) by rw [hl, hj]; push_cast; ring,
            angle.adjlon_add_turns r _ hw]
        unfold offset
        by_cases hs : self.frame.lon_wrap.isSome = true
        · simp only [hs, true_or, if_true, e0, e1]
        · have hn : self.frame.lon_wrap = none := by simpa using hs
          rw [m0 (by simp [hn])]; simp
  have hz : self.frame.vto_meter * (self.frame.vfr_meter * (z + self.offset y lam + self.frame.z0)) - self.frame.z0 = z + self.offset y lam := by
    rw [← mul_assoc, hv, one_mul, add_sub_cancel_right]
  have fin : finish_angular self.frame (lam + 2 * Real.pi * i) y = (x + 2 * Real.pi * i, y) := by
    cases ho : self.frame.over
    · rw [i0 ho]
      have hf' : finish_angular self.frame lam y = (x, y) := hf
      simpa using hf'
    · simp only [ho, if_true] at hl
      unfold finish_angular
      simp only [ho, hg, not_true_eq_false, if_false, Bool.false_eq_true, id_run, id_pure, num_add, hl, Prod.mk.injEq, and_true]
      ring
  refine ⟨i, ?_, ?_⟩
  · unfold VertOffset.inverse
    simp only [id_run, id_pure, bind, Except.bind, pure, Except.pure, num_add, num_sub, num_mul, hm] at back ⊢
    rw [show lam + self.frame.lam0 + 2 * Real.pi * m - self.frame.lam0 = lam + 2 * Real.pi * m by ring]
    split_ifs at back ⊢ <;> simp only [back, hz, same, add_sub_cancel_right, fin]
  · rintro (ho | h)
    · exact i0 ho
    · cases ho : self.frame.over
      · exact i0 ho
      · simp only [ho, if_true] at hl
        rw [i1 ho]
        refine m0 fun w hw => ?_
        have := h w hw
        rwa [hl, sub_add_cancel]

private theorem one_name_far (l : ℝ) (h : 1.0e-12 - Real.pi ≤ l) : one_name l = l := by
  unfold one_name; exact if_neg (not_lt.mpr h)

private theorem one_name_zero : one_name (0 : ℝ) = 0 := one_name_far 0 (by have := Real.pi_gt_three; norm_num; linarith)

/-- The surface of `vertoffset` is the plane offset at the origin, and turns around it. -/
theorem VertOffset.offset_origin (self : VertOffset ℝ) : self.offset self.frame.phi0 0 = self.zoff := by
  have z : angle.adjlon (0 : ℝ) = 0 := angle.adjlon_of_lt 0 (by rw [abs_zero]; exact Real.pi_pos)
  simp [offset, z, one_name_zero]

end ProjModel.Gen.projections.affine
