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

/-- `vertoffset` gives the point back, for any central meridian, prime meridian, vertical unit and `+lon_wrap`, but for the meridian
opposite to `+lon_0` when there is a wrap: the slope in longitude has a step there. PROJ 9.9.1 loses the height by the slope over a whole
turn as soon as the wrap moves the longitude. -/
theorem VertOffset.round_trip (self : VertOffset ℝ) (c q : Gen.engine.Coord ℝ) (hr : self.frame.prepare = .Run) (hg : self.frame.geoc = false)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1)
    (hw : self.frame.lon_wrap = none ∨ self.frame.over = false ∧
      |angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0)| < Real.pi - 1.0e-12)
    (h1 : |c.x| < Real.pi - 1.0e-12) (h2 : |c.y| ≤ Real.pi / 2) (ok : self.forward c = .ok q) : self.inverse q = .ok c := by
  obtain ⟨x, y, z, t⟩ := c
  simp only at h1 h2 hw
  have hp := Gen.engine.prepare_forward_ok self.frame x y hr hg (by norm_num at h1 ⊢; linarith) h2
  have hf := Gen.engine.finish_prepare self.frame x y _ _ hr hg h1 h2 hp
  obtain ⟨lam, hl⟩ : ∃ l, l = (if self.frame.over = true then x - self.frame.from_greenwich - self.frame.lam0
    else angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0)) := ⟨_, rfl⟩
  rw [← hl] at hp hf
  simp only [forward, hp, bind, Except.bind, pure, Except.pure] at ok
  cases ok
  have back : (if ¬ self.frame.over = true then
      angle.adjlon (Gen.engine.wrap_longitude self.frame.lon_wrap (lam + self.frame.lam0) - self.frame.lam0)
      else Gen.engine.wrap_longitude self.frame.lon_wrap (lam + self.frame.lam0) - self.frame.lam0) = lam := by
    rcases hw with hw | ⟨ho, hw⟩
    · have w (l : ℝ) : engine.wrap_longitude self.frame.lon_wrap l = l := by rw [hw]; rfl
      rw [w, add_sub_cancel_right]
      cases ho : self.frame.over
      · simp only [ho, Bool.false_eq_true, if_false] at hl
        simp only [Bool.false_eq_true, not_false_eq_true, if_true]
        rw [hl, angle.adjlon_idem]
      · simp
    · simp only [ho, Bool.false_eq_true, if_false] at hl
      rw [← hl] at hw
      simp only [ho, Bool.false_eq_true, not_false_eq_true, if_true]
      cases hc : self.frame.lon_wrap with
      | none =>
        have w (l : ℝ) : engine.wrap_longitude none l = l := rfl
        rw [w, add_sub_cancel_right, hl, angle.adjlon_idem]
      | some center =>
        obtain ⟨k, hk⟩ := (Gen.engine.wrap_longitude_spec center (lam + self.frame.lam0)).1
        rw [hk, show lam + self.frame.lam0 - 2 * Real.pi * k - self.frame.lam0 = lam + 2 * Real.pi * ((-k : ℤ) : ℝ) by push_cast; ring,
          angle.adjlon_add_turns lam _ hw]
  unfold VertOffset.inverse
  simp only [id_run, id_pure, bind, Except.bind, pure, Except.pure, num_add, num_sub, num_mul] at back ⊢
  have hz : self.frame.vto_meter * (self.frame.vfr_meter * (z + self.offset y lam + self.frame.z0)) - self.frame.z0 = z + self.offset y lam := by
    rw [← mul_assoc, hv, one_mul, add_sub_cancel_right]
  have hf' : finish_angular self.frame lam y = (x, y) := hf
  split_ifs at back ⊢ <;> simp only [back, hz, add_sub_cancel_right, hf']

/-- The surface of `vertoffset` is the plane offset at the origin, and turns around it. -/
theorem VertOffset.offset_origin (self : VertOffset ℝ) : self.offset self.frame.phi0 0 = self.zoff := by
  simp [offset]

end ProjModel.Gen.projections.affine
