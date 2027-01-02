import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere_ops.s02

/-! # `bertin1953` and `eqearth`: the longitude wrap and what `build` stores -/

namespace ProjModel.Gen.projections.sphere_ops

open Real ProjModel.LotA

/-- A longitude inside `π + 1e-12` is left alone, so Bertin keeps a small overshoot past `π`. -/
theorem adjlon_proj_keeps (l : ℝ) (h : |l| < π + 1e-12) : adjlon_proj l = l := by
  have h' : |l| < π + 1.0e-12 := by norm_num at h ⊢; exact h
  unfold adjlon_proj
  simp only [num_abs, num_pi]
  rw [ite_eq_left h']; rfl

/-- Any longitude comes back moved by a whole number of turns of the literal `M_TWOPI`, and inside `π + 1e-12`
or inside `[-π, M_TWOPI - π)`. -/
theorem adjlon_proj_spec (l : ℝ) :
    (∃ k : ℤ, adjlon_proj l = l - 6.28318530717958647693 * k) ∧
      (|adjlon_proj l| < π + 1e-12 ∨ (-π ≤ adjlon_proj l ∧ adjlon_proj l < 6.28318530717958647693 - π)) := by
  by_cases h : |l| < π + 1e-12
  · rw [adjlon_proj_keeps l h]; exact ⟨⟨0, by simp⟩, Or.inl h⟩
  have h' : ¬ |l| < π + 1.0e-12 := by norm_num at h ⊢; exact h
  set T : ℝ := 6.28318530717958647693 with hT
  have T0 : 0 < T := by rw [hT]; norm_num
  have e : adjlon_proj l = l + π - T * ⌊(l + π) / T⌋ - π := by
    unfold adjlon_proj M_TWOPI
    simp only [num_abs, num_pi]
    rw [ite_eq_right h']; rfl
  have f1 := Int.floor_le ((l + π) / T)
  have f2 := Int.lt_floor_add_one ((l + π) / T)
  rw [le_div_iff₀ T0] at f1
  rw [div_lt_iff₀ T0] at f2
  refine ⟨⟨⌊(l + π) / T⌋, by rw [e]; ring⟩, Or.inr ⟨?_, ?_⟩⟩ <;> rw [e] <;> nlinarith

/-- On an ellipsoid the radius is the authalic one: `rqda² = qp / 2`, with `qp` the value stored for the latitudes. -/
theorem eqearth_kernel_ellipsoid (frame : Gen.engine.Frame ℝ) (h : frame.earth.es ≠ 0)
    (hq : 0 ≤ Gen.projmath.authalic_q (α := ℝ) 1 frame.earth.e (Gen.ellipsoid.Ellipsoid.one_es frame.earth)) :
    ∃ qp n e es one_es, (eqearth_kernel frame).authalic = .Ellipsoid qp n e es one_es ∧
      (eqearth_kernel frame).rqda ^ 2 = qp / 2 ∧ es = frame.earth.es := by
  have h' : ¬ Gen.ellipsoid.Ellipsoid.es' frame.earth = 0 := h
  have h'' : Gen.ellipsoid.Ellipsoid.e' frame.earth = frame.earth.e := rfl
  unfold eqearth_kernel
  simp only [h', h'', lit0, lit1, litHalf, num_eq, ite_false, num_sqrt]
  refine ⟨_, _, _, _, _, rfl, ?_, rfl⟩
  change √(1 / 2 * _) ^ 2 = _
  rw [sq_sqrt (by positivity)]; ring

/-- `bertin1953` is built for any positive semi-major axis: the flattening is dropped, both origins are replaced
(`lam0 = 0`, `phi0 = -42°`) and the stored rotation is a rotation. -/
theorem bertin_step_ok (frame : Gen.engine.Frame ℝ) (ha : 0 < frame.earth.a) :
    ∃ (earth : Gen.ellipsoid.Ellipsoid ℝ) (self : Bertin1953 ℝ), earth.es = 0 ∧ earth.a = frame.earth.a ∧
      bertin_step (α := ℝ) frame = .ok (Gen.engine.classic_step
        { frame with lam0 := 0, phi0 := -(42 * π / 180), earth := earth, factor_es := 0 } self.toKernel) ∧
      self.cos_delta_phi ^ 2 + self.sin_delta_phi ^ 2 = 1 ∧
      self.cos_delta_gamma ^ 2 + self.sin_delta_gamma ^ 2 = 1 := by
  have ha' : Gen.ellipsoid.Ellipsoid.a' frame.earth = frame.earth.a := rfl
  have hp : (DELTA_PHI : ℝ) = -(42 * π / 180) := by
    unfold DELTA_PHI; simp only [num_pi]; change (-42.0 * π) / 180.0 = _; norm_num; ring
  have he : ∃ earth : Gen.ellipsoid.Ellipsoid ℝ, Gen.ellipsoid.Ellipsoid.try_from_a_es frame.earth.a (0 : ℝ) = .ok earth ∧
      earth.es = 0 ∧ earth.a = frame.earth.a := by
    unfold Gen.ellipsoid.Ellipsoid.try_from_a_es
    simp [lit0, lit1, not_le.mpr ha]
  obtain ⟨earth, e, e1, e2⟩ := he
  refine ⟨earth, ⟨cos (DELTA_PHI : ℝ), sin (DELTA_PHI : ℝ), 1.0, 0.0⟩, e1, e2, ?_, ?_, ?_⟩
  rotate_left
  · exact (cos_sq_add_sin_sq (DELTA_PHI : ℝ))
  · show (1.0 : ℝ) ^ 2 + (0.0 : ℝ) ^ 2 = 1
    norm_num
  unfold bertin_step
  simp only [ha', lit0, e, mapError_ok, ok_bind, pure_ok, hp]
  rfl

end ProjModel.Gen.projections.sphere_ops
