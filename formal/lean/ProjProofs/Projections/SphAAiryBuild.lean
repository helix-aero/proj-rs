import ProjProofs.LemmasA
import ProjModel.Gen.projections.airy.s02

/-! # `airy`: the aspect and the constants `build` chooses -/

namespace ProjModel.Gen.projections.airy

open Real ProjModel.LotA

/-- `cb` of the source, from `beta = (π/2 - lat_b) / 2`. -/
noncomputable def cbOf (beta : ℝ) : ℝ :=
  if |beta| < 1.0e-10 then -(1 / 2) else (1 / tan beta) * (1 / tan beta) * log (cos beta)

/-- The aspect follows from `lat_0` with tolerance `1e-10`: polar (south for a negative latitude), equatorial or oblique,
with the sine and cosine of `lat_0` in the oblique one. `cb` is the one of `lat_b`. -/
theorem build_ok (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build (α := ℝ) "airy" params frame = .ok (some st)) :
    ∃ (self : Airy ℝ) (latb : Option ℝ), st = Gen.engine.classic_step frame self.toKernel ∧
      Gen.engine.Params.radians (α := ℝ) params "lat_b" = .ok latb ∧
      self.cb = cbOf (1 / 2 * (π / 2 - latb.getD 0)) ∧
      ((|(|frame.phi0| - π / 2)| < 1e-10 ∧ frame.phi0 < 0 ∧ self.mode = .South ∧ self.p_halfpi = -(π / 2)) ∨
       (|(|frame.phi0| - π / 2)| < 1e-10 ∧ 0 ≤ frame.phi0 ∧ self.mode = .North ∧ self.p_halfpi = π / 2) ∨
       (1e-10 ≤ |(|frame.phi0| - π / 2)| ∧ |frame.phi0| < 1e-10 ∧ self.mode = .Equator) ∨
       (1e-10 ≤ |(|frame.phi0| - π / 2)| ∧ 1e-10 ≤ |frame.phi0| ∧ self.mode = .Oblique ∧
          self.sinph0 = sin frame.phi0 ∧ self.cosph0 = cos frame.phi0)) := by
  unfold build at h
  rw [ite_eq_right (by simp)] at h
  simp only [pure_ok, ok_bind] at h
  match e1 : Gen.engine.Params.switch (α := ℝ) params "no_cut" with
  | .error e => rw [e1] at h; cases h
  | .ok nc =>
  rw [e1] at h
  simp only [ok_bind] at h
  match e2 : Gen.engine.Params.radians (α := ℝ) params "lat_b" with
  | .error e => rw [e2] at h; cases h
  | .ok o2 =>
  rw [e2] at h
  simp only [ok_bind, EPS, lit0, lit1, litHalf, fracPi2_real, num_abs, num_tan, num_ln, num_cos, num_sin] at h
  injection h with h
  injection h with h
  refine ⟨_, o2, h.symm, rfl, ?_, ?_⟩
  · unfold cbOf; rfl
  by_cases a : |(|frame.phi0| - π / 2)| < 1.0e-10
  · have a' : |(|frame.phi0| - π / 2)| < 1e-10 := by norm_num at a ⊢; exact a
    by_cases b : frame.phi0 < 0
    · exact Or.inl ⟨a', b, by simp only [ite_eq_left a, ite_eq_left b], by simp only [ite_eq_left a, ite_eq_left b]⟩
    · exact Or.inr (Or.inl ⟨a', not_lt.mp b, by simp only [ite_eq_left a, ite_eq_right b],
        by simp only [ite_eq_left a, ite_eq_right b]⟩)
  · have a' : 1e-10 ≤ |(|frame.phi0| - π / 2)| := by norm_num at a ⊢; exact a
    by_cases b : |frame.phi0| < 1.0e-10
    · have b' : |frame.phi0| < 1e-10 := by norm_num at b ⊢; exact b
      exact Or.inr (Or.inr (Or.inl ⟨a', b', by simp only [ite_eq_right a, ite_eq_left b]⟩))
    · have b' : 1e-10 ≤ |frame.phi0| := by norm_num at b ⊢; exact b
      refine Or.inr (Or.inr (Or.inr ⟨a', b', ?_, ?_, ?_⟩)) <;> simp only [ite_eq_right a, ite_eq_right b]

end ProjModel.Gen.projections.airy
