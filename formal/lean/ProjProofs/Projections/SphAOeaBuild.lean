import ProjProofs.LemmasA
import ProjModel.Gen.projections.oea.s02

/-! # `oea`: `build` establishes the hypotheses of the round trip -/

namespace ProjModel.Gen.projections.oea

open Real ProjModel.LotA

/-- What a built `oea` holds: positive `m`, `n` and the constants `Oea.round_trip` assumes. -/
theorem build_ok (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build (α := ℝ) "oea" params frame = .ok (some st)) :
    ∃ self : Oea ℝ, st = Gen.engine.classic_step frame self.toKernel ∧ 0 < self.m ∧ 0 < self.n ∧
      self.sp0 ^ 2 + self.cp0 ^ 2 = 1 ∧ self.rm = 1 / self.m ∧ self.rn = 1 / self.n ∧ self.two_r_m = 2 * self.rm ∧
      self.two_r_n = 2 * self.rn ∧ self.hm = 1 / 2 * self.m ∧ self.hn = 1 / 2 * self.n := by
  unfold build at h
  rw [ite_eq_right (by simp)] at h
  simp only [pure_ok, ok_bind] at h
  match e1 : Gen.engine.Params.number (α := ℝ) params "n" with
  | .error e => rw [e1] at h; cases h
  | .ok o1 =>
  rw [e1] at h
  simp only [ok_bind, lit0, lit1, lit2, litHalf, num_cos, num_sin] at h
  split at h
  · cases h
  rename_i hn
  match e2 : Gen.engine.Params.number (α := ℝ) params "m" with
  | .error e => rw [e2] at h; cases h
  | .ok o2 =>
  rw [e2] at h
  simp only [ok_bind] at h
  split at h
  · cases h
  rename_i hm
  match e3 : Gen.engine.Params.radians (α := ℝ) params "theta" with
  | .error e => rw [e3] at h; cases h
  | .ok o3 =>
  rw [e3] at h
  simp only [ok_bind, pure_ok] at h
  injection h with h
  injection h with h
  exact ⟨_, h.symm, not_le.mp hm, not_le.mp hn, sin_sq_add_cos_sq _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A shape parameter `n ≤ 0` (the default is 0) is refused before anything else is read. -/
theorem build_refuses_n (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (o : Option ℝ)
    (e : Gen.engine.Params.number (α := ℝ) params "n" = .ok o) (h : o.getD 0 ≤ 0) :
    build (α := ℝ) "oea" params frame = .error (.IllegalValue "n") := by
  unfold build
  rw [ite_eq_right (by simp)]
  simp only [pure_ok, ok_bind]
  rw [e]
  simp only [ok_bind, lit0]
  rw [ite_eq_left h]; rfl

/-- So is `m ≤ 0` once `n` is accepted. -/
theorem build_refuses_m (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (o1 o2 : Option ℝ)
    (e1 : Gen.engine.Params.number (α := ℝ) params "n" = .ok o1) (h1 : 0 < o1.getD 0)
    (e2 : Gen.engine.Params.number (α := ℝ) params "m" = .ok o2) (h2 : o2.getD 0 ≤ 0) :
    build (α := ℝ) "oea" params frame = .error (.IllegalValue "m") := by
  unfold build
  rw [ite_eq_right (by simp)]
  simp only [pure_ok, ok_bind]
  rw [e1]
  simp only [ok_bind, lit0]
  rw [ite_eq_right (not_le.mpr h1)]
  try simp only [ok_bind, pure_ok]
  rw [e2]
  simp only [ok_bind]
  rw [ite_eq_left h2]; rfl

end ProjModel.Gen.projections.oea
