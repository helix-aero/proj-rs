import ProjProofs.Projections.Gnom
import ProjProofs.Projections.Ortho
import ProjModel.Gen.projections.gnom.s02
import ProjModel.Gen.projections.ortho.s02
import ProjModel.Gen.projections.cass.s02

/-! # What the `build` of `gnom`, `ortho` and `cass` stores, as their round trips assume it -/

namespace ProjModel.Gen.projections

open Real LemmasB

/-- An origin that is not within `eps` of a pole is strictly between them. -/
theorem lt_of_not_pole {phi : ℝ} (hp : |phi| ≤ π / 2) (h : ¬ |(|phi|) - π / 2| ≤ 0) : |phi| < π / 2 :=
  lt_of_le_of_ne hp fun e => h (by rw [e, sub_self, abs_zero])

/-- `+proj=gnom` on the sphere: the kernel built satisfies `Gnom.Built`, the hypothesis of `Gnom.round_trip`. -/
theorem gnom.build_built (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es = 0)
    (hp : |frame.phi0| ≤ π / 2) :
    ∃ o : gnom.Gnom ℝ, gnom.build "gnom" params frame =
        .ok (some (Gen.engine.classic_step frame (gnom.Gnom.toKernel o))) ∧ o.Built ∧ o.phi0 = frame.phi0 := by
  unfold gnom.build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es']
  num_goal
  simp only [hes, show (0.0 : ℝ) = 0 by norm_num, ite_true, gnom.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num,
    fracPi2_real]
  refine ⟨_, rfl, ⟨rfl, ?_⟩, rfl⟩
  dsimp only
  intro h
  split at h
  · split at h <;> cases h
  · rename_i hpole
    split at h
    · cases h
    · refine ⟨lt_of_not_pole hp fun c => hpole (lt_of_le_of_lt c (by norm_num)), rfl, rfl⟩

/-- `+proj=ortho`: the kernel built satisfies `Ortho.Built` (given a nonzero `k_0`), with the ellipsoidal flag set
exactly when `es > 0`. -/
theorem ortho.build_built (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (a : Option ℝ)
    (ha : Gen.engine.Params.radians params "alpha" = .ok a) (hk : frame.k0 ≠ 0) (hp : |frame.phi0| ≤ π / 2) :
    ∃ o : ortho.Ortho ℝ, ortho.build params frame =
        .ok (Gen.engine.classic_step frame (ortho.Ortho.toKernel o)) ∧ o.Built ∧ o.phi0 = frame.phi0 ∧
      o.k0 = frame.k0 ∧ (o.ellips = false ↔ frame.earth.es ≤ 0) := by
  unfold ortho.build
  simp only [ha, bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, ⟨hk, ?_, ?_⟩, rfl, rfl, ?_⟩
  · exact sin_sq_add_cos_sq _
  · dsimp only
    intro h
    num_at h
    simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real] at h
    split at h
    · split at h <;> cases h
    · rename_i hpole
      refine ⟨lt_of_not_pole hp fun c => hpole (c.trans (by norm_num)), rfl, rfl⟩
  · show decide (0.0 < frame.earth.es) = false ↔ frame.earth.es ≤ 0
    rw [show (0.0 : ℝ) = 0 by norm_num, decide_eq_false_iff_not, not_lt]

/-- `+proj=cass`: on the sphere no meridian series is stored, the case of `Cass.sphere_round_trip`; on the ellipsoid
the series is that of the third flattening and `m0` its value at the latitude of origin. -/
theorem cass.build_stores (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) :
    ∃ o : cass.Cass ℝ, cass.build "cass" params frame =
        .ok (some (Gen.engine.classic_step frame (cass.Cass.toKernel o))) ∧ o.phi0 = frame.phi0 ∧
      o.es = frame.earth.es ∧ (frame.earth.es = 0 → o.meridian = none ∧ o.m0 = 0) ∧
      (frame.earth.es ≠ 0 → o.meridian = some (Gen.projmath.Meridian.new frame.earth.n') ∧
        o.m0 = Gen.projmath.Meridian.forward (Gen.projmath.Meridian.new frame.earth.n') frame.phi0) := by
  unfold cass.build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es']
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · intro h
    have z : Num.eq frame.earth.es' (0.0 : ℝ) := by
      rw [num_eq]; show frame.earth.es = 0.0; rw [h]; norm_num
    dsimp only
    erw [if_pos z]
    exact ⟨rfl, show (0.0 : ℝ) = 0 by norm_num⟩
  · intro h
    have z : ¬ Num.eq frame.earth.es' (0.0 : ℝ) := by
      rw [num_eq]; show ¬ frame.earth.es = 0.0
      rw [show (0.0 : ℝ) = 0 by norm_num]; exact h
    dsimp only
    erw [if_neg z]
    exact ⟨rfl, rfl⟩

end ProjModel.Gen.projections
