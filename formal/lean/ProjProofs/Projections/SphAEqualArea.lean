import ProjProofs.Projections.Sphere2
import ProjProofs.Projections.GenericInverse
import ProjModel.Gen.projections.sphere2.s02

/-! # `moll`, `wag4`, `kav5`, `qua_aut`, `mbt_s`, `fouc`: the constants of the constructors give scale 1 in area -/

namespace ProjModel.Gen.projections.sphere2

open Real ProjModel.LotA

/-- The structure `moll_from_p` builds: `c_x c_y c_p = 4`, the constants are positive and, for `p ≥ 1/2`,
`c_p ≥ 1`, which the round trip assumes. -/
theorem moll_from_p_constants (frame : Gen.engine.Frame ℝ) (p : ℝ) (h0 : 0 < p) (h1 : p ≤ π / 2) :
    ∃ self : Moll ℝ, moll_from_p frame p = step frame self.toKernel ∧ 0 < self.c_x ∧ 0 < self.c_y ∧
      self.c_p = 2 * p + sin (2 * p) ∧ (1 / 2 ≤ p → 1 ≤ self.c_p) ∧ self.c_x * self.c_y * self.c_p = 4 := by
  have hp := pi_pos
  have sp : 0 < sin p := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have s2 : 0 ≤ sin (p + p) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have cp : 0 < p + p + sin (p + p) := by linarith
  have e2 : p + p = 2 * p := by ring
  refine ⟨_, rfl, ?_⟩
  simp only [lit2, num_sin, num_sqrt, num_pi]
  set r := √(2 * π * sin p / (p + p + sin (p + p))) with hr
  have rp : 0 < r := by rw [hr]; apply sqrt_pos.mpr; positivity
  have rr : r ^ 2 = 2 * π * sin p / (p + p + sin (p + p)) := by rw [hr]; exact sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 < 2 * r / π; positivity
  · show 0 < r / sin p; positivity
  · show p + p + sin (p + p) = _; rw [e2]
  · intro h
    show 1 ≤ p + p + sin (p + p)
    linarith
  · show 2 * r / π * (r / sin p) * (p + p + sin (p + p)) = 4
    have : 2 * r / π * (r / sin p) * (p + p + sin (p + p)) = 2 * r ^ 2 * (p + p + sin (p + p)) / (π * sin p) := by
      field_simp
    have ne : p + p + sin (p + p) ≠ 0 := cp.ne'
    rw [this, rr]
    generalize p + p + sin (p + p) = D at ne ⊢
    field_simp
    ring

/-- So every projection of `moll_from_p` (`moll`, `wag4`) preserves areas: the area scale of its inverse is 1. -/
theorem moll_from_p_equal_area (frame : Gen.engine.Frame ℝ) (p : ℝ) (h0 : 0 < p) (h1 : p ≤ π / 2) :
    ∃ self : Moll ℝ, moll_from_p frame p = step frame self.toKernel ∧ ∀ x y : ℝ, |y / self.c_y| < 1 →
      |x / (self.c_x * cos (arcsin (y / self.c_y)))| < π →
      |(arcsin (y / self.c_y) + arcsin (y / self.c_y) + sin (arcsin (y / self.c_y) + arcsin (y / self.c_y))) /
        self.c_p| < 1 → InvAreaScale (Moll.inverse self) x y 1 := by
  obtain ⟨self, hs, hx, hy, hc, -, h4⟩ := moll_from_p_constants frame p h0 h1
  refine ⟨self, hs, fun x y a b c => ?_⟩
  have cp : self.c_p ≠ 0 := by
    intro e; rw [e, mul_zero] at h4; norm_num at h4
  have := Moll.area self x y hx.ne' hy.ne' cp a b c
  rwa [h4, div_self (by norm_num : (4 : ℝ) ≠ 0)] at this

/-- Every `sts` projection (`kav5`, `qua_aut`, `fouc`, `mbt_s`) preserves areas, whatever the two constants. -/
theorem sts_equal_area (frame : Gen.engine.Frame ℝ) (p q : ℝ) (tan_mode : Bool) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ self : Sts ℝ, sts frame p q tan_mode = step frame self.toKernel ∧ self.tan_mode = tan_mode ∧
      self.c_x ≠ 0 ∧ self.c_y ≠ 0 ∧ self.c_y = p ∧ self.c_p = 1 / q ∧
      ∀ lam phi : ℝ, cos (phi * self.c_p) ≠ 0 → AreaScale (Sts.forward self) lam phi 1 := by
  refine ⟨_, rfl, rfl, div_ne_zero hq hp, hp, rfl, by show (1.0 : ℝ) / q = 1 / q; rw [lit1], fun lam phi h => ?_⟩
  have := Sts.area ({ c_x := q / p, c_y := p, c_p := 1.0 / q, tan_mode := tan_mode } : Sts ℝ) lam phi h
  have e : q / p * p * (1.0 / q) = 1 := by rw [lit1]; field_simp
  rwa [e] at this

/-- The Newton inverse of `wink2` answers only a point that the forward sends within `1e-10` of the one asked for. -/
theorem Wink2.inverse_sound (self : Wink2 ℝ) (x y lam phi : ℝ) (h : Wink2.inverse self x y = .ok (lam, phi)) :
    |(wink2_xy self.cosphi1 lam phi).1 - x| < 1e-10 ∧ |(wink2_xy self.cosphi1 lam phi).2 - y| < 1e-10 := by
  unfold Wink2.inverse at h
  obtain ⟨x', y', e, a, b⟩ := ProjModel.Gen.projections.generic_inverse.generic_inverse_sound _ _ _ _ _ _ _ _ h
  injection e with e
  have l : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  rw [l] at a b
  rw [e]
  exact ⟨a, b⟩

end ProjModel.Gen.projections.sphere2
