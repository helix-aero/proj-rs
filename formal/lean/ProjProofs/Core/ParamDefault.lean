import ProjProofs.Core.EngineFrame

/-! # An operation that needs no ellipsoid, written without a size -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine.ParamG5

open LotC ellipsoid

/-- For `helmert`, `unitconvert`, `axisswap`, `pipeline`… (the `need_ellps = 0` list) with no `+R`, no `+ellps`
and no `+a`, a `pj_ellipsoid` failure is not an error: the ellipsoid is WGS84. Any other operation keeps the
failure. -/
theorem earth_without_size (p : Params) (name : String) (err : CreateError)
    (hp : Params.text (α := ℝ) p "proj" = some name) (hg : given_ellipsoid (α := ℝ) p = .error err)
    (hR : Params.flag (α := ℝ) p "R" = false) (he : Params.text (α := ℝ) p "ellps" = none)
    (ha : Params.number (α := ℝ) p "a" = .ok none) :
    ((WITHOUT_ELLIPSOID (α := ℝ)).contains name = true →
      ∃ o, earth_from_params (α := ℝ) p = .ok o ∧ o.a = 6378137 ∧
        Ellipsoid.b o = 6378137 * (1 - 1 / 298.257223563)) ∧
    ((WITHOUT_ELLIPSOID (α := ℝ)).contains name = false → earth_from_params (α := ℝ) p = .error err) := by
  have nosize : has_size (α := ℝ) p = false := by
    unfold has_size
    simp [hR, he, ha]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  swap
  · have nm : name ∉ WITHOUT_ELLIPSOID (α := ℝ) := by simpa using hw
    unfold earth_from_params
    simp [hg, hp, nm, bind, Except.bind, pure, Except.pure]
  set f : ℝ := 1 / 298.257223563 with hf
  have hf0 : 0 < f := by rw [hf]; norm_num
  have hf1 : f < 1 := by rw [hf]; norm_num
  obtain ⟨o, ho⟩ := (Ellipsoid.try_from_a_es_spec (6378137 : ℝ) (f * (2 - f))).2.mpr
    ⟨by norm_num, mul_nonneg hf0.le (by linarith), by nlinarith [sq_pos_of_pos (sub_pos.mpr hf1)]⟩
  obtain ⟨v, hoa, hoes⟩ := (Ellipsoid.try_from_a_es_spec _ _).1 _ ho
  have hof : o.f = f := by
    have h1 : (1 - o.f) ^ 2 = (1 - f) ^ 2 := by
      have e1 := v.es_f
      rw [hoes] at e1
      nlinarith
    have := (sq_eq_sq₀ (by linarith [v.f1] : 0 ≤ 1 - o.f) (by linarith : 0 ≤ 1 - f)).mp h1
    linarith
  refine ⟨o, ?_, hoa, ?_⟩
  · unfold earth_from_params
    have l1 : (6378137.0 : ℝ) = 6378137 := by norm_num
    have l2 : (1.0 : ℝ) / 298.257223563 = f := by rw [hf]; norm_num
    have l3 : (2.0 : ℝ) = 2 := by norm_num
    simp only [hg, hp, hw, nosize, l1, l2, l3, ho, Option.getD, Except.toOption, Option.isNone, Except.mapError,
      bind, Except.bind, pure, Except.pure, Bool.false_eq_true, not_false_eq_true, and_self, if_true]
  · have : Ellipsoid.b o = o.a * (1 - o.f) := by simp [Ellipsoid.b, show (1.0 : ℝ) = 1 by norm_num]
    rw [this, hoa, hof]

end ProjModel.Gen.engine.ParamG5
