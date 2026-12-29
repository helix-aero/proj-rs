import ProjProofs.Core.EngineRadii

/-! # `+R_A`, `+R_V`, `+R_a`, `+R_g`, `+R_h`, `+R_C`: the sphere that is built -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine.ParamG5

open LotC ellipsoid

/-- The key is written. -/
def Picks (p : Params) (key : String) : Prop :=
  Params.flag (α := ℝ) p key = true

private theorem sphere {r : ℝ} {out : Ellipsoid ℝ}
    (h : Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es r 0) = .ok out) :
    out.a = r ∧ out.es = 0 ∧ Ellipsoid.b out = r := by
  cases hb : Ellipsoid.try_from_a_es r (0 : ℝ) with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    cases h
    obtain ⟨v, ha, hes⟩ := (Ellipsoid.try_from_a_es_spec r 0).1 _ hb
    refine ⟨ha, hes, ?_⟩
    have : (1 - out.f) ^ 2 = 1 := by
      have := v.es_f
      rw [hes] at this
      nlinarith
    have h1 : 1 - out.f = 1 := by
      have hp : 0 ≤ 1 - out.f := by linarith [v.f1]
      exact (sq_eq_sq₀ hp zero_le_one).mp (by rw [this]; ring)
    simp [Ellipsoid.b, show (1.0 : ℝ) = 1 by norm_num, h1, ha]

/-- `+R_A` builds the sphere of the series `a (1 - es/6 - 17 es²/360 - 67 es³/3024)`. -/
theorem R_A_sphere (p : Params) (earth out : Ellipsoid ℝ) (k : Picks p "R_A")
    (h : spherify p earth = .ok out) :
    out.es = 0 ∧ out.a = earth.a * (1 - earth.es / 6 - 17 * earth.es ^ 2 / 360 - 67 * earth.es ^ 3 / 3024) := by
  unfold Picks at k
  unfold spherify at h
  simp only [k, if_true, bind, Except.bind, pure, Except.pure] at h
  obtain ⟨h1, h2, -⟩ := sphere (by
    simpa only [show (0.0 : ℝ) = 0 by norm_num] using h)
  refine ⟨h2, ?_⟩
  rw [h1]
  simp only [Ellipsoid.a', Ellipsoid.es', num_mul, num_sub, num_add, num_div,
    show (1.0 : ℝ) = 1 by norm_num, show (6.0 : ℝ) = 6 by norm_num, show (17.0 : ℝ) = 17 by norm_num,
    show (360.0 : ℝ) = 360 by norm_num, show (67.0 : ℝ) = 67 by norm_num, show (3024.0 : ℝ) = 3024 by norm_num]
  ring

/-- `+R_V` (without `+R_A`) builds the sphere of the series `a (1 - es/6 - 5 es²/72 - 55 es³/1296)`. -/
theorem R_V_sphere (p : Params) (earth out : Ellipsoid ℝ) (n1 : ¬ Picks p "R_A") (k : Picks p "R_V")
    (h : spherify p earth = .ok out) :
    out.es = 0 ∧ out.a = earth.a * (1 - earth.es / 6 - 5 * earth.es ^ 2 / 72 - 55 * earth.es ^ 3 / 1296) := by
  unfold Picks at k n1
  rw [Bool.not_eq_true] at n1
  unfold spherify at h
  simp only [n1, k, Bool.false_eq_true, if_false, if_true, bind, Except.bind, pure, Except.pure] at h
  obtain ⟨h1, h2, -⟩ := sphere (by
    simpa only [show (0.0 : ℝ) = 0 by norm_num] using h)
  refine ⟨h2, ?_⟩
  rw [h1]
  simp only [Ellipsoid.a', Ellipsoid.es', num_mul, num_sub, num_add, num_div,
    show (1.0 : ℝ) = 1 by norm_num, show (6.0 : ℝ) = 6 by norm_num, show (5.0 : ℝ) = 5 by norm_num,
    show (72.0 : ℝ) = 72 by norm_num, show (55.0 : ℝ) = 55 by norm_num, show (1296.0 : ℝ) = 1296 by norm_num]
  ring

/-- `+R_a`, `+R_g`, `+R_h` (by precedence in that order, not the order written, without `+R_A`, `+R_V`): the arithmetic,
geometric and harmonic means of the two semi-axes, in that order of size. -/
theorem mean_spheres (p : Params) (earth out : Ellipsoid ℝ) (v : earth.Valid)
    (n1 : ¬ Picks p "R_A") (n2 : ¬ Picks p "R_V") (h : spherify p earth = .ok out) :
    let a := earth.a
    let b := Ellipsoid.b earth
    (Picks p "R_a" → out.es = 0 ∧ out.a = (a + b) / 2) ∧
      (¬ Picks p "R_a" → Picks p "R_g" → out.es = 0 ∧ out.a = √(a * b)) ∧
      (¬ Picks p "R_a" → ¬ Picks p "R_g" → Picks p "R_h" → out.es = 0 ∧ out.a = 2 / (1 / a + 1 / b)) ∧
      2 / (1 / a + 1 / b) ≤ √(a * b) ∧ √(a * b) ≤ (a + b) / 2 := by
  intro a b
  have ha : 0 < a := v.a
  have hb : 0 < b := (Ellipsoid.derived earth v).1
  unfold Picks at *
  rw [Bool.not_eq_true] at n1 n2
  unfold spherify at h
  simp only [n1, n2, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
  have ea : Ellipsoid.a' (α := ℝ) earth = a := rfl
  have eb : Ellipsoid.b (α := ℝ) earth = b := rfl
  rw [ea, eb] at h
  have hg : 0 ≤ √(a * b) := Real.sqrt_nonneg _
  have hg2 : √(a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hh : 2 / (1 / a + 1 / b) = 2 * a * b / (a + b) := by
    have : a + b ≠ 0 := by positivity
    have : b + a ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨fun k => ?_, fun m1 k => ?_, fun m1 m2 k => ?_, ?_, ?_⟩
  · simp only [k, if_true] at h
    obtain ⟨h1, h2, -⟩ := sphere (by simpa only [show (0.0 : ℝ) = 0 by norm_num] using h)
    exact ⟨h2, by rw [h1]; simp [show (2.0 : ℝ) = 2 by norm_num]⟩
  · rw [Bool.not_eq_true] at m1
    simp only [m1, k, Bool.false_eq_true, if_false, if_true] at h
    obtain ⟨h1, h2, -⟩ := sphere (by simpa only [show (0.0 : ℝ) = 0 by norm_num] using h)
    exact ⟨h2, by rw [h1]; simp⟩
  · rw [Bool.not_eq_true] at m1 m2
    simp only [m1, m2, k, Bool.false_eq_true, if_false, if_true] at h
    obtain ⟨h1, h2, -⟩ := sphere (by simpa only [show (0.0 : ℝ) = 0 by norm_num] using h)
    exact ⟨h2, by rw [h1, hh]; simp [show (2.0 : ℝ) = 2 by norm_num]⟩
  · rw [hh, div_le_iff₀ (by positivity)]
    have : 2 * √(a * b) ≤ a + b := by nlinarith [sq_nonneg (a - b)]
    nlinarith [mul_le_mul_of_nonneg_left this hg]
  · nlinarith [sq_nonneg (a - b)]

/-- `+R_C` (none of the previous ones) builds the conformal sphere of the latitude of origin: its radius is the geometric
mean of the two radii of curvature at `lat_0`. PROJ 9.9.1 takes it at the equator whatever `lat_0`. `+R_lat_a` and
`+R_lat_g` win over it. -/
theorem R_C_sphere (p : Params) (earth out : Ellipsoid ℝ) (v : earth.Valid)
    (n1 : ¬ Picks p "R_A") (n2 : ¬ Picks p "R_V") (n3 : ¬ Picks p "R_a") (n4 : ¬ Picks p "R_g")
    (n5 : ¬ Picks p "R_h") (n6 : ¬ Picks p "R_lat_a") (n7 : ¬ Picks p "R_lat_g") (k : Picks p "R_C") (h : spherify p earth = .ok out) :
    ∃ lat, Params.radians (α := ℝ) p "lat_0" = .ok lat ∧ out.es = 0 ∧
      out.a = Ellipsoid.b earth / (1 - earth.es * Real.sin (lat.getD 0) ^ 2) := by
  unfold Picks at *
  rw [Bool.not_eq_true] at n1 n2 n3 n4 n5 n6 n7
  unfold spherify at h
  simp only [n1, n2, n3, n4, n5, n6, n7, k, Bool.false_eq_true, or_self, if_false, if_true, bind, Except.bind, pure,
    Except.pure] at h
  split at h
  · cases h
  rename_i lat hlat
  obtain ⟨h1, h2, -⟩ := sphere (by simpa only [show (0.0 : ℝ) = 0 by norm_num] using h)
  refine ⟨lat, hlat, h2, ?_⟩
  rw [h1]
  have hs : 1 - earth.es = (1 - earth.f) ^ 2 := by rw [v.es_f]; ring
  simp only [Ellipsoid.a', Ellipsoid.es', num_mul, num_sub, num_div, num_sin, num_sqrt, show (1.0 : ℝ) = 1 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num]
  rw [hs, Real.sqrt_sq (by linarith [v.f1])]
  simp only [Ellipsoid.b, show (1.0 : ℝ) = 1 by norm_num, num_mul, num_sub]
  ring

end ProjModel.Gen.engine.ParamG5
