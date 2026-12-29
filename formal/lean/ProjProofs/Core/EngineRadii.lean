import ProjProofs.LemmasC
import ProjProofs.Core.Ellipsoid
import ProjModel.Gen.engine.s00

/-! # Radii, latitudes and the shape parameters of `engine.rs` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine

open LotC ellipsoid

/-- `geocentric_radius` is the distance from the centre to the point of the ellipsoid of geodetic latitude `phi`. -/
theorem geocentric_radius_is_distance (e : Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi : ℝ) :
    let p := geodetic_to_cartesian e lam phi 0
    geocentric_radius e.a (√(1 - e.es)) (Real.cos phi) (Real.sin phi) = √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
  intro p
  have s2 := Real.sin_sq_add_cos_sq phi
  have l2 := Real.sin_sq_add_cos_sq lam
  have hw : 0 < 1 - e.es * Real.sin phi ^ 2 := by nlinarith [Real.sin_sq_le_one phi, sq_nonneg (Real.sin phi)]
  obtain ⟨w, hwdef⟩ : ∃ w, w = √(1 - e.es * Real.sin phi ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact Real.sqrt_pos.mpr hw
  have hw2 : w ^ 2 = 1 - e.es * Real.sin phi ^ 2 := by rw [hwdef]; exact Real.sq_sqrt hw.le
  have hp : p = (e.a / w * Real.cos phi * Real.cos lam, e.a / w * Real.cos phi * Real.sin lam,
      e.a / w * (1 - e.es) * Real.sin phi) := by
    show geodetic_to_cartesian e lam phi 0 = _
    simp only [geodetic_to_cartesian, Ellipsoid.es', Ellipsoid.a', num_eq, num_sin, num_cos, num_sqrt, num_mul, num_sub, num_add, num_div]
    rw [show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num]
    split_ifs with h
    · have : w = 1 := by rw [hwdef, h]; simp
      simp [this, h]
    · rw [show e.es * Real.sin phi * Real.sin phi = e.es * Real.sin phi ^ 2 by ring, ← hwdef]
      simp
  have hb : √(1 - e.es) * √(1 - e.es) = 1 - e.es := Real.mul_self_sqrt (by linarith)
  have hden : Real.cos phi * Real.cos phi + (1 - e.es) * (Real.sin phi * Real.sin phi) = w ^ 2 := by
    rw [hw2]; linear_combination s2
  unfold geocentric_radius
  simp only [num_mul, num_add, num_div, num_sqrt, hb, hden]
  rw [hp]
  have key : (e.a / w * Real.cos phi * Real.cos lam) ^ 2 + (e.a / w * Real.cos phi * Real.sin lam) ^ 2 +
      (e.a / w * (1 - e.es) * Real.sin phi) ^ 2 = e.a ^ 2 * ((Real.cos phi * Real.cos phi +
        (1 - e.es) * ((1 - e.es) * (Real.sin phi * Real.sin phi))) / w ^ 2) := by
    field_simp
    linear_combination (Real.cos phi ^ 2) * l2
  simp only
  rw [key, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]

/-- `geographic_to_geocentric` is the angle of the point of the ellipsoid above the equator, seen from the centre
(up to `1e-9` from the poles). -/
theorem geographic_to_geocentric_is_angle (e : Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi : ℝ)
    (h : |phi| ≤ Real.pi / 2 - 1.0e-9) :
    let p := geodetic_to_cartesian e lam phi 0
    geographic_to_geocentric phi (1 - e.es) = Real.arctan (p.2.2 / √(p.1 ^ 2 + p.2.1 ^ 2)) := by
  intro p
  have l2 := Real.sin_sq_add_cos_sq lam
  have h9 : (0 : ℝ) < 1.0e-9 := by norm_num
  obtain ⟨hl, hr⟩ := abs_le.mp h
  have hc : 0 < Real.cos phi := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hw : 0 < 1 - e.es * Real.sin phi ^ 2 := by nlinarith [Real.sin_sq_le_one phi, sq_nonneg (Real.sin phi)]
  obtain ⟨w, hwdef⟩ : ∃ w, w = √(1 - e.es * Real.sin phi ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact Real.sqrt_pos.mpr hw
  have hp : p = (e.a / w * Real.cos phi * Real.cos lam, e.a / w * Real.cos phi * Real.sin lam,
      e.a / w * (1 - e.es) * Real.sin phi) := by
    show geodetic_to_cartesian e lam phi 0 = _
    simp only [geodetic_to_cartesian, Ellipsoid.es', Ellipsoid.a', num_eq, num_sin, num_cos, num_sqrt, num_mul, num_sub, num_add, num_div]
    rw [show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num]
    split_ifs with h
    · have : w = 1 := by rw [hwdef, h]; simp
      simp [this, h]
    · rw [show e.es * Real.sin phi * Real.sin phi = e.es * Real.sin phi ^ 2 by ring, ← hwdef]
      simp
  have hxy : √(p.1 ^ 2 + p.2.1 ^ 2) = e.a / w * Real.cos phi := by
    rw [hp]
    simp only
    rw [show (e.a / w * Real.cos phi * Real.cos lam) ^ 2 + (e.a / w * Real.cos phi * Real.sin lam) ^ 2 =
      (e.a / w * Real.cos phi) ^ 2 by linear_combination (e.a / w * Real.cos phi) ^ 2 * l2]
    exact Real.sqrt_sq (by positivity)
  have hz : p.2.2 / √(p.1 ^ 2 + p.2.1 ^ 2) = (1 - e.es) * Real.tan phi := by
    rw [hxy, hp, Real.tan_eq_sin_div_cos]
    field_simp
  rw [hz]
  unfold geographic_to_geocentric
  simp only [fracPi2_real, num_gt, num_lt, num_sub, num_neg, num_eq, num_atan, num_mul, num_tan]
  split_ifs with hs
  · rcases hs with (hs | hs) | hs
    · exact absurd hs (not_lt.mpr hr)
    · exact absurd hs (not_lt.mpr (by linarith))
    · rw [hs, show (1.0 : ℝ) = 1 by norm_num, one_mul, Real.arctan_tan (by linarith) (by linarith)]
  · rfl

private theorem mapError_ok {o : Ellipsoid ℝ} {a es : ℝ}
    (h : Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es a es) = .ok o) : o.Valid ∧ o.a = a ∧ o.es = es := by
  cases hb : Ellipsoid.try_from_a_es a es with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    cases h
    exact (Ellipsoid.try_from_a_es_spec a es).1 _ hb

/-- The radius of `+R_lat_a` is `(M + N) / 2`, `M` and `N` the meridional and prime-vertical radii of curvature at a latitude that is
at most a right angle. -/
theorem latitude_radius_arithmetic (params : Params) (a es : ℝ) (key : String) (r : ℝ) (ha : 0 ≤ a) (h0 : 0 ≤ es) (h1 : es < 1)
    (ok : latitude_radius params a es key .Arithmetic = .ok r) :
    ∃ phi : ℝ, |phi| ≤ Real.pi / 2 ∧ 0 < r ∧
      let t := 1 - es * Real.sin phi ^ 2
      let M := a * (1 - es) / (t * √t)
      let N := a / √t
      r = (M + N) / 2 := by
  have key' : ∀ phi : ℝ, (if |phi| > Real.pi / 2 then .error (CreateError.IllegalValue key)
        else if 1 - es * Real.sin phi ^ 2 = 0 then .error (CreateError.IllegalValue key)
        else if (a * ((1 - es) + (1 - es * Real.sin phi ^ 2))) / ((2 * (1 - es * Real.sin phi ^ 2)) * √(1 - es * Real.sin phi ^ 2)) ≤ 0 then .error (CreateError.IllegalValue key) else .ok ((a * ((1 - es) + (1 - es * Real.sin phi ^ 2))) / ((2 * (1 - es * Real.sin phi ^ 2)) * √(1 - es * Real.sin phi ^ 2))) : Except CreateError ℝ) = .ok r →
      ∃ phi : ℝ, |phi| ≤ Real.pi / 2 ∧ 0 < r ∧
        let t := 1 - es * Real.sin phi ^ 2
        let M := a * (1 - es) / (t * √t)
        let N := a / √t
        r = (M + N) / 2 := by
    intro phi h
    have ht : 0 < 1 - es * Real.sin phi ^ 2 := by nlinarith [Real.sin_sq_le_one phi, sq_nonneg (Real.sin phi)]
    by_cases c1 : |phi| > Real.pi / 2
    · rw [if_pos c1] at h; cases h
    rw [if_neg c1, if_neg ht.ne'] at h
    obtain ⟨t, htd⟩ : ∃ t, t = 1 - es * Real.sin phi ^ 2 := ⟨_, rfl⟩
    simp only [← htd] at h
    rw [← htd] at ht
    split_ifs at h with c3
    cases h
    refine ⟨phi, not_lt.mp c1, not_le.mp c3, ?_⟩
    simp only [← htd]
    have hs : 0 < √t := Real.sqrt_pos.mpr ht
    have hs2 : √t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp
  have shape : ∀ o, Params.radians (α := ℝ) params key = .ok o →
      latitude_radius params a es key .Arithmetic = (if |o.getD 0| > Real.pi / 2 then .error (CreateError.IllegalValue key)
        else if 1 - es * Real.sin (o.getD 0) ^ 2 = 0 then .error (CreateError.IllegalValue key)
        else if (a * ((1 - es) + (1 - es * Real.sin (o.getD 0) ^ 2))) / ((2 * (1 - es * Real.sin (o.getD 0) ^ 2)) * √(1 - es * Real.sin (o.getD 0) ^ 2)) ≤ 0 then .error (CreateError.IllegalValue key)
          else .ok ((a * ((1 - es) + (1 - es * Real.sin (o.getD 0) ^ 2))) / ((2 * (1 - es * Real.sin (o.getD 0) ^ 2)) * √(1 - es * Real.sin (o.getD 0) ^ 2)))) := by
    intro o hr
    have et : ∀ q : ℝ, es * Real.sin q * Real.sin q = es * Real.sin q ^ 2 := fun q => by ring
    obtain ⟨q, hq⟩ : ∃ q, o.getD 0 = q := ⟨_, rfl⟩
    rw [hq]
    unfold latitude_radius
    rw [hr]
    cases o <;> simp only [Option.getD_none, Option.getD_some] at hq <;> subst q <;> simp only [Option.getD_some, Option.getD_none, num_abs, fracPi2_real, num_sin, num_eq, num_sqrt, num_mul, num_sub,
        num_add, num_div, num_isFinite, not_true, false_or, num_le, et, show (0.0 : ℝ) = 0 by norm_num,
        show (1.0 : ℝ) = 1 by norm_num, show (2.0 : ℝ) = 2 by norm_num] <;> split_ifs <;>
      first | rfl | (exfalso; linarith)
  cases hr : Params.radians (α := ℝ) params key with
  | error e =>
    unfold latitude_radius at ok
    rw [hr] at ok; cases ok
  | ok o =>
    rw [shape o hr] at ok
    exact key' _ ok

/-- The radius of `+R_lat_g` is `√(M N)`, at a latitude that is at most a right angle. -/
theorem latitude_radius_geometric (params : Params) (a es : ℝ) (key : String) (r : ℝ) (ha : 0 ≤ a) (h0 : 0 ≤ es) (h1 : es < 1)
    (ok : latitude_radius params a es key .Geometric = .ok r) :
    ∃ phi : ℝ, |phi| ≤ Real.pi / 2 ∧ 0 < r ∧
      let t := 1 - es * Real.sin phi ^ 2
      let M := a * (1 - es) / (t * √t)
      let N := a / √t
      r = √(M * N) := by
  have key' : ∀ phi : ℝ, (if |phi| > Real.pi / 2 then .error (CreateError.IllegalValue key)
        else if 1 - es * Real.sin phi ^ 2 = 0 then .error (CreateError.IllegalValue key)
        else if (a * √(1 - es)) / (1 - es * Real.sin phi ^ 2) ≤ 0 then .error (CreateError.IllegalValue key) else .ok ((a * √(1 - es)) / (1 - es * Real.sin phi ^ 2)) : Except CreateError ℝ) = .ok r →
      ∃ phi : ℝ, |phi| ≤ Real.pi / 2 ∧ 0 < r ∧
        let t := 1 - es * Real.sin phi ^ 2
        let M := a * (1 - es) / (t * √t)
        let N := a / √t
        r = √(M * N) := by
    intro phi h
    have ht : 0 < 1 - es * Real.sin phi ^ 2 := by nlinarith [Real.sin_sq_le_one phi, sq_nonneg (Real.sin phi)]
    by_cases c1 : |phi| > Real.pi / 2
    · rw [if_pos c1] at h; cases h
    rw [if_neg c1, if_neg ht.ne'] at h
    obtain ⟨t, htd⟩ : ∃ t, t = 1 - es * Real.sin phi ^ 2 := ⟨_, rfl⟩
    simp only [← htd] at h
    rw [← htd] at ht
    split_ifs at h with c3
    cases h
    refine ⟨phi, not_lt.mp c1, not_le.mp c3, ?_⟩
    simp only [← htd]
    have hs : 0 < √t := Real.sqrt_pos.mpr ht
    have hs2 : √t ^ 2 = t := Real.sq_sqrt ht.le
    have hb : 0 ≤ 1 - es := by linarith
    rw [show a * (1 - es) / (t * √t) * (a / √t) = (a * √(1 - es) / t) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt hb]; field_simp; rw [hs2], Real.sqrt_sq (by positivity)]
  have shape : ∀ o, Params.radians (α := ℝ) params key = .ok o →
      latitude_radius params a es key .Geometric = (if |o.getD 0| > Real.pi / 2 then .error (CreateError.IllegalValue key)
        else if 1 - es * Real.sin (o.getD 0) ^ 2 = 0 then .error (CreateError.IllegalValue key)
        else if (a * √(1 - es)) / (1 - es * Real.sin (o.getD 0) ^ 2) ≤ 0 then .error (CreateError.IllegalValue key)
          else .ok ((a * √(1 - es)) / (1 - es * Real.sin (o.getD 0) ^ 2))) := by
    intro o hr
    have et : ∀ q : ℝ, es * Real.sin q * Real.sin q = es * Real.sin q ^ 2 := fun q => by ring
    obtain ⟨q, hq⟩ : ∃ q, o.getD 0 = q := ⟨_, rfl⟩
    rw [hq]
    unfold latitude_radius
    rw [hr]
    cases o <;> simp only [Option.getD_none, Option.getD_some] at hq <;> subst q <;> simp only [Option.getD_some, Option.getD_none, num_abs, fracPi2_real, num_sin, num_eq, num_sqrt, num_mul, num_sub,
        num_add, num_div, num_isFinite, not_true, false_or, num_le, et, show (0.0 : ℝ) = 0 by norm_num,
        show (1.0 : ℝ) = 1 by norm_num, show (2.0 : ℝ) = 2 by norm_num] <;> split_ifs <;>
      first | rfl | (exfalso; linarith)
  cases hr : Params.radians (α := ℝ) params key with
  | error e =>
    unfold latitude_radius at ok
    rw [hr] at ok; cases ok
  | ok o =>
    rw [shape o hr] at ok
    exact key' _ ok

/-- Without `+R_lat_*`, spherification leaves the ellipsoid as it is or makes a sphere whose radius is between the semi-minor
and the semi-major axis; with `+R_C`, the conformal sphere of a latitude, it is between `b` and the radius `a² / b` of the
pole. -/
theorem spherify_between (params : Params) (earth out : Ellipsoid ℝ) (v : earth.Valid)
    (la : Params.flag (α := ℝ) params "R_lat_a" = false) (lg : Params.flag (α := ℝ) params "R_lat_g" = false)
    (ok : spherify params earth = .ok out) :
    out = earth ∨ (out.es = 0 ∧ Ellipsoid.b earth ≤ out.a ∧
      (out.a ≤ earth.a ∨ (Params.flag (α := ℝ) params "R_C" = true ∧ out.a ≤ earth.a / (1 - earth.f)))) := by
  have ha := v.a
  have hes0 : 0 ≤ earth.es := by rw [v.es]; positivity
  have hes1 : earth.es < 1 := by rw [v.es]; have := v.e0; have := v.e1; nlinarith
  have hb : Ellipsoid.b earth = earth.a * (1 - earth.f) := by
    simp only [Ellipsoid.b, num_mul, num_sub]; rw [show (1.0 : ℝ) = 1 by norm_num]
  have hf0 := v.f0
  have hf1 := v.f1
  have hg : (1 - earth.f) ^ 2 = 1 - earth.es := by rw [v.es_f]; ring
  have hbs : √(1 - earth.es) = 1 - earth.f := by rw [← hg, Real.sqrt_sq (by linarith)]
  have hbpos : 0 < Ellipsoid.b earth := by rw [hb]; exact mul_pos ha (by linarith)
  have hbla : Ellipsoid.b earth ≤ earth.a := by rw [hb]; nlinarith
  have half : 1 - earth.f ≤ 1 - earth.es / 2 := by nlinarith [v.es_f]
  have fin : ∀ radius : ℝ, Ellipsoid.b earth ≤ radius → radius ≤ earth.a →
      Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es radius (0.0 : ℝ)) = .ok out →
      out = earth ∨ (out.es = 0 ∧ Ellipsoid.b earth ≤ out.a ∧
        (out.a ≤ earth.a ∨ (Params.flag (α := ℝ) params "R_C" = true ∧ out.a ≤ earth.a / (1 - earth.f)))) := by
    intro radius l u h
    obtain ⟨_, e1, e2⟩ := mapError_ok h
    refine Or.inr ⟨by rw [e2]; norm_num, by rw [e1]; exact l, Or.inl (by rw [e1]; exact u)⟩
  have series : ∀ c1 c2 : ℝ, 0 ≤ c1 → 0 ≤ c2 → 1 / 6 + c1 + c2 ≤ 1 / 2 →
      Ellipsoid.b earth ≤ earth.a * (1 - earth.es * (1 / 6 + earth.es * (c1 + earth.es * c2))) ∧
        earth.a * (1 - earth.es * (1 / 6 + earth.es * (c1 + earth.es * c2))) ≤ earth.a := by
    intro c1 c2 h1 h2 h3
    have s1 : earth.es * c2 ≤ c2 := by nlinarith
    have s2 : earth.es * (c1 + earth.es * c2) ≤ c1 + c2 := by nlinarith [mul_nonneg hes0 h2]
    have s3 : earth.es * (1 / 6 + earth.es * (c1 + earth.es * c2)) ≤ earth.es / 2 := by nlinarith
    have s4 : 0 ≤ earth.es * (1 / 6 + earth.es * (c1 + earth.es * c2)) :=
      mul_nonneg hes0 (by have := mul_nonneg hes0 (add_nonneg h1 (mul_nonneg hes0 h2)); linarith)
    rw [hb]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) ha.le, by nlinarith⟩
  unfold spherify at ok
  simp only [Ellipsoid.es', Ellipsoid.a', la, lg, Bool.false_eq_true, or_self, ite_false, num_mul, num_add, num_sub, num_div,
    num_sqrt] at ok
  split_ifs at ok with f1 f2 f3 f4 f5 f6
  · refine fin _ ?_ ?_ ok
    all_goals
      have s := series (17 / 360) (67 / 3024) (by norm_num) (by norm_num) (by norm_num)
      rw [show (1.0 : ℝ) = 1 by norm_num, show (6.0 : ℝ) = 6 by norm_num, show (17.0 : ℝ) = 17 by norm_num,
        show (360.0 : ℝ) = 360 by norm_num, show (67.0 : ℝ) = 67 by norm_num, show (3024.0 : ℝ) = 3024 by norm_num,
        show earth.es * 67 / 3024 = earth.es * (67 / 3024) by ring]
    · exact s.1
    · exact s.2
  · refine fin _ ?_ ?_ ok
    all_goals
      have s := series (5 / 72) (55 / 1296) (by norm_num) (by norm_num) (by norm_num)
      rw [show (1.0 : ℝ) = 1 by norm_num, show (6.0 : ℝ) = 6 by norm_num, show (5.0 : ℝ) = 5 by norm_num,
        show (72.0 : ℝ) = 72 by norm_num, show (55.0 : ℝ) = 55 by norm_num, show (1296.0 : ℝ) = 1296 by norm_num,
        show earth.es * 55 / 1296 = earth.es * (55 / 1296) by ring]
    · exact s.1
    · exact s.2
  · refine fin _ ?_ ?_ ok <;> rw [show (2.0 : ℝ) = 2 by norm_num] <;> linarith
  · refine fin _ ?_ ?_ ok
    · exact Real.le_sqrt_of_sq_le (by nlinarith)
    · rw [Real.sqrt_le_left ha.le]; nlinarith
  · refine fin _ ?_ ?_ ok
    · rw [show (2.0 : ℝ) = 2 by norm_num, le_div_iff₀ (by linarith)]; nlinarith
    · rw [show (2.0 : ℝ) = 2 by norm_num, div_le_iff₀ (by linarith)]; nlinarith
  · obtain ⟨o, -, ok⟩ := bind_eq_ok ok
    obtain ⟨_, e1, e2⟩ := mapError_ok ok
    rw [show (1.0 : ℝ) = 1 by norm_num, hbs, num_sin] at e1
    set s := Real.sin (o.getD (0.0 : ℝ)) with hs
    have hs2 : s ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have d0 : (1 - earth.f) ^ 2 ≤ 1 - earth.es * s * s := by rw [hg]; nlinarith
    have d1 : 1 - earth.es * s * s ≤ 1 := by nlinarith [mul_nonneg hes0 (sq_nonneg s)]
    have p : 0 < 1 - earth.f := by linarith
    have d2 : 0 < 1 - earth.es * s * s := lt_of_lt_of_le (by positivity) d0
    refine Or.inr ⟨by rw [e2]; norm_num, ?_, Or.inr ⟨by assumption, ?_⟩⟩
    · rw [e1, le_div_iff₀ d2, hb]; nlinarith [mul_pos ha p]
    · rw [e1, div_le_div_iff₀ d2 p]; nlinarith [mul_pos ha p]
  · cases ok; exact Or.inl rfl

/-- `+b` alone gives an ellipsoid whose semi-minor axis is `b`, for `0 < b ≤ a`. -/
theorem shape_es_b (params : Params) (prev a b es : ℝ) (e : Ellipsoid ℝ) (hb : 0 < b) (hab : b ≤ a)
    (n1 : Params.number (α := ℝ) params "rf" = .ok none) (n2 : Params.number (α := ℝ) params "f" = .ok none)
    (n3 : Params.number (α := ℝ) params "es" = .ok none) (n4 : Params.number (α := ℝ) params "e" = .ok none)
    (n5 : Params.number (α := ℝ) params "b" = .ok (some b)) (n6 : Params.number (α := ℝ) params "a" = .ok (some a))
    (ok : shape_es params prev a = .ok es) (ok' : Ellipsoid.try_from_a_es a es = .ok e) : Ellipsoid.b e = b := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  obtain ⟨v, ea, ees⟩ := (Ellipsoid.try_from_a_es_spec a es).1 e ok'
  have hes : es = 1 - (b / a) ^ 2 := by
    unfold shape_es at ok
    simp only [n1, n2, n3, n4, n5, n6, bind, Except.bind, pure, Except.pure, Option.getD_some, num_le] at ok
    rw [show (0.0 : ℝ) = 0 by norm_num, if_neg (by push Not; exact ⟨hb, ha⟩)] at ok
    simp only [num_eq, num_sub, num_div, num_mul] at ok
    by_cases h : b = a
    · simp [h] at ok
      rw [h, div_self ha.ne', ← ok]; ring
    · simp [h] at ok
      rw [← ok, show (2.0 : ℝ) = 2 by norm_num]; field_simp; ring
  have hf1 := v.f1
  have h1 : (1 - e.f) ^ 2 = (b / a) ^ 2 := by
    have := v.es_f; rw [ees, hes] at this; linear_combination this
  have h2 : 1 - e.f = b / a := (sq_eq_sq₀ (by linarith) (by positivity)).mp h1
  simp only [Ellipsoid.b, num_mul, num_sub]
  rw [show (1.0 : ℝ) = 1 by norm_num, h2, ea]
  field_simp

/-- `+rf` wins over every other shape key: it is refused exactly up to 1, and else `es = 1 - (1 - 1/rf)²`. -/
theorem shape_es_rf (params : Params) (prev a rf : ℝ) (h : Params.number (α := ℝ) params "rf" = .ok (some rf)) :
    shape_es params prev a = if rf ≤ 1 then .error .NoShape else .ok (1 - (1 - 1 / rf) ^ 2) := by
  unfold shape_es
  simp only [h, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, num_le,
    show (1.0 : ℝ) = 1 by norm_num]
  split_ifs
  · rfl
  · congr 1
    simp only [num_mul, num_sub, num_div, show (2.0 : ℝ) = 2 by norm_num]
    ring

/-- Without `+rf`, `+f` is refused exactly outside `[0, 1)`, and else `es = f (2 - f)`. -/
theorem shape_es_f (params : Params) (prev a f : ℝ) (h0 : Params.number (α := ℝ) params "rf" = .ok none)
    (h : Params.number (α := ℝ) params "f" = .ok (some f)) :
    shape_es params prev a = if 0 ≤ f ∧ f < 1 then .ok (f * (2 - f)) else .error .NoShape := by
  unfold shape_es
  simp only [h0, h, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, shape_in_range, num_ge, num_lt,
    show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num, Bool.and_eq_true, decide_eq_true_eq]
  by_cases c : 0 ≤ f ∧ f < 1
  · rw [if_pos c, if_neg (not_not.mpr c)]
    simp only [num_mul, num_sub, show (2.0 : ℝ) = 2 by norm_num]
  · rw [if_neg c, if_pos c]

end ProjModel.Gen.engine
