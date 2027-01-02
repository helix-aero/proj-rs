import ProjProofs.Core.Projmath
import ProjProofs.LemmasA
import ProjModel.Gen.engine.s00

/-! # The transverse Mercator of a sphere (`+proj=tmerc +R=`): a conformal map -/

namespace ProjModel.X2SphereTmerc

open Real LemmasB Filter Topology

/-! ## The kernel shared by the conformal maps -/

/-- Near `(lam, phi)` the kernel answers; there the images of the meridian and of the parallel are perpendicular, the
orientation is kept, and the scale is `k` along the parallel and `k (1 + d)` along the meridian (`d = 0`: exactly
conformal). `P` and `M` are the lengths on the ground of one radian of longitude and of one radian of latitude, in
semi-major axes. -/
def ConformalAt {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (P M lam phi k d : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (k * P) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (k * (1 + d) * M) ^ 2

theorem x2_of_cr {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {X Y : ℝ → ℝ → ℝ} {P M lam phi k d A B q : ℝ}
    (h : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2))
    (ux : HasDerivAt (fun l => X l phi) A lam) (uy : HasDerivAt (fun l => Y l phi) B lam)
    (vx : HasDerivAt (fun p => X lam p) (-(B * q)) phi) (vy : HasDerivAt (fun p => Y lam p) (A * q) phi)
    (hP : 0 < P) (hM : 0 < M) (hd : 0 < 1 + d) (hq : q = (1 + d) * M / P) (hk : 0 < k)
    (hn : A ^ 2 + B ^ 2 = (k * P) ^ 2) : ConformalAt f P M lam phi k d := by
  refine ⟨X, Y, h, _, _, _, _, ux, uy, vx, vy, by ring, ?_, hn, ?_⟩
  · have : A * (A * q) - B * -(B * q) = (A ^ 2 + B ^ 2) * q := by ring
    rw [this, hn, hq]
    positivity
  · have : (-(B * q)) ^ 2 + (A * q) ^ 2 = (A ^ 2 + B ^ 2) * q ^ 2 := by ring
    rw [this, hn, hq]
    field_simp

theorem x2_arg {C D : ℝ → ℝ} {c d t : ℝ} (hC : HasDerivAt C c t) (hD : HasDerivAt D d t) (h : 0 < C t ∨ D t ≠ 0) :
    HasDerivAt (fun s => Complex.arg ⟨C s, D s⟩) ((C t * d - D t * c) / (C t ^ 2 + D t ^ 2)) t := by
  have hf : HasDerivAt (fun s => (⟨C s, D s⟩ : ℂ)) (⟨c, d⟩ : ℂ) t := by
    have := hC.ofReal_comp.add (hD.ofReal_comp.mul_const Complex.I)
    have e : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) = (x : ℂ) + y * Complex.I := fun x y => Complex.mk_eq_add_mul_I x y
    simp only [e]
    exact this
  have hl := hf.clog_real (show (⟨C t, D t⟩ : ℂ) ∈ Complex.slitPlane from h)
  have := (Complex.imCLM.hasFDerivAt (x := Complex.log ⟨C t, D t⟩)).comp_hasDerivAt t hl
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s => (Complex.log_im _).symm)).congr_deriv ?_
  show ((⟨c, d⟩ : ℂ) / ⟨C t, D t⟩).im = _
  rw [Complex.div_im, Complex.normSq_mk]
  simp only
  rw [← sq, ← sq]
  ring

/-! ## `fmath::asinh` -/

private noncomputable def x2_asinhPoly (x : ℝ) : ℝ :=
  x + (-0.16666666666666666 : ℝ) * x ^ 3 + (0.075 : ℝ) * x ^ 5 + (-0.044642857142857144 : ℝ) * x ^ 7 + (0.030381944444444444 : ℝ) * x ^ 9 + (-0.022372159090909092 : ℝ) * x ^ 11 + (0.017352764423076924 : ℝ) * x ^ 13 + (-0.01396484375 : ℝ) * x ^ 15 + (0.011551800896139705 : ℝ) * x ^ 17 + (-0.009761609529194078 : ℝ) * x ^ 19

private noncomputable def x2_asinhSlope (x : ℝ) : ℝ :=
  1 + (-0.16666666666666666 : ℝ) * (3 * x ^ 2) + (0.075 : ℝ) * (5 * x ^ 4) + (-0.044642857142857144 : ℝ) * (7 * x ^ 6) + (0.030381944444444444 : ℝ) * (9 * x ^ 8) + (-0.022372159090909092 : ℝ) * (11 * x ^ 10) + (0.017352764423076924 : ℝ) * (13 * x ^ 12) + (-0.01396484375 : ℝ) * (15 * x ^ 14) + (0.011551800896139705 : ℝ) * (17 * x ^ 16) + (-0.009761609529194078 : ℝ) * (19 * x ^ 18)

private theorem x2_poly_abs (l : List (ℝ × ℕ)) (z : ℝ) (h0 : 0 ≤ z) (hz : z ≤ 1 / 100) :
    |(l.map fun t => t.1 * z ^ t.2).sum| ≤ (l.map fun t => |t.1| * (1 / 100) ^ t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    gcongr

private noncomputable def x2_slopeRest : List (ℝ × ℕ) :=
  [((1 / 25000000000000000 : ℝ), 1),
    ((50000000000000001 / 2500000000000000000000000000000000 : ℝ), 2),
    ((-52499999999999999 / 2500000000000000000000000000000000 : ℝ), 3),
    ((-42187500000000001 / 3125000000000000000000000000000000 : ℝ), 4),
    ((-172265625000000003 / 6250000000000000000000000000000000 : ℝ), 5),
    ((204589843749999991 / 15625000000000000000000000000000000 : ℝ), 6),
    ((111755371093750001 / 7812500000000000000000000000000000 : ℝ), 7),
    ((-2123779296874999953 / 62500000000000000000000000000000000 : ℝ), 8),
    ((2877899169921874939 / 125000000000000000000000000000000000 : ℝ), 9),
    ((-44049263000488278687637329101562491 / 125000000000000000000000000000000000 : ℝ), 10),
    ((2002239227294921717939758300781259 / 12500000000000000000000000000000000 : ℝ), 11),
    ((-13765394687652587581481933593750009 / 125000000000000000000000000000000000 : ℝ), 12),
    ((2647191286087036175144195556640631 / 31250000000000000000000000000000000 : ℝ), 13),
    ((-1075421459972858389778137207031259 / 15625000000000000000000000000000000 : ℝ), 14),
    ((1445366442203521815802001953124991 / 25000000000000000000000000000000000 : ℝ), 15),
    ((-49684471450746062896179199218749343 / 1000000000000000000000000000000000000 : ℝ), 16),
    ((8684344589710235435980224609374937 / 200000000000000000000000000000000000 : ℝ), 17),
    ((-2402894824626855179891586303710951 / 62500000000000000000000000000000000 : ℝ), 18),
    ((8599834109190849780731201171875081 / 250000000000000000000000000000000000 : ℝ), 19)]

set_option maxHeartbeats 1000000 in
private theorem x2_asinhSlope_close (x : ℝ) (hx : |x| ≤ 1 / 10) : |x2_asinhSlope x - (√(1 + x ^ 2))⁻¹| ≤ 1 / 1000000000000000000 := by
  have hz : x ^ 2 ≤ 1 / 100 := by
    have := abs_le.mp hx; nlinarith
  have e : x2_asinhSlope x ^ 2 * (1 + x ^ 2) - 1 = (x2_slopeRest.map fun t => t.1 * (x ^ 2) ^ t.2).sum := by
    unfold x2_slopeRest x2_asinhSlope
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num only
    ring
  have b := x2_poly_abs x2_slopeRest (x ^ 2) (sq_nonneg x) hz
  rw [← e] at b
  have s : (x2_slopeRest.map fun t => |t.1| * (1 / 100) ^ t.2).sum ≤ 1 / 1000000000000000000 := by
    unfold x2_slopeRest
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [abs_of_pos, abs_of_neg]
  have pos : 0 ≤ x2_asinhSlope x := by
    have h : ∀ k : ℕ, x ^ (2 * k) ≤ (1 / 100) ^ k := fun k => by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg x) hz k
    have n : ∀ k : ℕ, 0 ≤ x ^ (2 * k) := fun k => by rw [pow_mul]; positivity
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    have h9 := h 9
    have n2 := n 2
    have n4 := n 4
    have n6 := n 6
    have n8 := n 8
    unfold x2_asinhSlope
    norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 n2 n4 n6 n8 ⊢
    linarith
  have r1 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have r2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have f : x2_asinhSlope x - (√(1 + x ^ 2))⁻¹ =
      (x2_asinhSlope x ^ 2 * (1 + x ^ 2) - 1) / ((x2_asinhSlope x * √(1 + x ^ 2) + 1) * √(1 + x ^ 2)) := by
    have : x2_asinhSlope x * √(1 + x ^ 2) + 1 ≠ 0 := by positivity
    have : √(1 + x ^ 2) ≠ 0 := by positivity
    field_simp
    linear_combination (x2_asinhSlope x ^ 2) * r2
  have d : 1 ≤ (x2_asinhSlope x * √(1 + x ^ 2) + 1) * √(1 + x ^ 2) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (mul_nonneg pos (by positivity))) r1
  rw [f, abs_div, abs_of_pos (lt_of_lt_of_le one_pos d)]
  exact (div_le_self (abs_nonneg _) d).trans (b.trans s)

/-- `fmath::asinh` against `asinh`, series branch and library branch. -/
theorem x2_asinh_close (t : ℝ) (ht : |t| ≤ 1 / 10) : |Gen.fmath.asinh t - arsinh t| ≤ 1 / 10000000000000000000 := by
  have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
  unfold Gen.fmath.asinh
  rw [hlim]
  num_goal
  split
  swap
  · simp
  have e : ∀ x : ℝ, (x * (x * x)) * Gen.fmath.estrin9 (x * x) (Rs.slice (Gen.fmath.ASINH_SERIES (α := ℝ)) 0 9) + x =
      x2_asinhPoly x := by
    intro x
    have s : Rs.slice (Gen.fmath.ASINH_SERIES (α := ℝ)) 0 9 = #[(-0.16666666666666666 : ℝ), (0.075 : ℝ), (-0.044642857142857144 : ℝ), (0.030381944444444444 : ℝ), (-0.022372159090909092 : ℝ), (0.017352764423076924 : ℝ), (-0.01396484375 : ℝ), (0.011551800896139705 : ℝ), (-0.009761609529194078 : ℝ)] := by
      unfold Gen.fmath.ASINH_SERIES
      rfl
    rw [s]
    unfold Gen.fmath.estrin9 x2_asinhPoly
    simp [Rs.idx]
    norm_num
    ring
  rw [e]
  have d : ∀ x : ℝ, HasDerivAt (fun x => x2_asinhPoly x - arsinh x) (x2_asinhSlope x - (√(1 + x ^ 2))⁻¹) x := by
    intro x
    refine HasDerivAt.sub ?_ (Real.hasDerivAt_arsinh x)
    unfold x2_asinhPoly x2_asinhSlope
    repeat' apply HasDerivAt.add
    · exact hasDerivAt_id x
    all_goals
      refine HasDerivAt.const_mul _ ?_
      exact_mod_cast hasDerivAt_pow _ x
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => x2_asinhPoly x - arsinh x)
    (f' := fun x => x2_asinhSlope x - (√(1 + x ^ 2))⁻¹) (s := Set.Icc (-(1 / 10) : ℝ) (1 / 10))
    (C := 1 / 1000000000000000000) (x := 0) (y := t) (fun x _ => (d x).hasDerivWithinAt)
    (fun x hx => x2_asinhSlope_close x (abs_le.mpr hx)) (convex_Icc _ _) (by constructor <;> norm_num) (abs_le.mp ht)
  have z : x2_asinhPoly 0 - arsinh 0 = 0 := by unfold x2_asinhPoly; simp
  simp only [z, sub_zero, Real.norm_eq_abs] at m
  refine m.trans ?_
  linarith

/-- The program's `asinh` is within `1e-19` of the function, everywhere. -/
theorem x2_asinh (t : ℝ) : |Gen.fmath.asinh t - arsinh t| ≤ 1 / 10000000000000000000 := by
  by_cases h : |t| ≤ 1 / 10
  · exact x2_asinh_close t h
  · have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
    unfold Gen.fmath.asinh
    rw [hlim]
    num_goal
    rw [ite_eq_right (not_lt.mpr (not_le.mp h).le), sub_self, abs_zero]
    norm_num

/-! ## The map -/

/-- Easting and northing of the transverse Mercator projection of a sphere, from the central meridian and the parallel of
origin of `s`. -/
noncomputable def east (s : Gen.engine.SphereTmerc ℝ) (l p : ℝ) : ℝ := s.a * (s.k0 * artanh (cos p * sin l)) + s.x0
noncomputable def north (s : Gen.engine.SphereTmerc ℝ) (l p : ℝ) : ℝ :=
  s.a * (s.k0 * (Complex.arg ⟨cos p * cos l, sin p⟩ - s.phi0)) + s.y0

/-- **The spherical `tmerc` is conformal**: where it answers, its easting is within `1e-19` radius of `east` and its northing
is `north`; and `(east, north)` keeps angles and orientation, with the point scale `k0 / √(1 - cos² lat sin² lam)` on the
meridian and on the parallel, `k0` on the central meridian. `lam` is the longitude from the central meridian, brought back within a
half turn. -/
theorem x2_sphere_tmerc_conformal (s : Gen.engine.SphereTmerc ℝ) (ha : 0 < s.a) (hk : 0 < s.k0) (lon lat lam : ℝ)
    (h : |lat| < π / 2) (hl : lam = Gen.angle.adjlon (Gen.angle.adjlon lon - s.lam0))
    (near : |cos lat * sin lam| < 1 - 1.0e-10) (off : 0 < cos lam ∨ lat ≠ 0) :
    (∃ e, |e - east s lam lat| ≤ s.a * s.k0 * (1 / 10000000000000000000) ∧
      Gen.engine.sphere_tmerc_forward s lon lat = .ok ⟨e, north s lam lat⟩) ∧
    ConformalAt (fun l p => (.ok (east s l p, north s l p) : Except Unit (ℝ × ℝ))) (s.a * cos lat) s.a lam lat
      (s.k0 / √(1 - (cos lat * sin lam) ^ 2)) 0 := by
  have hc := cos_pos' h
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cos lat * sin lam := ⟨_, rfl⟩
  have Y1 : |Y| < 1 := by rw [hY]; linarith [(by norm_num : (0 : ℝ) < 1.0e-10)]
  have Q0 : 0 < 1 - Y ^ 2 := by have := (sq_lt_one_iff_abs_lt_one _).mpr Y1; linarith
  have sl := sin_sq_add_cos_sq lam
  have sp := sin_sq_add_cos_sq lat
  have hQ : (cos lat * cos lam) ^ 2 + sin lat ^ 2 = 1 - Y ^ 2 := by
    rw [hY]; linear_combination sp + cos lat ^ 2 * sl
  constructor
  · obtain ⟨t, ht⟩ : ∃ t, t = sin lam / √(tan lat ^ 2 + cos lam ^ 2) := ⟨_, rfl⟩
    have e1 : √(tan lat ^ 2 + cos lam ^ 2) = √(1 - Y ^ 2) / cos lat := by
      rw [← hQ, ← sqrt_sq hc.le, ← sqrt_div' _ (sq_nonneg _), sqrt_sq hc.le, tan_eq_sin_div_cos]
      congr 1; field_simp; ring
    have e2 : arsinh t = artanh Y := by
      rw [← arsinh_sinh (artanh Y), sinh_artanh (abs_lt.mp Y1), ht, e1, hY]
      congr 1; field_simp
    refine ⟨s.a * (s.k0 * Gen.fmath.asinh t) + s.x0, ?_, ?_⟩
    · unfold east
      rw [← hY, ← e2, show s.a * (s.k0 * Gen.fmath.asinh t) + s.x0 - (s.a * (s.k0 * arsinh t) + s.x0) =
        s.a * s.k0 * (Gen.fmath.asinh t - arsinh t) by ring, abs_mul, abs_of_pos (mul_pos ha hk)]
      exact mul_le_mul_of_nonneg_left (x2_asinh t) (by positivity)
    · unfold Gen.engine.sphere_tmerc_forward north
      simp only [fracPi2_real, LotA.clampF_eq h.le, num_cos, num_sin, num_tan, num_abs, num_atan2, fmath_hypot, ← hl, ← hY]
      rw [ite_eq_right (by
        rw [not_le, show (1.0 : ℝ) = 1 by norm_num, abs_of_neg (by linarith), hY]; linarith), ← ht]
      rfl
  · have dA : HasDerivAt artanh (1 / (1 - Y ^ 2)) (cos lat * sin lam) := by
      rw [← hY]; exact Gen.projmath.hasDerivAt_artanh Y1
    have cut : 0 < cos lat * cos lam ∨ sin lat ≠ 0 := by
      rcases off with o | o
      · exact .inl (mul_pos hc o)
      · exact .inr fun z => o (by
          have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.mp h).1, pi_pos]) (by linarith [(abs_lt.mp h).2, pi_pos])).mp z
          exact this)
    have x1 := (((dA.comp lam ((hasDerivAt_sin lam).const_mul (cos lat))).const_mul s.k0).const_mul s.a).add_const s.x0
    have x2 := (((HasDerivAt.comp (h₂ := artanh) lat dA ((hasDerivAt_cos lat).mul_const (sin lam))).const_mul s.k0).const_mul s.a).add_const s.x0
    have y1 := ((((x2_arg ((hasDerivAt_cos lam).const_mul (cos lat)) (hasDerivAt_const lam (sin lat)) cut).sub_const
      s.phi0).const_mul s.k0).const_mul s.a).add_const s.y0
    have y2 := ((((x2_arg ((hasDerivAt_cos lat).mul_const (cos lam)) (hasDerivAt_sin lat) cut).sub_const
      s.phi0).const_mul s.k0).const_mul s.a).add_const s.y0
    rw [hQ] at y1 y2
    have q := sq_sqrt Q0.le
    have q0 := sqrt_pos.mpr Q0
    refine x2_of_cr (X := east s) (Y := north s) (q := 1 / cos lat) (Eventually.of_forall fun _ => rfl) x1 y1
      (x2.congr_deriv ?_) (y2.congr_deriv ?_) (by positivity) ha (by norm_num) (by field_simp; ring) (by rw [← hY]; positivity) ?_
    · field_simp; ring
    · field_simp
      linear_combination cos lam * sp
    · have k : cos lam ^ 2 + sin lat ^ 2 * sin lam ^ 2 = 1 - Y ^ 2 := by rw [hY]; linear_combination sl + sin lam ^ 2 * sp
      rw [← hY]
      generalize √(1 - Y ^ 2) = r at *
      rw [← q] at k ⊢
      field_simp
      linear_combination k

end ProjModel.X2SphereTmerc
