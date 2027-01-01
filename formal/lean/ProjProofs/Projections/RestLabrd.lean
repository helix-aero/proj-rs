import ProjProofs.Projections.Globe
import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.labrd.s02

/-! # `labrd`: what `build` stores, the origin, and the inverse of the azimuth correction -/

namespace ProjModel.Gen.projections.labrd

open Real LemmasB

/-- The constant shift of the isometric latitude, as `build` computes it from the other constants. -/
noncomputable def shiftE7 (o : Labrd ℝ) : ℝ :=
  1 / 2 * o.e * o.big_a * log ((1 + o.e * sin o.phi0) / (1 - o.e * sin o.phi0)) -
    o.big_a * log (tan (π / 4 + 1 / 2 * o.phi0)) + log (tan (π / 4 + 1 / 2 * o.p0s))

/-- What `build` stores. -/
structure Labrd.BuiltE7 (o : Labrd ℝ) (frame : Gen.engine.Frame ℝ) (azi : ℝ) : Prop where
  phi0 : o.phi0 = frame.phi0
  k0 : o.k0 = frame.k0
  p0s : |o.p0s| < π / 2
  shift : o.c_shift = shiftE7 o
  ca : o.ca = (1 - cos (azi + azi)) * (1 / (12 * o.k_rg * o.k_rg))
  cb : o.cb = 1 / (12 * o.k_rg * o.k_rg) * sin (azi + azi)
  cc : o.cc = 3 * (o.ca * o.ca - o.cb * o.cb)
  cd : o.cd = 6 * o.ca * o.cb

/-- `lat_0 = 0` is refused. -/
theorem build_refuses_equator (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (h : frame.phi0 = 0) :
    build "labrd" params frame = .error (Gen.engine.CreateError.illegal (α := ℝ)
      "Invalid value for lat_0: lat_0 should be different from 0") := by
  have h' : Num.eq frame.phi0 (0.0 : ℝ) := by
    simp only [num_ofScientific, lit0, num_eq]; exact h
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, if_pos h', bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

set_option maxHeartbeats 1000000 in
/-- Every `labrd` step holds a `Labrd` whose constants satisfy `Labrd.BuiltE7`; `lat_0` is not zero. -/
theorem build_constants (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (ok : build "labrd" params frame = .ok (some step)) :
    frame.phi0 ≠ 0 ∧ ∃ o : Labrd ℝ, ∃ a : Option ℝ, Gen.engine.Params.radians params "azi" = .ok a ∧
      step = Gen.engine.classic_step frame (Labrd.toKernel o) ∧ o.BuiltE7 frame (a.getD 0) := by
  by_cases h0 : frame.phi0 = 0
  · rw [build_refuses_equator params frame h0] at ok; cases ok
  refine ⟨h0, ?_⟩
  have h' : ¬ Num.eq frame.phi0 (0.0 : ℝ) := by
    simp only [num_ofScientific, lit0, num_eq]; exact h0
  unfold build at ok
  simp only [ne_eq, not_true_eq_false, ite_false, if_neg h', bind, Except.bind, pure, Except.pure] at ok
  cases ha : Gen.engine.Params.radians (α := ℝ) params "azi" with
  | error e => rw [ha] at ok; simp only at ok; cases ok
  | ok a =>
    rw [ha] at ok
    simp only [Except.ok.injEq, Option.some.injEq] at ok
    refine ⟨_, a, rfl, ok.symm, ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
    all_goals
      simp only [shiftE7]
      num_goal
      try norm_num

/-- `(0, lat_0)` goes to `(0, 0)` exactly. -/
theorem Labrd.forward_originE7 (o : Labrd ℝ) (hp : |o.p0s| < π / 2) (hs : o.c_shift = shiftE7 o) :
    Labrd.forward o 0 o.phi0 = .ok (0, 0) := by
  obtain ⟨l, u⟩ := abs_lt.mp hp
  have ht : 0 < tan (π / 4 + 1 / 2 * o.p0s) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hps : 2 * (arctan (exp (o.big_a * log (tan (π / 4 + 1 / 2 * o.phi0)) -
      1 / 2 * o.e * o.big_a * log ((1 + o.e * sin o.phi0) / (1 - o.e * sin o.phi0)) + o.c_shift)) - π / 4) = o.p0s := by
    have : o.big_a * log (tan (π / 4 + 1 / 2 * o.phi0)) -
        1 / 2 * o.e * o.big_a * log ((1 + o.e * sin o.phi0) / (1 - o.e * sin o.phi0)) + o.c_shift =
        log (tan (π / 4 + 1 / 2 * o.p0s)) := by rw [hs, shiftE7]; ring
    rw [this, exp_log ht, arctan_tan (by linarith) (by linarith)]
    ring
  unfold Labrd.forward
  num_goal
  simp only [hps, sub_self, mul_zero, zero_mul, add_zero, zero_add, sub_zero]

/-- The inverse gives `(0, 0)` back as `(0, lat_0)` exactly. -/
theorem Labrd.inverse_originE7 (o : Labrd ℝ) (hp : |o.p0s| < π / 2) (hg : |o.phi0| ≤ π / 2) (hs : o.c_shift = shiftE7 o) :
    Labrd.inverse o 0 0 = .ok (0, o.phi0) := by
  obtain ⟨l, u⟩ := abs_lt.mp hp
  have ht : 0 < tan (π / 4 + 1 / 2 * o.p0s) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hps : o.p0s - 2 * (arctan (exp (o.big_a * log (tan (π / 4 + 1 / 2 * o.phi0)) -
      1 / 2 * o.e * o.big_a * log ((1 + o.e * sin o.phi0) / (1 - o.e * sin o.phi0)) + o.c_shift)) - π / 4) = 0 := by
    have : o.big_a * log (tan (π / 4 + 1 / 2 * o.phi0)) -
        1 / 2 * o.e * o.big_a * log ((1 + o.e * sin o.phi0) / (1 - o.e * sin o.phi0)) + o.c_shift =
        log (tan (π / 4 + 1 / 2 * o.p0s)) := by rw [hs, shiftE7]; ring
    rw [this, exp_log ht, arctan_tan (by linarith) (by linarith)]
    ring
  have hr : Rs.rangeI 0 20 = #[0] ++ Rs.rangeI 1 20 := by
    simpa using LotC.rangeI_cons 0 20 (by norm_num)
  have he : |(0 : ℝ)| < EPS := by
    rw [abs_zero]; show (0 : ℝ) < 1.0e-10; norm_num
  unfold Labrd.inverse
  num_goal
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_div, neg_zero,
    show o.p0s + o.phi0 - o.p0s = o.phi0 by ring, hr, ← Array.forIn_toList, Array.toList_append,
    List.cons_append, List.nil_append, List.forIn_cons, hps, if_pos he, bind, pure, Id.run, Except.bind, Except.pure]
  exact globe.on_globe_ok hg rfl rfl

/-- The first stage of the inverse is the complex polynomial `w + c w³ + 3c² w⁵`, `c = ca - i cb`; the rest of the
inverse is that of the projection without azimuth terms. -/
theorem Labrd.inverse_correctionE7 (o : Labrd ℝ) (hc : o.cc = 3 * (o.ca * o.ca - o.cb * o.cb))
    (hd : o.cd = 6 * o.ca * o.cb) (w z : ℂ)
    (hz : z = w + (⟨o.ca, -o.cb⟩ : ℂ) * w ^ 3 + 3 * (⟨o.ca, -o.cb⟩ : ℂ) ^ 2 * w ^ 5) :
    Labrd.inverse o w.re w.im = Labrd.inverse { o with ca := 0, cb := 0, cc := 0, cd := 0 } z.re z.im := by
  have hx : w.re + (-o.ca * (3 * w.re * (w.im * w.im) - w.re * (w.re * w.re)) -
        o.cb * (w.im * (w.im * w.im) - 3 * (w.re * w.re) * w.im) +
        o.cc * (w.re * (5 * (w.im * w.im) * (w.im * w.im) + w.re * w.re * (-10 * (w.im * w.im) + w.re * w.re))) +
        o.cd * (w.im * (5 * (w.re * w.re) * (w.re * w.re) + w.im * w.im * (-10 * (w.re * w.re) + w.im * w.im)))) =
      z.re := by
    rw [hz, hc, hd]
    simp [pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  have hy : w.im + (o.cb * (3 * w.re * (w.im * w.im) - w.re * (w.re * w.re)) -
        o.ca * (w.im * (w.im * w.im) - 3 * (w.re * w.re) * w.im) -
        o.cd * (w.re * (5 * (w.im * w.im) * (w.im * w.im) + w.re * w.re * (-10 * (w.im * w.im) + w.re * w.re))) +
        o.cc * (w.im * (5 * (w.re * w.re) * (w.re * w.re) + w.im * w.im * (-10 * (w.re * w.re) + w.im * w.im)))) =
      z.im := by
    rw [hz, hc, hd]
    simp [pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  have n3 : (3.0 : ℝ) = 3 := by norm_num
  have n5 : (5.0 : ℝ) = 5 := by norm_num
  have n10 : (-10.0 : ℝ) = -10 := by norm_num
  unfold Labrd.inverse
  num_goal
  simp only [n3, n5, n10, neg_zero, zero_mul, sub_zero, add_zero, hx, hy]

/-- Round trip of the azimuth terms: the inverse applied to `w = z - c z³` (what the forward makes of `z`, see
`Labrd.cubic`) is the azimuth-free inverse at `z` shifted by a term of order `z⁷`. -/
theorem Labrd.inverse_cubicE7 (o : Labrd ℝ) (hc : o.cc = 3 * (o.ca * o.ca - o.cb * o.cb))
    (hd : o.cd = 6 * o.ca * o.cb) (z w u e : ℂ) (hu : u = (⟨o.ca, -o.cb⟩ : ℂ) * z ^ 2)
    (hw : w = z - (⟨o.ca, -o.cb⟩ : ℂ) * z ^ 3)
    (he : e = z * u ^ 3 * (-12 + 29 * u - 30 * u ^ 2 + 15 * u ^ 3 - 3 * u ^ 4)) :
    Labrd.inverse o w.re w.im =
      Labrd.inverse { o with ca := 0, cb := 0, cc := 0, cd := 0 } (z + e).re (z + e).im := by
  refine Labrd.inverse_correctionE7 o hc hd w (z + e) ?_
  rw [he, hu, hw]
  ring

end ProjModel.Gen.projections.labrd
