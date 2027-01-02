import ProjProofs.Core.RoundTripBounds
import ProjProofs.Core.ProjmathSeries
import ProjProofs.Core.TmercMeridian
import ProjProofs.Projections.PaAeqdEll
import ProjProofs.Projections.Z4Azimuthal
import ProjProofs.Projections.Z6Answer

/-! # `aeqd` on an ellipsoid, there and back, for every longitude -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.Gen.projections

open Real LemmasB LotC Gen.projmath

private theorem gentle_phi_to_mu {n : ℝ} (hn : |n| ≤ 1 / 100) : Gentle ((auxlat_coeffs n .Geographic .Rectifying).getD default) := by
  rw [phi_to_mu, Option.getD_some]
  have f1 := coef_bound [(-48, 0, 0), (18, 2, 0), (-3, 4, 0)] 32 (by norm_num) ((151 / 100)) (by decide +kernel) hn (n ^ 1 * ((-(3 / 2)) + n ^ 2 * ((9 / 16) + n ^ 2 * (-(3 / 32))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := coef_bound [(1920, 0, 0), (-960, 2, 0), (135, 4, 0)] 2048 (by norm_num) ((47 / 50)) (by decide +kernel) hn (n ^ 2 * ((15 / 16) + n ^ 2 * ((-(15 / 32)) + n ^ 2 * (135 / 2048)))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := coef_bound [(-560, 0, 0), (315, 2, 0)] 768 (by norm_num) ((73 / 100)) (by decide +kernel) hn (n ^ 3 * ((-(35 / 48)) + n ^ 2 * (105 / 256))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := coef_bound [(315, 0, 0), (-189, 2, 0)] 512 (by norm_num) ((31 / 50)) (by decide +kernel) hn (n ^ 4 * ((315 / 512) + n ^ 2 * (-(189 / 512)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := coef_bound [(-693, 0, 0)] 1280 (by norm_num) ((11 / 20)) (by decide +kernel) hn (n ^ 5 * (-(693 / 1280))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := coef_bound [(1001, 0, 0)] 2048 (by norm_num) ((49 / 100)) (by decide +kernel) hn (n ^ 6 * (1001 / 2048)) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  push_cast at f1 f2 f3 f4 f5 f6
  have pw : ∀ k : ℕ, |n| ^ k ≤ (1 / 100) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hn k
  have p1 := pw 1
  have p2 := pw 2
  have p3 := pw 3
  have p4 := pw 4
  have p5 := pw 5
  have p6 := pw 6
  norm_num only at p1 p2 p3 p4 p5 p6
  exact gentle_six _ _ _ _ _ _ (by linarith)

/-- Toward the north, the arc of meridian grows. -/
theorem z6_meridian_grows {n : ℝ} (hn : |n| ≤ 1 / 100) {p q : ℝ} (h : p ≤ q) :
    Meridian.forward (Meridian.new n) p ≤ Meridian.forward (Meridian.new n) q := by
  have hb := abs_le.mp hn
  have h1 : 0 < 1 + n := by linarith
  have g := (gentle_phi_to_mu hn).slope q p
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at g
  have hr : 0 < rectifying_radius n := by rw [rectifying_radius_eq]; positivity
  unfold Meridian.forward Meridian.new
  num_goal
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  linarith [(abs_le.mp g).1]

/-- What `build` stores on an ellipsoid without `+guam`. -/
theorem z6_aeqd_build (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false) (hb : aeqd.build "aeqd" params f = .ok (some st))
    (hes : f.earth.es ≠ 0) (hp : |f.phi0| ≤ π / 2) :
    ∃ o : aeqd.Aeqd ℝ, st = Gen.engine.classic_step f (aeqd.Aeqd.toKernel o) ∧ o.guam = false ∧ o.phi0 = f.phi0 ∧
      (f.phi0 = π / 2 → o.mode = .North ∧ o.geodesic = none ∧ o.meridian = some (Meridian.new f.earth.n') ∧
        o.mp = Meridian.forward (Meridian.new f.earth.n') (π / 2)) ∧
      (f.phi0 = -(π / 2) → o.mode = .South ∧ o.geodesic = none ∧ o.meridian = some (Meridian.new f.earth.n') ∧
        o.mp = Meridian.forward (Meridian.new f.earth.n') (-(π / 2))) ∧
      (1e-10 ≤ |(|f.phi0| - π / 2)| → o.geodesic = some (Gen.geodesic.Geodesic.unit (Gen.ellipsoid.Ellipsoid.flattening f.earth))) := by
  have pos : (0 : ℝ) < π / 2 := by positivity
  have z : ¬ f.earth.es' = (0 : ℝ) := hes
  unfold aeqd.build at hb
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, hgu, bind, Except.bind, pure, Except.pure, Bool.false_and] at hb
  num_at hb
  simp only [show (0.0 : ℝ) = 0 by norm_num, aeqd.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real, z, not_false_eq_true,
    Bool.false_eq_true, and_self, true_and, ite_false] at hb
  simp only [Except.ok.injEq, Option.some.injEq] at hb
  by_cases hpole : |(|f.phi0|) - π / 2| < 1e-10
  · by_cases hs : f.phi0 < 0
    · simp only [if_pos hpole, if_pos hs] at hb
      refine ⟨_, hb.symm, rfl, rfl, fun h => ?_, fun h => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd hpole (not_lt.mpr h)⟩
      rw [h] at hs; linarith
    · simp only [if_pos hpole, if_neg hs] at hb
      refine ⟨_, hb.symm, rfl, rfl, fun h => ⟨rfl, rfl, rfl, rfl⟩, fun h => ?_, fun h => absurd hpole (not_lt.mpr h)⟩
      rw [h] at hs; linarith
  · have n1 : f.phi0 = π / 2 → False := fun h => hpole (by rw [h, abs_of_pos pos, sub_self, abs_zero]; norm_num)
    have n2 : f.phi0 = -(π / 2) → False := fun h => hpole (by rw [h, abs_neg, abs_of_pos pos, sub_self, abs_zero]; norm_num)
    by_cases he : |f.phi0| < 1e-10
    · simp only [if_neg hpole, if_pos he] at hb
      exact ⟨_, hb.symm, rfl, rfl, fun h => (n1 h).elim, fun h => (n2 h).elim, fun _ => rfl⟩
    · simp only [if_neg hpole, if_neg he] at hb
      exact ⟨_, hb.symm, rfl, rfl, fun h => (n1 h).elim, fun h => (n2 h).elim, fun _ => rfl⟩

/-- `+proj=aeqd +lat_0=±90` on an ellipsoid, without `+guam`, `|n| ≤ 1/100`, for every accepted longitude: a place at least `1e-10` half-axes from the pole on
the map comes back, longitude, height and time exactly, latitude within `3500 |n|^7` rad (`2e-16` rad on the Earth). -/
theorem z6_aeqd_polar (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (hn : |f.earth.n'| ≤ 1 / 100) (hg : f.geoc = false)
    (pole : f.phi0 = π / 2 ∨ f.phi0 = -(π / 2)) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hl : Z4Half f c.x)
    (far : 1.0e-10 ≤ √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : ∃ phi', Z3Comes st f c d phi' ∧ |phi' - c.y| ≤ 3500 * |f.earth.n'| ^ 7 := by
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, gu, ph, hN, hS, -⟩ := z6_aeqd_build params f st hgu hb hes hp
  have hy' := abs_le.mp hy
  refine z4_turns f (by rw [mul_comm]; exact v.ra) hu hv hr hg _ c d _ hy hl (fun l i => ?_) ok fun l x y _ h1 h2 hF ex ey => ?_
  · show aeqd.Aeqd.forward o _ _ = aeqd.Aeqd.forward o _ _
    rcases pole with h | h
    · simp only [aeqd.Aeqd.forward, (hN h).2.1, (hN h).2.2.1, gu, num_sin, num_cos, Bool.false_eq_true, if_false, Option.isNone_some, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    · simp only [aeqd.Aeqd.forward, (hS h).2.1, (hS h).2.2.1, gu, num_sin, num_cos, Bool.false_eq_true, if_false, Option.isNone_some, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ⟨Meridian.inverse (Meridian.new f.earth.n') (Meridian.forward (Meridian.new f.earth.n') c.y), ?_, Meridian.round_trip hn c.y⟩
  have far' : (1e-10 : ℝ) ≤ √(x ^ 2 + y ^ 2) := by rw [ex, ey]; norm_num at far ⊢; exact far
  have hF' : aeqd.Aeqd.forward o l c.y = .ok (x, y) := hF
  show aeqd.Aeqd.inverse o x y = _
  rcases pole with h | h
  · obtain ⟨m, g, me, mp⟩ := hN h
    have up := z6_meridian_grows hn hy'.2
    obtain ⟨r, hr'⟩ : ∃ r, r = Meridian.forward (Meridian.new f.earth.n') (π / 2) - Meridian.forward (Meridian.new f.earth.n') c.y := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr']; linarith
    unfold aeqd.Aeqd.forward at hF'
    simp only [m, g, me, mp, gu] at hF'
    num_at hF'
    simp only [Option.isNone_some, Option.getD_some, if_true, if_false, Bool.false_eq_true, ← hr', abs_of_nonneg r0, Except.ok.injEq, Prod.mk.injEq] at hF'
    have dist : √(x ^ 2 + y ^ 2) = r := by
      rw [← hF'.1, ← hF'.2, show (r * sin l) ^ 2 + (r * -cos l) ^ 2 = r ^ 2 by linear_combination r ^ 2 * sin_sq_add_cos_sq l, sqrt_sq r0]
    rw [dist] at far'
    have rpos : 0 < r := lt_of_lt_of_le (by norm_num) far'
    have arg : Complex.arg ⟨-y, x⟩ = l := arg_of (r := r) rpos (by rw [← hF'.2]; ring) hF'.1.symm h1 h2
    unfold aeqd.Aeqd.inverse
    simp only [m, g, me, mp, gu]
    num_goal
    simp only [Option.isNone_some, Option.getD_some, if_true, if_false, Bool.false_eq_true, dist, aeqd.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num,
      not_lt.mpr far', arg]
    rw [hr', sub_sub_cancel]
  · obtain ⟨m, g, me, mp⟩ := hS h
    have up := z6_meridian_grows hn hy'.1
    obtain ⟨r, hr'⟩ : ∃ r, r = Meridian.forward (Meridian.new f.earth.n') c.y - Meridian.forward (Meridian.new f.earth.n') (-(π / 2)) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr']; linarith
    have ab : |Meridian.forward (Meridian.new f.earth.n') (-(π / 2)) - Meridian.forward (Meridian.new f.earth.n') c.y| = r := by
      rw [abs_sub_comm, ← hr', abs_of_nonneg r0]
    unfold aeqd.Aeqd.forward at hF'
    simp only [m, g, me, mp, gu] at hF'
    num_at hF'
    simp only [Option.isNone_some, Option.getD_some, if_true, if_false, Bool.false_eq_true, reduceCtorEq, ab, Except.ok.injEq, Prod.mk.injEq] at hF'
    have dist : √(x ^ 2 + y ^ 2) = r := by
      rw [← hF'.1, ← hF'.2, show (r * sin l) ^ 2 + (r * cos l) ^ 2 = r ^ 2 by linear_combination r ^ 2 * sin_sq_add_cos_sq l, sqrt_sq r0]
    rw [dist] at far'
    have rpos : 0 < r := lt_of_lt_of_le (by norm_num) far'
    have arg : Complex.arg ⟨y, x⟩ = l := arg_of (r := r) rpos hF'.2.symm hF'.1.symm h1 h2
    unfold aeqd.Aeqd.inverse
    simp only [m, g, me, mp, gu]
    num_goal
    simp only [Option.isNone_some, Option.getD_some, if_true, if_false, Bool.false_eq_true, reduceCtorEq, dist, aeqd.EPS10,
      show (1.0e-10 : ℝ) = 1e-10 by norm_num, not_lt.mpr far', arg]
    rw [hr', add_sub_cancel]

/-- `+proj=aeqd` on an ellipsoid, without `+guam`, `+lat_0` off the poles, for every accepted longitude: the map adds nothing to the errors of the two
geodesic problems. When the inverse problem gives `(s, az)` for a place and the direct problem answers `(la, lo)` for `(s, az)`, the place comes back at the
latitude `la` and, up to whole turns, as far in longitude from where it was as `lo` is from the longitude that was asked. -/
theorem z6_aeqd_geodesic (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (hg : f.geoc = false) (ob : 1e-10 ≤ |(|f.phi0| - π / 2)|)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (s az la lo : ℝ)
    (far : ¬ (|z3_lam f c.x| < aeqd.EPS10 ∧ |c.y - f.phi0| < aeqd.EPS10)) (hs : aeqd.EPS10 ≤ s) (ha : Gen.geodesic.radians az ∈ Set.Ioc (-π) π)
    (there : Gen.geodesic.Geodesic.inverse (Gen.geodesic.Geodesic.unit (Gen.ellipsoid.Ellipsoid.flattening f.earth)) (Gen.geodesic.degrees f.phi0) 0
      (Gen.geodesic.degrees c.y) (Gen.geodesic.degrees (z3_lam f c.x)) = (s, az))
    (again : Gen.geodesic.Geodesic.direct (Gen.geodesic.Geodesic.unit (Gen.ellipsoid.Ellipsoid.flattening f.earth)) (Gen.geodesic.degrees f.phi0) 0 az s =
      (la, lo)) (ok : st.forward c = .ok d) :
    ∃ (x' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := Gen.geodesic.radians la } ∧
      x' - (c.x + 2 * π * k) = Gen.geodesic.radians lo - z3_lam f c.x ∧ (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12) := by
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, gu, ph, -, -, hG⟩ := z6_aeqd_build params f st hgu hb hes hp
  have g := hG ob
  rw [← ph] at far there again
  refine z6_back f (by rw [mul_comm]; exact v.ra) hu hv hr hg _ c d hy ok _ _ fun x y hF => ?_
  have hE : (0 : ℝ) < aeqd.EPS10 := by unfold aeqd.EPS10; norm_num
  have s0 : 0 < s := lt_of_lt_of_le hE hs
  have hF' : aeqd.Aeqd.forward_geodesic o (Gen.geodesic.Geodesic.unit (Gen.ellipsoid.Ellipsoid.flattening f.earth)) (z3_lam f c.x) c.y = .ok (x, y) := by
    have : aeqd.Aeqd.forward o (z3_lam f c.x) c.y = .ok (x, y) := hF
    unfold aeqd.Aeqd.forward at this
    simp only [g, bind, Except.bind, pure, Except.pure] at this
    exact this
  obtain ⟨x', y', ok', h1, h2, h3⟩ := aeqd.Aeqd.pa_forward_geodesic o _ (z3_lam f c.x) c.y s az far there
  rw [hF'] at ok'
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok'
  obtain ⟨rfl, rfl⟩ := ok'
  have rad : √(x ^ 2 + y ^ 2) = s := by rw [h1, sqrt_sq s0.le]
  have arg : Complex.arg ⟨y, x⟩ = Gen.geodesic.radians az := arg_of s0 h3 h2 ha.1 ha.2
  have back : aeqd.Aeqd.inverse_geodesic o (Gen.geodesic.Geodesic.unit (Gen.ellipsoid.Ellipsoid.flattening f.earth)) x y =
      .ok (Gen.geodesic.radians lo, Gen.geodesic.radians la) := by
    unfold aeqd.Aeqd.inverse_geodesic
    num_goal
    rw [rad, ite_eq_right (not_lt.mpr hs), arg, PaAeqd.deg_rad]
    have z : (0.0 : ℝ) = 0 := by norm_num
    simp only [z, again]
  show aeqd.Aeqd.inverse o x y = _
  unfold aeqd.Aeqd.inverse
  simp only [g, back, bind, Except.bind, pure, Except.pure]

end ProjModel.Gen.projections
