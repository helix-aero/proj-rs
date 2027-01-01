import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Ellip
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.ellip.s02
import ProjModel.Gen.engine.s03

/-! # Final round trip of `somerc` (the Swiss oblique Mercator) -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.ellip

open Real LemmasB

theorem aasin_inside (v : ℝ) (h : |v| < 1) : Gen.projmath.aasin v = .ok (arcsin v) := by
  unfold Gen.projmath.aasin Gen.projmath.ONE_TOL
  num_goal
  have h1 : ¬ (1 : ℝ) ≤ |v| := not_le.mpr h
  rw [if_neg h1]

/-- A successful `+proj=somerc` with the origin away from the poles has `c` and `kr` nonzero and a unit rotation. -/
theorem somerc_built (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (es0 : 0 ≤ f.earth.es) (es1 : f.earth.es < 1) (e0 : 0 ≤ f.earth.e) (e1 : f.earth.e < 1) (hk : 0 < f.k0)
    (hp : |f.phi0| < π / 2) (hb : build "somerc" params f = .ok (some st)) :
    ∃ o : Somerc ℝ, st = Gen.engine.classic_step_batch f (Somerc.toKernel o) default ∧ o.c ≠ 0 ∧ o.kr ≠ 0 ∧
      o.sinp0 ^ 2 + o.cosp0 ^ 2 = 1 := by
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  have hcos : 0 < cos f.phi0 := cos_pos_of_mem_Ioo ⟨(abs_lt.mp hp).1, (abs_lt.mp hp).2⟩
  have hsin : |sin f.phi0| < 1 := by
    have := sin_sq_add_cos_sq f.phi0
    have h2 : sin f.phi0 ^ 2 < 1 := by nlinarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hC : (1 : ℝ) ≤ 1 + f.earth.es * cos f.phi0 ^ 2 * cos f.phi0 ^ 2 * (1 / (1 - f.earth.es)) := by
    have : 0 ≤ f.earth.es * cos f.phi0 ^ 2 * cos f.phi0 ^ 2 * (1 / (1 - f.earth.es)) :=
      mul_nonneg (mul_nonneg (mul_nonneg es0 (sq_nonneg _)) (sq_nonneg _)) (one_div_nonneg.mpr (by linarith))
    linarith
  set c := √(1 + f.earth.es * cos f.phi0 ^ 2 * cos f.phi0 ^ 2 * (1 / (1 - f.earth.es))) with hc
  have hc1 : 1 ≤ c := by rw [hc]; exact Real.one_le_sqrt.mpr hC
  have hsp : |sin f.phi0 / c| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < c), div_lt_one (by linarith)]
    linarith
  have hsp' : |sin f.phi0 * f.earth.e| < 1 := by
    rw [abs_mul, abs_of_nonneg e0]
    nlinarith [abs_nonneg (sin f.phi0)]
  unfold build at hb
  simp only [bind, Except.bind, pure, Except.pure, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.e',
    Gen.ellipsoid.Ellipsoid.one_es, asin_or] at hb
  num_at hb
  try simp only [o1, zpow_ofNat] at hb
  rw [aasin_inside _ (show |sin f.phi0 /
    √(1 + f.earth.es * cos f.phi0 ^ 2 * cos f.phi0 ^ 2 * (1 / (1 - f.earth.es)))| < 1 from hsp)] at hb
  simp only [Except.mapError] at hb
  cases hb
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · dsimp only; linarith
  · dsimp only
    have h2 : (sin f.phi0 * f.earth.e) ^ 2 < 1 := by
      have := abs_lt.mp hsp'
      nlinarith
    exact ne_of_gt (div_pos (mul_pos hk (sqrt_pos.mpr (by linarith))) (by nlinarith))
  · dsimp only
    obtain ⟨l, u⟩ := abs_lt.mp hsp
    rw [cos_arcsin, sq_sqrt (by nlinarith)]
    ring

end ProjModel.Gen.projections.ellip

namespace ProjModel.Gen.projections.FullS

open Real LemmasB LotC

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame with consistent units and no `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_frame (f : Gen.engine.Frame ℝ) (ha : f.earth.a * f.earth.ra = 1)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f (lamOf f c.x) c.y =
      (if f.over = true then lamOf f c.x + f.from_greenwich + f.lam0
        else Gen.angle.adjlon (lamOf f c.x + f.from_greenwich + f.lam0), c.y) := by
    unfold Gen.engine.finish_angular
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  change Gen.engine.Classic.forward ⟨f, K, none⟩ c = .ok d at ok
  show Gen.engine.Classic.inverse ⟨f, K, none⟩ d = _
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : K.forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    have hI := hk x y hF (cancel x f.x0).symm (cancel y f.y0).symm
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', cancel, hI, hg, num_add, bind, Except.bind, pure, Except.pure]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    obtain ⟨X, Y, z, t⟩ := c
    simp only at b1 hz ⊢
    cases ho : f.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true,
      ite_false] at b1 ⊢ <;> simp only [b1, hz]


/-- `+proj=somerc` from the parameters: when the inverse of the kernel answers, the step gives back the longitude and
height exactly, and the latitude is one Newton step under `1e-10` past a point of the same isometric latitude. -/
theorem somerc_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ellip.build "somerc" params f = .ok (some st))
    (hp : |f.phi0| < π / 2) (hg : f.geoc = false) :
    ∃ o : ellip.Somerc ℝ, st = Gen.engine.classic_step_batch f (ellip.Somerc.toKernel o) default ∧
      ∀ (c d : Gen.engine.Coord ℝ) (lam' phi' : ℝ), |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 →
      -π < o.c * lamOf f c.x ∧ o.c * lamOf f c.x ≤ π →
      |o.cosp0 * sin (2 * arctan (exp (o.c * ellip.iso o.e o.hlf_e c.y + o.k)) - π / 2) -
        o.sinp0 * cos (2 * arctan (exp (o.c * ellip.iso o.e o.hlf_e c.y + o.k)) - π / 2) * cos (o.c * lamOf f c.x)| < 1 →
      st.forward c = .ok d →
      ellip.Somerc.inverse o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra) =
        .ok (lam', phi') →
      st.inverse d = .ok { c with y := phi' } ∧ ∃ z, |phi' - z| < 1.0e-10 ∧
        |(ellip.iso o.e o.hlf_e z - ellip.iso o.e o.hlf_e c.y) *
          (1 - o.e * sin z * (o.e * sin z)) * cos z * o.rone_es| < 1.0e-10 := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  obtain ⟨o, rfl, hc, hkr, hrot⟩ := ellip.somerc_built params f st es0 es1 v.e0 v.e1 hk hp hb
  refine ⟨o, rfl, fun c d lam' phi' hx hy hl front ok inv => ?_⟩
  have main : ∀ x y, ellip.Somerc.forward o (lamOf f c.x) c.y = .ok (x, y) →
      x = (f.to_meter * d.x - f.x0) * f.earth.ra → y = (f.to_meter * d.y - f.y0) * f.earth.ra →
      ellip.Somerc.inverse o x y = .ok (lamOf f c.x, phi') ∧ ∃ z, |phi' - z| < 1.0e-10 ∧
        |(ellip.iso o.e o.hlf_e z - ellip.iso o.e o.hlf_e c.y) *
          (1 - o.e * sin z * (o.e * sin z)) * cos z * o.rone_es| < 1.0e-10 := by
    intro x y hF ex ey
    have inv' : ellip.Somerc.inverse o x y = .ok (lam', phi') := by rw [ex, ey]; exact inv
    obtain ⟨e1, rest⟩ := ellip.Somerc.round_trip o _ _ x y lam' phi' hc hkr hrot hl hF front inv'
    exact ⟨by rw [inv', e1], rest⟩
  have ok2 : Gen.engine.Classic.forward ⟨f, ellip.Somerc.toKernel o, none⟩ c = .ok d := ok
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hrun hg hx'.le hy
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (ellip.Somerc.toKernel o).forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok2
    have xy : x = (f.to_meter * d.x - f.x0) * f.earth.ra ∧ y = (f.to_meter * d.y - f.y0) * f.earth.ra := by
      cases ok2
      have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
      have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
        intro w off
        rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
      exact ⟨(cancel x f.x0).symm, (cancel y f.y0).symm⟩
    obtain ⟨hI, rest⟩ := main x y hF xy.1 xy.2
    refine ⟨?_, rest⟩
    refine classic_frame f ha hu hv hrun hg _ c d phi' hx hy ok fun x' y' hF' ex' ey' => ?_
    rw [show x' = x by rw [ex', xy.1], show y' = y by rw [ey', xy.2]]
    exact hI

end ProjModel.Gen.projections.FullS
