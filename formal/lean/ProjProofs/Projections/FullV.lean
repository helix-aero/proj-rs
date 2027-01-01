import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Sphere2
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: the spherical pseudocylindricals of `sphere2` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullV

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

private theorem from_frame (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  exact classic_frame f ha hu hv hr hg K c d phi' hx hy ok fun x y hF _ _ => hk x y hF

private theorem two_lit : (2.0 : ℝ) = 2 := by norm_num
private theorem one_lit' : (1.0 : ℝ) = 1 := by norm_num

/-- `+proj=kav5` from the parameters. -/
theorem kav5_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "kav5" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 1.35439 / 1.50488, c_y := 1.50488, c_p := 1.0 / 1.35439, tan_mode := false }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Sts.round_trip { c_x := 1.35439 / 1.50488, c_y := 1.50488, c_p := 1.0 / 1.35439, tan_mode := false } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=qua_aut` from the parameters. -/
theorem qua_aut_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "qua_aut" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := false }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Sts.round_trip { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := false } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=fouc` from the parameters. -/
theorem fouc_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "fouc" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := true }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Sts.round_trip { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := true } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=mbt_s` from the parameters. -/
theorem mbt_s_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "mbt_s" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 1.36509 / 1.48875, c_y := 1.48875, c_p := 1.0 / 1.36509, tan_mode := false }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Sts.round_trip { c_x := 1.36509 / 1.48875, c_y := 1.48875, c_p := 1.0 / 1.36509, tan_mode := false } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=tobmerc` from the parameters. -/
theorem tobmerc_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "tobmerc" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Tobmerc.toKernel { k0 := f.k0 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Tobmerc.round_trip { k0 := f.k0 } _ _ x y (ne_of_gt (Gen.engine.Frame.from_params_sound params f hf).2.1) hF

/-- `+proj=mbtfpp` from the parameters. -/
theorem mbtfpp_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "mbtfpp" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Mbtfpp.toKernel sphere2.Mbtfpp.mk) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Mbtfpp.round_trip sphere2.Mbtfpp.mk _ _ x y hy hF

/-- `+proj=times` from the parameters. -/
theorem times_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "times" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Times.toKernel sphere2.Times.mk) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Times.round_trip sphere2.Times.mk _ _ x y (lt_of_le_of_lt hy (by linarith [pi_pos])) hF

/-- `+proj=putp3` from the parameters. -/
theorem putp3_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp3" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : 1 - (4.0 * 0.1013211836 : ℝ) * c.y ^ 2 ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp3.toKernel { a := 4.0 * 0.1013211836 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Putp3.round_trip { a := 4.0 * 0.1013211836 } _ _ x y hr hF

/-- `+proj=putp3p` from the parameters. -/
theorem putp3p_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp3p" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : 1 - (2.0 * 0.1013211836 : ℝ) * c.y ^ 2 ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp3.toKernel { a := 2.0 * 0.1013211836 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Putp3.round_trip { a := 2.0 * 0.1013211836 } _ _ x y hr hF

/-- `+proj=putp5` from the parameters. -/
theorem putp5_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp5" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : (2.0 : ℝ) - 1.0 * √(1 + 1.2158542 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp5.toKernel { a := 2.0, b := 1.0 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Putp5.round_trip { a := 2.0, b := 1.0 } _ _ x y hr hF

/-- `+proj=putp5p` from the parameters. -/
theorem putp5p_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp5p" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : (1.5 : ℝ) - 0.5 * √(1 + 1.2158542 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp5.toKernel { a := 1.5, b := 0.5 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Putp5.round_trip { a := 1.5, b := 0.5 } _ _ x y hr hF

/-- `+proj=wag1` from the parameters. -/
theorem wag1_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "wag1" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (hc : (sphere2.URMFPS_CY : ℝ) / 0.8660254037844386467637231707 ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Urmfps.toKernel { n := 0.8660254037844386467637231707, c_y := sphere2.URMFPS_CY / 0.8660254037844386467637231707 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact sphere2.Urmfps.round_trip { n := 0.8660254037844386467637231707, c_y := sphere2.URMFPS_CY / 0.8660254037844386467637231707 } _ _ x y (by norm_num) (by norm_num) hc hp hF

/-- `+proj=hammer` with the default `W` and `M`, up to `1e-10` radian from the poles. -/
theorem hammer_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "hammer" params f = .ok (some st))
    (nW : Gen.engine.Params.flag (α := ℝ) params "W" = false) (nM : Gen.engine.Params.flag (α := ℝ) params "M" = false)
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (h1 : |lamOf f c.x| ≤ π) (h2 : 1.0e-10 ≤ cos c.y)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere2.Hammer.toKernel { w := 0.5, m := 1.0 / 0.5, rm := 1.0 / 1.0 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq, nW, nM, Bool.false_eq_true, ite_false] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  have hw : |lamOf f c.x * 0.5| < π := by
    rw [abs_mul, show |(0.5 : ℝ)| = 1 / 2 by norm_num [abs_of_pos]]
    linarith [pi_pos]
  exact sphere2.Hammer.round_trip { w := 0.5, m := 1.0 / 0.5, rm := 1.0 / 1.0 } _ _ x y (by norm_num) (by norm_num)
    (by norm_num) hp hw h1 h2 hF

end ProjModel.Gen.projections.FullV
