import ProjProofs.Projections.GlobeMeridian
import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Sphere2
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.projections.sphere3.s02
import ProjModel.Gen.projections.ccon.s02
import ProjModel.Gen.projections.geos.s02
import ProjProofs.Projections.Eqc
import ProjModel.Gen.projections.eqc.s02
import ProjModel.Gen.projections.cea.s02
import ProjProofs.Projections.Z3Kernel

/-! # Spherical projections and `eqc`, there and back

Each from its parameters: any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`, no `+geoc`. `Z3Comes` says what comes back, for every
longitude up to 10 rad, the edge of its turn included. -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

section

open Real LemmasB LotC

/-- `+proj=kav5` from the parameters. -/
theorem z3_kav5 (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "kav5" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 1.35439 / 1.50488, c_y := 1.50488, c_p := 1.0 / 1.35439, tan_mode := false }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Sts.round_trip { c_x := 1.35439 / 1.50488, c_y := 1.50488, c_p := 1.0 / 1.35439, tan_mode := false } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=qua_aut` from the parameters. -/
theorem z3_qua_aut (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "qua_aut" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := false }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Sts.round_trip { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := false } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=fouc` from the parameters. -/
theorem z3_fouc (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "fouc" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := true }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Sts.round_trip { c_x := 2.0 / 2.0, c_y := 2.0, c_p := 1.0 / 2.0, tan_mode := true } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=mbt_s` from the parameters. -/
theorem z3_mbt_s (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "mbt_s" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Sts.toKernel { c_x := 1.36509 / 1.48875, c_y := 1.48875, c_p := 1.0 / 1.36509, tan_mode := false }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Sts.round_trip { c_x := 1.36509 / 1.48875, c_y := 1.48875, c_p := 1.0 / 1.36509, tan_mode := false } _ _ x y (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hF

/-- `+proj=tobmerc` from the parameters. -/
theorem z3_tobmerc (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "tobmerc" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Tobmerc.toKernel { k0 := f.k0 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Tobmerc.round_trip { k0 := f.k0 } _ _ x y (ne_of_gt (Gen.engine.Frame.from_params_sound params f hf).2.1) hF

/-- `+proj=mbtfpp` from the parameters. -/
theorem z3_mbtfpp (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "mbtfpp" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Mbtfpp.toKernel sphere2.Mbtfpp.mk) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Mbtfpp.round_trip sphere2.Mbtfpp.mk _ _ x y hy hF

/-- `+proj=times` from the parameters. -/
theorem z3_times (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "times" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Times.toKernel sphere2.Times.mk) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Times.round_trip sphere2.Times.mk _ _ x y hy hF

/-- `+proj=putp3` from the parameters. -/
theorem z3_putp3 (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp3" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (hr : 1 - (4.0 * 0.1013211836 : ℝ) * c.y ^ 2 ≠ 0)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp3.toKernel { a := 4.0 * 0.1013211836 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Putp3.round_trip { a := 4.0 * 0.1013211836 } _ _ x y hr hy hF

/-- `+proj=putp3p` from the parameters. -/
theorem z3_putp3p (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp3p" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (hr : 1 - (2.0 * 0.1013211836 : ℝ) * c.y ^ 2 ≠ 0)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp3.toKernel { a := 2.0 * 0.1013211836 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Putp3.round_trip { a := 2.0 * 0.1013211836 } _ _ x y hr hy hF

/-- `+proj=putp5` from the parameters. -/
theorem z3_putp5 (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp5" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (hr : (2.0 : ℝ) - 1.0 * √(1 + 1.2158542 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp5.toKernel { a := 2.0, b := 1.0 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Putp5.round_trip { a := 2.0, b := 1.0 } _ _ x y hr hy hF

/-- `+proj=putp5p` from the parameters. -/
theorem z3_putp5p (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "putp5p" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (hr : (1.5 : ℝ) - 0.5 * √(1 + 1.2158542 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Putp5.toKernel { a := 1.5, b := 0.5 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Putp5.round_trip { a := 1.5, b := 0.5 } _ _ x y hr hy hF

/-- `+proj=wag1` from the parameters. -/
theorem z3_wag1 (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "wag1" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (hc : (sphere2.URMFPS_CY : ℝ) / 0.8660254037844386467637231707 ≠ 0)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Urmfps.toKernel { n := 0.8660254037844386467637231707, c_y := sphere2.URMFPS_CY / 0.8660254037844386467637231707 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact sphere2.Urmfps.round_trip { n := 0.8660254037844386467637231707, c_y := sphere2.URMFPS_CY / 0.8660254037844386467637231707 } _ _ x y (by norm_num) (by norm_num) hc hp hF

/-- `+proj=hammer` with the default `W` and `M`, up to `1e-10` radian from the poles. -/
theorem z3_hammer (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "hammer" params f = .ok (some st))
    (nW : Gen.engine.Params.flag (α := ℝ) params "W" = false) (nM : Gen.engine.Params.flag (α := ℝ) params "M" = false)
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (h1 : |z3_lam f c.x| ≤ π) (h2 : 1.0e-10 ≤ cos c.y)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere2.Hammer.toKernel { w := 0.5, m := 1.0 / 0.5, rm := 1.0 / 1.0 }) := by
    unfold sphere2.build at hb
    simp only [sphere2.sts, sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq, nW, nM, Bool.false_eq_true, ite_false] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  have hw : |z3_lam f c.x * 0.5| < π := by
    rw [abs_mul, show |(0.5 : ℝ)| = 1 / 2 by norm_num [abs_of_pos]]
    linarith [pi_pos]
  exact sphere2.Hammer.round_trip { w := 0.5, m := 1.0 / 0.5, rm := 1.0 / 1.0 } _ _ x y (by norm_num) (by norm_num)
    (by norm_num) hp hw h1 h2 hF

end

section

open Real LemmasB LotC

/-- `+proj=urmfps +n=…` from the parameters. -/
theorem z3_urmfps (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (n : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.number params "n" = .ok n)
    (hb : sphere2.build "urmfps" params f = .ok (some st)) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ)
    (hy : |c.y| < π / 2) (hc : (sphere2.URMFPS_CY : ℝ) / n.getD 0 ≠ 0)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  have key : st = Gen.engine.classic_step f (sphere2.Urmfps.toKernel
      { n := n.getD 0.0, c_y := sphere2.URMFPS_CY / n.getD 0.0 }) ∧ 0 < n.getD 0.0 ∧ n.getD 0.0 ≤ 1.0 := by
    unfold sphere2.build at hb
    simp only [sphere2.step, hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
    split at hb
    · cases hb
    rw [ite_eq_iff] at hb
    rcases hb with ⟨-, h⟩ | ⟨hn, h⟩
    · cases h
    cases h
    rw [not_or, not_le, gt_iff_lt, not_lt] at hn
    exact ⟨rfl, by have := hn.1; rwa [o0] at this ⊢, hn.2⟩
  obtain ⟨rfl, hn0, hn1⟩ := key
  rw [o0] at hn0 hn1 ok ⊢
  rw [o1] at hn1
  refine z3_full params f hf hg _ c d c.y hy.le ok fun x y hF _ _ => ?_
  exact sphere2.Urmfps.round_trip { n := n.getD 0, c_y := sphere2.URMFPS_CY / n.getD 0 } _ _ x y hn0 hn1 hc hy hF

/-- `+proj=eck6` from the parameters: longitude and height exactly, latitude within `3e-7`, unless the point is the
one the inverse sends to a pole. -/
theorem z3_eck6 (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "eck6" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d)
    (np : (1.0 : ℝ) + cos ((f.to_meter * d.y - f.y0) * f.earth.ra / √((1.0 + 1.0) / 2.570796326794896619231321691)) ≠ 0) :
    ∃ phi', Z3Comes st f c d (phi') ∧ |phi' - c.y| ≤ 3e-7 := by
  set cy : ℝ := √((1.0 + 1.0) / 2.570796326794896619231321691) with hcy
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  have hcy0 : 0 < cy := by rw [hcy]; exact sqrt_pos.mpr (by norm_num)
  have e : st = Gen.engine.classic_step f
      (sphere2.GnSinu.toKernel ⟨.Sphere 1.0 2.570796326794896619231321691 (cy / (1.0 + 1.0)) cy⟩) := by
    unfold sphere2.build at hb
    simp only [sphere2.step, sphere2.gn_sphere, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb, hcy]
    rfl
  subst e
  have hm : (0 : ℝ) < 1.0 := by norm_num
  have hn : (1 : ℝ) ≤ 2.570796326794896619231321691 := by norm_num
  have hxx : cy / (1.0 + 1.0) ≠ 0 := ne_of_gt (div_pos hcy0 (by norm_num))
  have ok2 := ok
  obtain ⟨v, -, -, -, hu, -, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (z3_lam f c.x, c.y) :=
    z3_entered hrun hg hy ok
  change Gen.engine.Classic.forward ⟨f, sphere2.GnSinu.toKernel ⟨.Sphere 1.0 2.570796326794896619231321691 (cy / (1.0 + 1.0)) cy⟩, none⟩ c
    = .ok d at ok2
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (sphere2.GnSinu.toKernel ⟨.Sphere 1.0 2.570796326794896619231321691 (cy / (1.0 + 1.0)) cy⟩).forward (z3_lam f c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok2
    have ey : y = (f.to_meter * d.y - f.y0) * f.earth.ra := by
      cases ok2
      have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
      have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
      show y = (f.to_meter * (f.fr_meter * (f.earth.a * y + f.y0)) - f.y0) * f.earth.ra
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    rcases sphere2.GnSinu.round_trip 1.0 2.570796326794896619231321691 _ cy _ _ x y hm hn hxx (ne_of_gt hcy0) hy hF with h | ⟨phi', hI, hb', -⟩
    · exact absurd (by rw [← ey]; exact h) np
    refine ⟨phi', ?_, hb'⟩
    refine z3_full params f hf hg _ c d phi' hy ok fun x' y' hF' _ _ => ?_
    rw [hF] at hF'
    cases hF'
    exact hI

/-- `+proj=mbtfps` from the parameters: longitude and height exactly, latitude within `3e-7`, unless the point is the
one the inverse sends to a pole. -/
theorem z3_mbtfps (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "mbtfps" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d)
    (np : (0.5 : ℝ) + cos ((f.to_meter * d.y - f.y0) * f.earth.ra / √((0.5 + 1.0) / 1.785398163397448309615660845)) ≠ 0) :
    ∃ phi', Z3Comes st f c d (phi') ∧ |phi' - c.y| ≤ 3e-7 := by
  set cy : ℝ := √((0.5 + 1.0) / 1.785398163397448309615660845) with hcy
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  have hcy0 : 0 < cy := by rw [hcy]; exact sqrt_pos.mpr (by norm_num)
  have e : st = Gen.engine.classic_step f
      (sphere2.GnSinu.toKernel ⟨.Sphere 0.5 1.785398163397448309615660845 (cy / (0.5 + 1.0)) cy⟩) := by
    unfold sphere2.build at hb
    simp only [sphere2.step, sphere2.gn_sphere, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb, hcy]
    rfl
  subst e
  have hm : (0 : ℝ) < 0.5 := by norm_num
  have hn : (1 : ℝ) ≤ 1.785398163397448309615660845 := by norm_num
  have hxx : cy / (0.5 + 1.0) ≠ 0 := ne_of_gt (div_pos hcy0 (by norm_num))
  have ok2 := ok
  obtain ⟨v, -, -, -, hu, -, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (z3_lam f c.x, c.y) :=
    z3_entered hrun hg hy ok
  change Gen.engine.Classic.forward ⟨f, sphere2.GnSinu.toKernel ⟨.Sphere 0.5 1.785398163397448309615660845 (cy / (0.5 + 1.0)) cy⟩, none⟩ c
    = .ok d at ok2
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (sphere2.GnSinu.toKernel ⟨.Sphere 0.5 1.785398163397448309615660845 (cy / (0.5 + 1.0)) cy⟩).forward (z3_lam f c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok2
    have ey : y = (f.to_meter * d.y - f.y0) * f.earth.ra := by
      cases ok2
      have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
      have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
      show y = (f.to_meter * (f.fr_meter * (f.earth.a * y + f.y0)) - f.y0) * f.earth.ra
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    rcases sphere2.GnSinu.round_trip 0.5 1.785398163397448309615660845 _ cy _ _ x y hm hn hxx (ne_of_gt hcy0) hy hF with h | ⟨phi', hI, hb', -⟩
    · exact absurd (by rw [← ey]; exact h) np
    refine ⟨phi', ?_, hb'⟩
    refine z3_full params f hf hg _ c d phi' hy ok fun x' y' hF' _ _ => ?_
    rw [hF] at hF'
    cases hF'
    exact hI

end

section

open Real LemmasB LotC

/-- `+proj=loxim` from the parameters, `p` being `lat_1` (0 when absent). -/
theorem z3_loxim (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (lat1 : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.radians params "lat_1" = .ok lat1)
    (hb : sphere2.build "loxim" params f = .ok (some st)) (hp1 : |lat1.getD 0| < π / 2) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2 - 2e-8) (ok : st.forward c = .ok d) :
    Z3Comes st f c d c.y := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have oh : (0.5 : ℝ) = 1 / 2 := by norm_num
  have hcos : 0 < cos (lat1.getD 0) := cos_pos_of_mem_Ioo ⟨(abs_lt.mp hp1).1, (abs_lt.mp hp1).2⟩
  have e : st = Gen.engine.classic_step f (sphere2.Loxim.toKernel
      { phi1 := lat1.getD 0, cosphi1 := cos (lat1.getD 0), tanphi1 := tan (π / 4 + 1 / 2 * lat1.getD 0) }) := by
    unfold sphere2.build at hb
    simp only [sphere2.step, hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
    split at hb
    · cases hb
    cases hb
    num_goal
    try simp only [o0, oh, fracPi4_real]
  subst e
  have hy' : |c.y| ≤ π / 2 := by
    have : (0 : ℝ) < 2e-8 := by norm_num
    linarith
  refine z3_full params f hf hg _ c d c.y hy' ok fun x y hF _ _ => ?_
  exact sphere2.Loxim.round_trip
    { phi1 := lat1.getD 0, cosphi1 := cos (lat1.getD 0), tanphi1 := tan (π / 4 + 1 / 2 * lat1.getD 0) }
    _ _ x y hp1 rfl (ne_of_gt hcos) hy hF

/-- `+proj=sinu` on a sphere, from the parameters. -/
theorem z3_sinu_sphere (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "sinu" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have z : Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show f.earth.es = 0.0; rw [hes]; norm_num
  set cy : ℝ := √((0.0 + 1.0) / 1.0) with hcy
  have hcy1 : cy = 1 := by
    rw [hcy, show ((0.0 : ℝ) + 1.0) / 1.0 = 1 by norm_num, sqrt_one]
  have e : st = Gen.engine.classic_step f
      (sphere2.GnSinu.toKernel ⟨.Sphere 0.0 1.0 (cy / (0.0 + 1.0)) cy⟩) := by
    unfold sphere2.build at hb
    simp only [sphere2.step, sphere2.gn_sphere, z, ite_true, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    rw [← hb, hcy]
    rfl
  subst e
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  have hxx : cy / (0.0 + 1.0) ≠ 0 := by rw [hcy1]; norm_num
  have hyy : cy ≠ 0 := by rw [hcy1]; norm_num
  refine z3_full params f hf hg _ c d c.y hy.le ok fun x y hF _ _ => ?_
  rw [o0, o1] at hF ⊢
  exact sphere2.GnSinu.sinusoidal_round_trip _ _ _ _ x y (by rwa [o0, o1] at hxx) hyy hy hF

end

section

open Real LemmasB LotC

/-- `+proj=eqc`, sphere and ellipsoid: exact on the sphere; on the ellipsoid the longitude and height are exact and the
latitude is the meridian arc series inverted on itself, no farther than the pole. -/
theorem z3_eqc (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : eqc.build params f = .ok st) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (ok : st.forward c = .ok d) :
    (f.earth.es = 0 → Z3Comes st f c d c.y) ∧
    (f.earth.es ≠ 0 → |f.earth.n'| ≤ 1 / 100 → Z3Comes st f c d (globe.cap ((Gen.projmath.Meridian.new f.earth.n').inverse
      ((Gen.projmath.Meridian.new f.earth.n').forward c.y)))) := by
  have v := (Gen.engine.Frame.from_params_sound params f hf).1
  unfold eqc.build at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  cases h1 : Gen.engine.Params.radians (α := ℝ) params "lat_ts" with
  | error e => rw [h1] at hb; cases hb
  | ok ts =>
  simp only [h1] at hb
  split at hb
  · cases hb
  rename_i hc
  have hcos : 0 < cos (ts.getD (0.0 : ℝ)) := by
    have := not_le.mp hc
    exact lt_of_eq_of_lt (by norm_num) this
  constructor
  · intro hes
    have z : Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
      rw [num_eq]; show f.earth.es = 0.0; rw [hes]; norm_num
    erw [if_pos z] at hb
    cases hb
    refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
    exact eqc.Eqc.round_trip_sphere _ _ _ x y (ne_of_gt hcos) rfl hy hF
  · intro hes hn
    have z : ¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
      rw [num_eq]; show ¬ f.earth.es = 0.0
      rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes
    erw [if_neg z] at hb
    cases hb
    refine z3_full params f hf hg _ c d _ hy ok fun x y hF _ _ => ?_
    refine eqc.Eqc.round_trip_ellipsoid _ _ _ _ x y ?_ rfl (globe.meridian_near hn hy) hF
    refine ne_of_gt (mul_pos (div_pos (by norm_num) (sqrt_pos.mpr ?_)) hcos)
    have hs := sin_sq_le_one (ts.getD (0.0 : ℝ))
    have e2 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
    have e0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
    show 0 < (1.0 : ℝ) - f.earth.es * sin (ts.getD (0.0 : ℝ)) * sin (ts.getD (0.0 : ℝ))
    rw [show (1.0 : ℝ) = 1 by norm_num]
    nlinarith [sq_nonneg (sin (ts.getD (0.0 : ℝ)))]

end

end ProjModel.Gen.projections
