import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Simple
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: the simple pseudocylindricals and cylindricals -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullU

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

/-- `+proj=mill` from the parameters. -/
theorem mill_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "mill" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.Mill.toKernel simple.Mill.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Mill.round_trip simple.Mill.mk _ _ x y hy hF

/-- `+proj=eck1` from the parameters. -/
theorem eck1_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "eck1" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.Eck1.toKernel simple.Eck1.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Eck1.round_trip simple.Eck1.mk _ _ x y hy hF

/-- `+proj=wag2` from the parameters. -/
theorem wag2_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "wag2" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.Wag2.toKernel simple.Wag2.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Wag2.round_trip simple.Wag2.mk _ _ x y hy hF

/-- `+proj=collg` from the parameters. -/
theorem collg_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "collg" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.Collg.toKernel simple.Collg.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Collg.round_trip simple.Collg.mk _ _ x y hp hF

/-- `+proj=fahey` from the parameters. -/
theorem fahey_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "fahey" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (h6 : 1e-6 ≤ cos c.y)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.Fahey.toKernel simple.Fahey.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Fahey.round_trip simple.Fahey.mk _ _ x y hp h6 hF

/-- `+proj=tcea` from the parameters. -/
theorem tcea_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "tcea" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hp : |c.y| < π / 2)
    (h1 : -π < lamOf f c.x) (h2 : lamOf f c.x ≤ π)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.Tcea.toKernel { k0 := f.k0, phi0 := f.phi0 }) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Tcea.round_trip { k0 := f.k0, phi0 := f.phi0 } _ _ x y (ne_of_gt (Gen.engine.Frame.from_params_sound params f hf).2.1) hp h1 h2 hF

/-- `+proj=eck3` from the parameters. -/
theorem eck3_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "eck3" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : (1.0 : ℝ) + √(1 - 0.4052847345693510857755 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.EckFamily.toKernel { cx := 0.42223820031577120149, cy := 0.84447640063154240298, a := 1.0, b := 0.4052847345693510857755 }) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.EckFamily.round_trip { cx := 0.42223820031577120149, cy := 0.84447640063154240298, a := 1.0, b := 0.4052847345693510857755 } _ _ x y (by norm_num) (by norm_num) hr hy hF

/-- `+proj=kav7` from the parameters. -/
theorem kav7_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "kav7" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : (0.0 : ℝ) + √(1 - 0.30396355092701331433 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.EckFamily.toKernel { cx := 0.8660254037844, cy := 1.0, a := 0.0, b := 0.30396355092701331433 }) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.EckFamily.round_trip { cx := 0.8660254037844, cy := 1.0, a := 0.0, b := 0.30396355092701331433 } _ _ x y (by norm_num) (by norm_num) hr hy hF

/-- `+proj=wag6` from the parameters. -/
theorem wag6_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "wag6" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : (0.0 : ℝ) + √(1 - 0.30396355092701331433 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.EckFamily.toKernel { cx := 1.0, cy := 1.0, a := 0.0, b := 0.30396355092701331433 }) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.EckFamily.round_trip { cx := 1.0, cy := 1.0, a := 0.0, b := 0.30396355092701331433 } _ _ x y (by norm_num) (by norm_num) hr hy hF

/-- `+proj=putp1` from the parameters. -/
theorem putp1_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "putp1" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hr : ((-0.5) : ℝ) + √(1 - 0.30396355092701331433 * c.y ^ 2) ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (simple.EckFamily.toKernel { cx := 1.89490, cy := 0.94745, a := (-0.5), b := 0.30396355092701331433 }) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.EckFamily.round_trip { cx := 1.89490, cy := 0.94745, a := (-0.5), b := 0.30396355092701331433 } _ _ x y (by norm_num) (by norm_num) hr hy hF

/-- `+proj=wag3` from the parameters; `ts` is `lat_ts`, 0 when absent. -/
theorem wag3_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (ts : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts)
    (hb : simple.build "wag3" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hc : cos (ts.getD 0) / cos (2 * ts.getD 0 / 3) ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have o2 : (2.0 : ℝ) = 2 := by norm_num
  have o3 : (3.0 : ℝ) = 3 := by norm_num
  have e : st = Gen.engine.classic_step f (simple.Wag3.toKernel { cx := cos (ts.getD 0) / cos (2 * ts.getD 0 / 3) }) := by
    unfold simple.build at hb
    simp only [simple.unit, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
    num_goal
    try simp only [o0, o2, o3]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Wag3.round_trip { cx := cos (ts.getD 0) / cos (2 * ts.getD 0 / 3) } _ _ x y hc hy hF

/-- `+proj=wink1` from the parameters; `ts` is `lat_ts`, 0 when absent. -/
theorem wink1_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (ts : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts)
    (hb : simple.build "wink1" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hc : cos (ts.getD 0) + cos c.y ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have o2 : (2.0 : ℝ) = 2 := by norm_num
  have o3 : (3.0 : ℝ) = 3 := by norm_num
  have e : st = Gen.engine.classic_step f (simple.Wink1.toKernel { cosphi1 := cos (ts.getD 0) }) := by
    unfold simple.build at hb
    simp only [simple.unit, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
    num_goal
    try simp only [o0, o2, o3]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  exact simple.Wink1.round_trip { cosphi1 := cos (ts.getD 0) } _ _ x y hc hy hF

/-- `+proj=eck2` from the parameters: longitude and height exactly, latitude within the bound. -/
theorem eck2_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "eck2" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) : ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 1e-9 := by
  have e : st = Gen.engine.classic_step f (simple.Eck2.toKernel simple.Eck2.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  have ok2 := ok
  obtain ⟨-, -, -, -, -, -, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hrun hg hx'.le hy
  change Gen.engine.Classic.forward ⟨f, simple.Eck2.toKernel simple.Eck2.mk, none⟩ c = .ok d at ok2
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (simple.Eck2.toKernel simple.Eck2.mk).forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    obtain ⟨x, y⟩ := p
    obtain ⟨phi', hI, -, hb'⟩ := simple.Eck2.round_trip simple.Eck2.mk _ _ x y hy hF
    refine ⟨phi', ?_, hb'⟩
    refine from_frame params f hf hg _ c d phi' hx hy ok fun x' y' hF' => ?_
    rw [hF] at hF'
    cases hF'
    exact hI

/-- `+proj=comill` from the parameters: longitude and height exactly, latitude within the bound. -/
theorem comill_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "comill" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (h7 : |c.y| ≤ 1.57)
    (ok : st.forward c = .ok d) : ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 1e-11 := by
  have e : st = Gen.engine.classic_step f (simple.Comill.toKernel simple.Comill.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  have ok2 := ok
  obtain ⟨-, -, -, -, -, -, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hrun hg hx'.le hy
  change Gen.engine.Classic.forward ⟨f, simple.Comill.toKernel simple.Comill.mk, none⟩ c = .ok d at ok2
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (simple.Comill.toKernel simple.Comill.mk).forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    obtain ⟨x, y⟩ := p
    obtain ⟨phi', hI, hb'⟩ := simple.Comill.round_trip simple.Comill.mk _ _ x y h7 hF
    refine ⟨phi', ?_, hb'⟩
    refine from_frame params f hf hg _ c d phi' hx hy ok fun x' y' hF' => ?_
    rw [hF] at hF'
    cases hF'
    exact hI

end ProjModel.Gen.projections.FullU
