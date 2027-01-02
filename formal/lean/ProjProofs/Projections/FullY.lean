import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Sphere2
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: `urmfps`, `eck6`, `mbtfps` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullY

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

/-- `+proj=urmfps +n=…` from the parameters. -/
theorem urmfps_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (n : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.number params "n" = .ok n)
    (hb : sphere2.build "urmfps" params f = .ok (some st)) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ)
    (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (hc : (sphere2.URMFPS_CY : ℝ) / n.getD 0 ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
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
  refine from_frame params f hf hg _ c d c.y hx hy.le ok fun x y hF => ?_
  exact sphere2.Urmfps.round_trip { n := n.getD 0, c_y := sphere2.URMFPS_CY / n.getD 0 } _ _ x y hn0 hn1 hc hy hF

/-- `+proj=eck6` from the parameters: longitude and height exactly, latitude within `3e-7`, unless the point is the
one the inverse sends to a pole. -/
theorem eck6_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "eck6" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d)
    (np : (1.0 : ℝ) + cos ((f.to_meter * d.y - f.y0) * f.earth.ra / √((1.0 + 1.0) / 2.570796326794896619231321691)) ≠ 0) :
    ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 3e-7 := by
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
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hrun hg hx'.le hy
  change Gen.engine.Classic.forward ⟨f, sphere2.GnSinu.toKernel ⟨.Sphere 1.0 2.570796326794896619231321691 (cy / (1.0 + 1.0)) cy⟩, none⟩ c
    = .ok d at ok2
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (sphere2.GnSinu.toKernel ⟨.Sphere 1.0 2.570796326794896619231321691 (cy / (1.0 + 1.0)) cy⟩).forward (lamOf f c.x) c.y with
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
    refine from_frame params f hf hg _ c d phi' hx hy ok fun x' y' hF' => ?_
    rw [hF] at hF'
    cases hF'
    exact hI

/-- `+proj=mbtfps` from the parameters: longitude and height exactly, latitude within `3e-7`, unless the point is the
one the inverse sends to a pole. -/
theorem mbtfps_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "mbtfps" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d)
    (np : (0.5 : ℝ) + cos ((f.to_meter * d.y - f.y0) * f.earth.ra / √((0.5 + 1.0) / 1.785398163397448309615660845)) ≠ 0) :
    ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 3e-7 := by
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
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hrun hg hx'.le hy
  change Gen.engine.Classic.forward ⟨f, sphere2.GnSinu.toKernel ⟨.Sphere 0.5 1.785398163397448309615660845 (cy / (0.5 + 1.0)) cy⟩, none⟩ c
    = .ok d at ok2
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (sphere2.GnSinu.toKernel ⟨.Sphere 0.5 1.785398163397448309615660845 (cy / (0.5 + 1.0)) cy⟩).forward (lamOf f c.x) c.y with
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
    refine from_frame params f hf hg _ c d phi' hx hy ok fun x' y' hF' => ?_
    rw [hF] at hF'
    cases hF'
    exact hI

end ProjModel.Gen.projections.FullY
