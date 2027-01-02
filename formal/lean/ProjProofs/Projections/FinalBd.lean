import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.Ellipsoid
import ProjProofs.Core.RoundTripBounds
import ProjProofs.Projections.Healpix
import ProjProofs.Projections.Rhealpix
import ProjProofs.Projections.ModelsHealpix
import ProjProofs.Projections.EllALaea
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.healpix.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: `healpix` and `rhealpix`, sphere or ellipsoid -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FinalBd

open Real LemmasB LotC

/-- The longitude a kernel receives. -/
noncomputable def lamIn (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The longitude the step returns for a kernel longitude. -/
noncomputable def lamOut (f : Gen.engine.Frame ℝ) (lam : ℝ) : ℝ :=
  if f.over then lam + f.from_greenwich + f.lam0 else Gen.angle.adjlon (lam + f.from_greenwich + f.lam0)

/-- The classic step in any frame with consistent units and no `+geoc`. -/
private theorem step_split (f : Gen.engine.Frame ℝ) (ha : f.earth.a * f.earth.ra = 1)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run)
    (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d) :
    ∃ x y, K.forward (lamIn f c.x) c.y = .ok (x, y) ∧ x = (f.to_meter * d.x - f.x0) * f.earth.ra ∧
      (Gen.engine.classic_step f K).inverse d =
        Except.map (fun p => (⟨lamOut f p.1, p.2, c.z, c.t⟩ : Gen.engine.Coord ℝ)) (K.inverse x y) ∧
      lamOut f (lamIn f c.x) = c.x := by
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamIn f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f (lamIn f c.x) c.y = (lamOut f (lamIn f c.x), c.y) := by
    unfold Gen.engine.finish_angular lamOut
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  change Gen.engine.Classic.forward ⟨f, K, none⟩ c = .ok d at ok
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : K.forward (lamIn f c.x) c.y with
  | error err => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    refine ⟨x, y, rfl, (cancel x f.x0).symm, ?_, b1⟩
    show Gen.engine.Classic.inverse ⟨f, K, none⟩ _ = _
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', cancel, hg, num_add, bind, Except.bind, pure, Except.pure]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    cases hI : K.inverse x y with
    | error err => rfl
    | ok q =>
      obtain ⟨l, q⟩ := q
      simp only [Except.map, lamOut]
      cases ho : f.over <;> simp [Gen.engine.finish_angular, ho, hg, hz]

/-- The authalic latitude `healpix` puts on its sphere: the latitude itself when `es = 0`. -/
noncomputable def authOf (f : Gen.engine.Frame ℝ) (t : ℝ) : ℝ :=
  if Num.eq f.earth.es' (0.0 : ℝ) then t
  else Gen.projmath.authalic_forward t (Num.sin t) f.earth.n' f.earth.e' f.earth.one_es
    (Gen.projmath.authalic_q (α := ℝ) 1.0 f.earth.e' (Gen.ellipsoid.Ellipsoid.one_es f.earth))

/-- The radius of the kernel is never zero. -/
private theorem radius_ne (f : Gen.engine.Frame ℝ) (e0 : 0 ≤ f.earth.e) (e1 : f.earth.e < 1) (hes : f.earth.es = f.earth.e * f.earth.e) :
    Num.sqrt ((0.5 : ℝ) * (if decide ¬ Num.eq f.earth.es' (0.0 : ℝ) = true then
      Gen.projmath.authalic_q 1.0 f.earth.e' (Gen.ellipsoid.Ellipsoid.one_es f.earth) else (2.0 : ℝ))) ≠ 0 := by
  have hq : 0 < Gen.projmath.authalic_q (1.0 : ℝ) f.earth.e' (Gen.ellipsoid.Ellipsoid.one_es f.earth) := by
    have := laea.authalic_q_one_pos e0 e1
    have o1 : (1.0 : ℝ) = 1 := by norm_num
    rw [show Gen.ellipsoid.Ellipsoid.one_es f.earth = 1 - f.earth.e * f.earth.e by
      rw [← hes]; show (1.0 : ℝ) - f.earth.es = _; rw [o1], o1]
    exact this
  rw [num_sqrt]
  refine (sqrt_pos.mpr ?_).ne'
  split
  · linarith
  · norm_num

/-- The kernel `healpix::build` stores, in the frame of the parameters. -/
private theorem built_h (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (e0 : 0 ≤ f.earth.e) (e1 : f.earth.e < 1) (hes : f.earth.es = f.earth.e * f.earth.e)
    (hb : healpix.build "healpix" params f = .ok (some st)) :
    ∃ o : healpix.Healpix ℝ, st = Gen.engine.classic_step f o.toKernel ∧ o.radius ≠ 0 ∧
      o.n = f.earth.n' ∧ (∀ t, o.auth_forward t = authOf f t) ∧ o.rhealpix = false := by
  unfold healpix.build at hb
  dsimp only at hb
  obtain ⟨_, -, hb⟩ := bind_eq_ok hb
  cases hb
  refine ⟨_, rfl, radius_ne f e0 e1 hes, rfl, fun t => ?_, rfl⟩
  by_cases he : Num.eq f.earth.es' (0.0 : ℝ) <;> simp [authOf, he, healpix.Healpix.auth_forward]

private theorem built_r (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (e0 : 0 ≤ f.earth.e) (e1 : f.earth.e < 1) (hes : f.earth.es = f.earth.e * f.earth.e)
    (hb : healpix.build "rhealpix" params f = .ok (some st)) :
    ∃ o : healpix.Healpix ℝ, st = Gen.engine.classic_step f o.toKernel ∧ o.radius ≠ 0 ∧
      o.n = f.earth.n' ∧ (∀ t, o.auth_forward t = authOf f t) ∧ o.rhealpix = true ∧ 0 ≤ o.north_square ∧ o.north_square ≤ 3 ∧
      0 ≤ o.south_square ∧ o.south_square ≤ 3 := by
  unfold healpix.build at hb
  dsimp only at hb
  obtain ⟨n, hn, hb⟩ := bind_eq_ok hb
  obtain ⟨s, hs, hb⟩ := bind_eq_ok hb
  cases hb
  have b1 := healpix.square_ok params _ n hn
  have b2 := healpix.square_ok params _ s hs
  refine ⟨_, rfl, radius_ne f e0 e1 hes, rfl, fun t => ?_, rfl, b1.1, b1.2, b2.1, b2.2⟩
  by_cases he : Num.eq f.earth.es' (0.0 : ℝ) <;> simp [authOf, he, healpix.Healpix.auth_forward]

/-- `+proj=healpix`, sphere or ellipsoid: longitude exact, latitude within `1600 n^7`. -/
theorem healpix_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : healpix.build "healpix" params f = .ok (some st))
    (hn : |f.earth.n'| < 1 / 100) (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| ≤ π / 2) (hl : |lamIn f c.x| ≤ π)
    (ha : |authOf f c.y| < π / 2)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) :
    e.x = c.x ∧ |e.y - c.y| ≤ 1600 * |f.earth.n'| ^ 7 ∧ e.z = c.z ∧ e.t = c.t := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hra : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have hes : f.earth.es = f.earth.e * f.earth.e := by rw [v.es]; ring
  obtain ⟨o, rfl, hR, on, au, hh⟩ := built_h params f st v.e0 v.e1 hes hb
  obtain ⟨x, y, hF, -, hI, hb'⟩ := step_split f hra hu hv hrun hg _ c d hx hy ok
  rw [hI] at inv
  cases hK : o.toKernel.inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok q =>
    rw [hK] at inv
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    have h := abs_le.mp hl
    have hq := healpix.Healpix.back o hh hR h.1 h.2 (au c.y ▸ ha) q hF hK
    subst hq
    refine ⟨hb', ?_, rfl, rfl⟩
    rw [← on]
    exact healpix.Healpix.latitude_near o (on ▸ hn) c.y

/-- `+proj=rhealpix`, sphere or ellipsoid, away from the edges of the polar triangles. -/
theorem rhealpix_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : healpix.build "rhealpix" params f = .ok (some st))
    (hn : |f.earth.n'| < 1 / 100) (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| ≤ π / 2) (hl : |lamIn f c.x| ≤ π)
    (ha : |authOf f c.y| < π / 2)
    (hq : let q := healpix.healpix_sphere (lamIn f c.x) (authOf f c.y)
      |q.2| ≤ π / 4 ∨ π / 4 < |q.2| ∧ ∃ k : ℤ, 0 ≤ k ∧ k ≤ 3 ∧ |q.1 - healpix.tip k| + healpix.EPS < π / 2 - |q.2|)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) :
    e.x = c.x ∧ |e.y - c.y| ≤ 1600 * |f.earth.n'| ^ 7 ∧ e.z = c.z ∧ e.t = c.t := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hra : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have hes : f.earth.es = f.earth.e * f.earth.e := by rw [v.es]; ring
  obtain ⟨o, rfl, hR, on, au, r, n0, n1, s0, s1⟩ := built_r params f st v.e0 v.e1 hes hb
  obtain ⟨x, y, hF, -, hI, hb'⟩ := step_split f hra hu hv hrun hg _ c d hx hy ok
  rw [hI] at inv
  cases hK : o.toKernel.inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok q =>
    rw [hK] at inv
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    have h := abs_le.mp hl
    have hr := healpix.Rhealpix.back o r hR n0 n1 s0 s1 h.1 h.2 (au c.y ▸ ha) _ rfl (by rw [au]; exact hq) q hF hK
    subst hr
    refine ⟨hb', ?_, rfl, rfl⟩
    rw [← on]
    exact healpix.Healpix.latitude_near o (on ▸ hn) c.y

end ProjModel.Gen.projections.FinalBd
