import ProjProofs.Projections.Globe
import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.RoundTripBounds
import ProjProofs.Projections.S2
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.s2.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: ellipsoidal `sinu`, and `s2` with the linear map -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FinalBe

open Real LemmasB LotC

/-- The longitude a kernel receives. -/
noncomputable def lamIn (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The longitude the step returns for a kernel longitude. -/
noncomputable def lamOut (f : Gen.engine.Frame ℝ) (lam : ℝ) : ℝ :=
  if f.over then lam + f.from_greenwich + f.lam0 else Gen.angle.adjlon (lam + f.from_greenwich + f.lam0)

/-- A frame from `from_params` without `+geoc`: the step inverse after the step forward is the kernel inverse at the
point the kernel forward produced, moved back by the meridians; a kernel longitude returned exactly gives the input. -/
private theorem step_split (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d) :
    ∃ x y, K.forward (lamIn f c.x) c.y = .ok (x, y) ∧ x = (f.to_meter * d.x - f.x0) * f.earth.ra ∧
      (Gen.engine.classic_step f K).inverse d =
        Except.map (fun p => (⟨lamOut f p.1, p.2, c.z, c.t⟩ : Gen.engine.Coord ℝ)) (K.inverse x y) ∧
      lamOut f (lamIn f c.x) = c.x := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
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

/-- `+proj=sinu` on an ellipsoid: the latitude of an answer is within `3500 n^7`. -/
theorem sinu_ellipsoid_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "sinu" params f = .ok (some st))
    (hs : f.earth.es' ≠ 0) (hn : |f.earth.n'| ≤ 1 / 100) (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ)
    (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) :
    |e.y - c.y| ≤ 3500 * |f.earth.n'| ^ 7 ∧ e.z = c.z ∧ e.t = c.t := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have he : ¬ Num.eq f.earth.es' (0.0 : ℝ) := by simp only [num_eq, z0]; exact hs
  have es : st = Gen.engine.classic_step f (sphere2.GnSinu.toKernel
      { kind := .Ellipsoid f.earth.es' (Gen.projmath.Meridian.new f.earth.n') }) := by
    unfold sphere2.build at hb
    simp only [sphere2.step, he, ite_false, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Option.some.injEq] at hb
    exact hb.symm
  subst es
  obtain ⟨x, y, hF, -, hI, hl⟩ := step_split params f hf hg _ c d hx hy ok
  have hY : y = Gen.projmath.Meridian.forward (Gen.projmath.Meridian.new f.earth.n') c.y := by
    have h : sphere2.GnSinu.forward { kind := .Ellipsoid f.earth.es' (Gen.projmath.Meridian.new f.earth.n') }
        (lamIn f c.x) c.y = .ok (x, y) := hF
    unfold sphere2.GnSinu.forward at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  rw [hI] at inv
  cases hK : (sphere2.GnSinu.toKernel
      { kind := .Ellipsoid f.earth.es' (Gen.projmath.Meridian.new f.earth.n') }).inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok p =>
    rw [hK] at inv
    obtain ⟨l, q⟩ := p
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    have hq : q = globe.cap (Gen.projmath.Meridian.inverse (Gen.projmath.Meridian.new f.earth.n') y) := by
      have h : sphere2.GnSinu.inverse { kind := .Ellipsoid f.earth.es' (Gen.projmath.Meridian.new f.earth.n') }
          x y = .ok (l, q) := hK
      unfold sphere2.GnSinu.inverse at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · exact (globe.on_globe_sound h).2.1.symm
      · split at h
        · exact (globe.on_globe_sound h).2.1.symm
        · cases h
    refine ⟨?_, rfl, rfl⟩
    rw [hq, hY]
    exact (globe.cap_near _ hy).trans (Gen.projmath.Meridian.round_trip hn c.y)

/-- `+proj=s2 +UVtoST=linear` or `=none`, sphere or ellipsoid. -/
theorem s2_linear_final (name : String) (hname : name = "linear" ∨ name = "none")
    (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : s2.build "s2" params f = .ok (some st))
    (hu : Gen.engine.Params.text (α := ℝ) params "UVtoST" = some name) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (h1 : -π < c.x) (h2 : c.x ≤ π) (hp : |c.y| < π / 2)
    (side : ∀ uv : s2.Uv, 0 < s2.axis (s2.face_from_origin f.phi0 f.lam0)
      (cos (s2.S2.sphere_latitude ⟨f, s2.face_from_origin f.phi0 f.lam0, uv⟩ c.y) * cos c.x)
      (cos (s2.S2.sphere_latitude ⟨f, s2.face_from_origin f.phi0 f.lam0, uv⟩ c.y) * sin c.x)
      (sin (s2.S2.sphere_latitude ⟨f, s2.face_from_origin f.phi0 f.lam0, uv⟩ c.y)))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨v, -, -, -, hm1, hm2, -, -, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  have key : ∃ uv : s2.Uv, uv ≠ .Tangent ∧
      st = s2.S2.toStep ⟨f, s2.face_from_origin f.phi0 f.lam0, uv⟩ := by
    unfold s2.build at hb
    rcases hname with rfl | rfl <;>
    · simp only [hu, ne_eq, not_true_eq_false, ite_false, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq] at hb
      exact ⟨_, by simp, hb.symm⟩
  obtain ⟨uv, huv, rfl⟩ := key
  exact s2.S2.round_trip ⟨f, s2.face_from_origin f.phi0 f.lam0, uv⟩ v huv hm1 hm2 hg c h1 h2 hp (side uv) d ok

end ProjModel.Gen.projections.FinalBe
