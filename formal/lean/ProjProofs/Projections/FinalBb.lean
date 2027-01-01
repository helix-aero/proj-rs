import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.ModelsS2Build
import ProjProofs.Projections.S2
import ProjProofs.Projections.Simple
import ProjProofs.Projections.Sphere2
import ProjProofs.Projections.SphereOps
import ProjProofs.Projections.SphAEquator
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.s2.s02
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.sphere_ops.s02
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: `s2`, `eck5`, `eck4`, `gn_sinu` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FinalBb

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

/-- A frame from `from_params` without `+geoc`: the step inverse after the step forward is the kernel inverse at the
point the kernel forward produced, moved back by the meridians; a kernel longitude returned exactly gives the input. -/
private theorem step_split_y (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d) :
    ∃ x y, K.forward (lamIn f c.x) c.y = .ok (x, y) ∧ x = (f.to_meter * d.x - f.x0) * f.earth.ra ∧
      (Gen.engine.classic_step f K).inverse d =
        Except.map (fun p => (⟨lamOut f p.1, p.2, c.z, c.t⟩ : Gen.engine.Coord ℝ)) (K.inverse x y) ∧
      lamOut f (lamIn f c.x) = c.x ∧ y = (f.to_meter * d.y - f.y0) * f.earth.ra := by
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
    refine ⟨x, y, rfl, (cancel x f.x0).symm, ?_, b1, (cancel y f.y0).symm⟩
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

/-- `+proj=s2` with the default quadratic map, sphere or ellipsoid. -/
theorem s2_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : s2.build "s2" params f = .ok (some st))
    (hu : Gen.engine.Params.text (α := ℝ) params "UVtoST" = none) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (h1 : -π < c.x) (h2 : c.x ≤ π) (hp : |c.y| < π / 2)
    (side : 0 < s2.axis (s2.face_from_origin f.phi0 f.lam0)
      (cos (s2.S2.sphere_latitude ⟨f, s2.face_from_origin f.phi0 f.lam0, .Quadratic⟩ c.y) * cos c.x)
      (cos (s2.S2.sphere_latitude ⟨f, s2.face_from_origin f.phi0 f.lam0, .Quadratic⟩ c.y) * sin c.x)
      (sin (s2.S2.sphere_latitude ⟨f, s2.face_from_origin f.phi0 f.lam0, .Quadratic⟩ c.y)))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨v, -, -, -, hm1, hm2, -, -, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  rw [s2.build_ok params f hu] at hb
  simp only [Except.ok.injEq, Option.some.injEq] at hb
  subst hb
  exact s2.S2.round_trip ⟨f, s2.face_from_origin f.phi0 f.lam0, .Quadratic⟩ v (by simp) hm1 hm2 hg c h1 h2 hp side d ok

/-- `+proj=eck5` from the parameters. -/
theorem eck5_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "eck5" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) :
    ∃ lam' phi', st.inverse d = .ok ⟨lamOut f lam', phi', c.z, c.t⟩ ∧ |lam' - lamIn f c.x| ≤ 1e-18 * |lamIn f c.x| ∧
      |phi' - c.y| ≤ 1e-19 ∧ lamOut f (lamIn f c.x) = c.x := by
  have es : st = Gen.engine.classic_step f (simple.Eck5.toKernel simple.Eck5.mk) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    exact hb.symm
  subst es
  obtain ⟨x, y, hF, -, hI, hl⟩ := step_split params f hf hg _ c d hx hy ok
  obtain ⟨l, q, hK, h1, h2⟩ := simple.Eck5.round_trip ⟨⟩ _ _ x y hy hF
  have hK' : (simple.Eck5.toKernel simple.Eck5.mk).inverse x y = .ok (l, q) := hK
  exact ⟨l, q, by rw [hI, hK']; rfl, h1, h2, hl⟩

/-- `+proj=gn_sinu +m= +n=` with `m > 0`, `n >= 1`. -/
theorem gn_sinu_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "gn_sinu" params f = .ok (some st))
    (m n : ℝ) (em : Gen.engine.Params.number (α := ℝ) params "m" = .ok (some m))
    (en : Gen.engine.Params.number (α := ℝ) params "n" = .ok (some n)) (hm : 0 < m) (hn : 1 ≤ n)
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) :
    m + cos ((f.to_meter * d.y - f.y0) * f.earth.ra / √((m + 1) / n)) = 0 ∨
      ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 3e-7 ∧
        (|sin c.y| ≤ 0.865 → |phi' - c.y| ≤ 2.0e-14) := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  set cy : ℝ := √((m + 1) / n) with hcy
  have es : st = Gen.engine.classic_step f
      (sphere2.GnSinu.toKernel { kind := .Sphere m n (cy / (m + 1)) cy }) := by
    have n0 : ¬ n ≤ 0 := by linarith
    have m0 : ¬ m < 0 := by linarith
    unfold sphere2.build at hb
    simp only [em, en, bind, Except.bind, pure, Except.pure, Option.getD_some, z0, n0, m0, ite_false] at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
      · simp only [sphere2.step, sphere2.gn_sphere, Except.ok.injEq, Option.some.injEq] at hb
        rw [← hb, hcy]
        num_goal <;> simp only [one]
  subst es
  have c0 : 0 < cy := sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have cx0 : cy / (m + 1) ≠ 0 := (div_pos c0 (by linarith)).ne'
  obtain ⟨x, y, hF, -, hI, hl, hY⟩ := step_split_y params f hf hg _ c d hx hy ok
  rcases sphere2.GnSinu.round_trip m n _ cy _ _ x y hm hn cx0 c0.ne' hy hF with h0 | ⟨q, hK, b1, b2⟩
  · exact .inl (hY ▸ h0)
  · refine .inr ⟨q, ?_, b1, b2⟩
    have hK' : (sphere2.GnSinu.toKernel { kind := .Sphere m n (cy / (m + 1)) cy }).inverse x y
        = .ok (lamIn f c.x, q) := hK
    rw [hI, hK']
    simp only [Except.map, hl]

/-- `+proj=eck4`: the returned easting and northing, in kernel units, are the pole line or the point of an angle that
solves the equal-area equation to `6e-14`. -/
theorem eck4_answer_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : simple.build "eck4" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) :
    let x := (f.to_meter * d.x - f.x0) * f.earth.ra
    let y := (f.to_meter * d.y - f.y0) * f.earth.ra
    (x = 0.42223820031577120149 * lamIn f c.x ∧ |y| = 1.32650042817700232218) ∨
    ∃ t, x = 0.42223820031577120149 * lamIn f c.x * (1 + cos t) ∧ y = 1.32650042817700232218 * sin t ∧
      (1 + cos t * (cos t + 2) - sin t * sin t = 0 ∨
        |t + sin t * (cos t + 2) - 3.57079632679489661922 * sin c.y| ≤ 6e-14) := by
  have es : st = Gen.engine.classic_step f (simple.Eck4.toKernel ⟨f.over⟩) := by
    unfold simple.build at hb
    simp only [simple.unit, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    exact hb.symm
  subst es
  obtain ⟨x, y, hF, hX, -, -, hY⟩ := step_split_y params f hf hg _ c d hx hy ok
  intro x' y'
  have ex : x' = x := hX.symm
  have ey : y' = y := hY.symm
  rw [ex, ey]
  exact simple.Eck4.forward_exit ⟨f.over⟩ _ _ x y hF

end ProjModel.Gen.projections.FinalBb
