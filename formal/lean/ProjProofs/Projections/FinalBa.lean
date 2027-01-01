import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.More
import ProjProofs.Projections.Patterson
import ProjProofs.Projections.SphAEqualArea
import ProjProofs.Projections.ModelsS2Build
import ProjProofs.Projections.S2
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.patterson.s02
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.s2.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: Newton inverses (bounds), the Mollweide family and `s2` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FinalBa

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

/-- `+proj=patterson`: any answer on the sphere gives the longitude back and the latitude within `2e-20`. -/
theorem patterson_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : patterson.build "patterson" params f = .ok (some st))
    (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d)
    (hY : ∀ x y, patterson.Patterson.forward ⟨⟩ (lamIn f c.x) c.y = .ok (x, y) → |y| ≤ patterson.MAX_Y)
    (inv : st.inverse d = .ok e) (he : |e.y| ≤ π / 2) :
    e.x = c.x ∧ |e.y - c.y| ≤ 2e-20 ∧ e.z = c.z ∧ e.t = c.t := by
  have es : st = Gen.engine.classic_step f (patterson.Patterson.toKernel patterson.Patterson.mk) := by
    unfold patterson.build at hb
    simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at hb
    exact hb.symm
  subst es
  obtain ⟨x, y, hF, -, hI, hl⟩ := step_split params f hf hg _ c d hx hy ok
  rw [hI] at inv
  cases hK : (patterson.Patterson.toKernel patterson.Patterson.mk).inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok p =>
    rw [hK] at inv
    obtain ⟨l, q⟩ := p
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    obtain ⟨h1, h2⟩ := patterson.Patterson.round_trip ⟨⟩ _ _ x y l q hy hF (hY x y hF) hK he
    exact ⟨by rw [h1]; exact hl, h2, rfl, rfl⟩

/-- `+proj=natearth`: any answer on the sphere has latitude within `1e-18`; the kernel longitude is within `1e-16`. -/
theorem natearth_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : more.build "natearth" params f = .ok (some st))
    (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d)
    (hY : ∀ x y, more.NatEarth.forward ⟨⟩ (lamIn f c.x) c.y = .ok (x, y) → |y| ≤ 0.8707 * 0.52 * π)
    (inv : st.inverse d = .ok e) (he : |e.y| ≤ π / 2) :
    |e.y - c.y| ≤ 1e-18 ∧ (∃ l, e.x = lamOut f l ∧ |l - lamIn f c.x| ≤ 1e-16 * |lamIn f c.x|) ∧
      lamOut f (lamIn f c.x) = c.x ∧ e.z = c.z ∧ e.t = c.t := by
  have es : st = Gen.engine.classic_step f (more.NatEarth.toKernel more.NatEarth.mk) := by
    unfold more.build at hb
    simp only [more.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    exact hb.symm
  subst es
  obtain ⟨x, y, hF, -, hI, hl⟩ := step_split params f hf hg _ c d hx hy ok
  rw [hI] at inv
  cases hK : (more.NatEarth.toKernel more.NatEarth.mk).inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok p =>
    rw [hK] at inv
    obtain ⟨l, q⟩ := p
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    obtain ⟨h1, h2⟩ := more.NatEarth.round_trip ⟨⟩ _ _ x y l q hy hF (hY x y hF) hK he
    exact ⟨h1, ⟨l, rfl, h2⟩, hl, rfl, rfl⟩

/-- `+proj=natearth2`: any answer on the sphere has latitude within `1e-17`. -/
theorem natearth2_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : more.build "natearth2" params f = .ok (some st))
    (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d)
    (hY : ∀ x y, more.NatEarth2.forward ⟨⟩ (lamIn f c.x) c.y = .ok (x, y) →
      |y| ≤ 0.84719 * 0.535117535153096 * π)
    (inv : st.inverse d = .ok e) (he : |e.y| ≤ π / 2) : |e.y - c.y| ≤ 1e-17 ∧ e.z = c.z ∧ e.t = c.t := by
  have es : st = Gen.engine.classic_step f (more.NatEarth2.toKernel more.NatEarth2.mk) := by
    unfold more.build at hb
    simp only [more.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    exact hb.symm
  subst es
  obtain ⟨x, y, hF, -, hI, hl⟩ := step_split params f hf hg _ c d hx hy ok
  rw [hI] at inv
  cases hK : (more.NatEarth2.toKernel more.NatEarth2.mk).inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok p =>
    rw [hK] at inv
    obtain ⟨l, q⟩ := p
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    exact ⟨more.NatEarth2.round_trip ⟨⟩ _ _ x y l q hy hF (hY x y hF) hK he, rfl, rfl⟩

/-- Any Mollweide kernel with `c_p >= 1`: the tip of the map, or the point within `3e-7`. -/
private theorem moll_step (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (m : sphere2.Moll ℝ)
    (cx : m.c_x ≠ 0) (cy : m.c_y ≠ 0) (cp : 1 ≤ m.c_p) (c d : Gen.engine.Coord ℝ)
    (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hl : |lamIn f c.x| < π) (h1 : m.c_p * |sin c.y| ≤ π - 1.0e-14)
    (ok : (Gen.engine.classic_step f m.toKernel).forward c = .ok d) :
    (f.to_meter * d.x - f.x0) * f.earth.ra = 0 ∨
      ∃ phi', (Gen.engine.classic_step f m.toKernel).inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 3e-7 ∧
        (|sin c.y| ≤ 0.865 → |phi' - c.y| ≤ 2.0e-14) := by
  obtain ⟨x, y, hF, hX, hI, hb⟩ := step_split params f hf hg _ c d hx hy ok
  rcases sphere2.Moll.round_trip m _ _ x y cx cy cp hy hl.le h1 hF with ⟨x0, -⟩ | ⟨q, hK, b1, b2, -⟩
  · exact .inl (hX ▸ x0)
  · refine .inr ⟨q, ?_, b1, b2⟩
    have hK' : m.toKernel.inverse x y = .ok (lamIn f c.x, q) := hK
    rw [hI, hK']
    simp only [Except.map, hb]

private theorem moll_p (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (p : ℝ) (p0 : 1 / 2 ≤ p) (p1 : p ≤ π / 2)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hl : |lamIn f c.x| < π)
    (h1 : (2 * p + sin (2 * p)) * |sin c.y| ≤ π - 1.0e-14)
    (ok : (sphere2.moll_from_p f p).forward c = .ok d) :
    (f.to_meter * d.x - f.x0) * f.earth.ra = 0 ∨
      ∃ phi', (sphere2.moll_from_p f p).inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 3e-7 ∧
        (|sin c.y| ≤ 0.865 → |phi' - c.y| ≤ 2.0e-14) := by
  obtain ⟨m, e, cx, cy, ecp, cp, -⟩ := sphere2.moll_from_p_constants f p (by linarith) p1
  rw [e] at ok ⊢
  exact moll_step params f hf hg m cx.ne' cy.ne' (cp p0) c d hx hy hl (ecp ▸ h1) ok

/-- `+proj=moll` from the parameters. -/
theorem moll_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "moll" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hl : |lamIn f c.x| < π) (h1 : π * |sin c.y| ≤ π - 1.0e-14) (ok : st.forward c = .ok d) :
    (f.to_meter * d.x - f.x0) * f.earth.ra = 0 ∨
      ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 3e-7 ∧
        (|sin c.y| ≤ 0.865 → |phi' - c.y| ≤ 2.0e-14) := by
  have es : st = sphere2.moll_from_p f (π / 2) := by
    unfold sphere2.build at hb
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
    num_goal <;> norm_num
  subst es
  have hpi := pi_gt_three
  refine moll_p params f hf hg _ (by linarith) le_rfl c d hx hy hl ?_ ok
  rwa [show 2 * (π / 2) = π by ring, sin_pi, add_zero]

/-- `+proj=wag4` from the parameters: no condition on the latitude. -/
theorem wag4_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "wag4" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hl : |lamIn f c.x| < π) (ok : st.forward c = .ok d) :
    (f.to_meter * d.x - f.x0) * f.earth.ra = 0 ∨
      ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 3e-7 ∧
        (|sin c.y| ≤ 0.865 → |phi' - c.y| ≤ 2.0e-14) := by
  have es : st = sphere2.moll_from_p f (π / 3) := by
    unfold sphere2.build at hb
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
    num_goal <;> norm_num
  subst es
  have hpi := pi_gt_d2
  have hpi' := pi_lt_d2
  refine moll_p params f hf hg _ (by linarith) (by linarith) c d hx hy hl ?_ ok
  have s1 := sin_le_one (2 * (π / 3))
  have s0 : 0 ≤ sin (2 * (π / 3)) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h := abs_sin_le_one c.y
  refine (mul_le_of_le_one_right (by linarith) h).trans ?_
  norm_num at hpi ⊢
  linarith

/-- `+proj=wag5` from the parameters: no condition on the latitude, which comes back within `1.6e-13` up to the poles. -/
theorem wag5_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "wag5" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hl : |lamIn f c.x| < π) (ok : st.forward c = .ok d) :
    (f.to_meter * d.x - f.x0) * f.earth.ra = 0 ∨
      ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 1.6e-13 := by
  have es : st = Gen.engine.classic_step f
      (sphere2.WagnerV.toKernel { moll := { c_x := 0.90977, c_y := 1.65014, c_p := 3.00896 } }) := by
    unfold sphere2.build at hb
    simp only [sphere2.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst es
  have hpi := pi_gt_d2
  obtain ⟨x, y, hF, hX, hI, hb⟩ := step_split params f hf hg _ c d hx hy ok
  rcases sphere2.WagnerV.round_trip ⟨⟨0.90977, 1.65014, 3.00896⟩⟩ _ _ x y (by norm_num) (by norm_num) (by norm_num) hy hl.le
    (by norm_num at hpi ⊢; linarith) hF with ⟨x0, -⟩ | ⟨q, hK, b1⟩
  · exact .inl (hX ▸ x0)
  · refine .inr ⟨q, ?_, b1⟩
    have hK' : (sphere2.WagnerV.toKernel ⟨⟨0.90977, 1.65014, 3.00896⟩⟩).inverse x y = .ok (lamIn f c.x, q) := hK
    rw [hI, hK']
    simp only [Except.map, hb]

private theorem mono_of_slope {g g' : ℝ → ℝ} {m : ℝ} (m0 : 0 ≤ m) (d : ∀ t, HasDerivAt g (g' t) t)
    (slope : ∀ t, |t| ≤ 1.5709 → m ≤ g' t) (odd : ∀ t, g (-t) = -g t) {t u : ℝ} (ht : |t| ≤ u)
    (hu : u ≤ 1.5709) : |g t| ≤ g u := by
  have mono : MonotoneOn g (Set.Icc (-1.5709) 1.5709) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(d x).deriv]
    exact m0.trans (slope x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩))
  have h := abs_le.mp ht
  have u0 : 0 ≤ u := (abs_nonneg _).trans ht
  have mu : u ∈ Set.Icc (-1.5709 : ℝ) 1.5709 := ⟨by linarith, hu⟩
  have mn : -u ∈ Set.Icc (-1.5709 : ℝ) 1.5709 := ⟨by linarith, by linarith⟩
  have mt : t ∈ Set.Icc (-1.5709 : ℝ) 1.5709 := ⟨by linarith, by linarith⟩
  have a := mono mt mu h.2
  have b := mono mn mt h.1
  rw [odd] at b
  exact abs_le.mpr ⟨b, a⟩

/-- `+proj=natearth`, every latitude: the ordinate is always inside the range the inverse does not clamp. -/
theorem natearth_all_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : more.build "natearth" params f = .ok (some st))
    (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) (he : |e.y| ≤ π / 2) :
    |e.y - c.y| ≤ 1e-18 ∧ (∃ l, e.x = lamOut f l ∧ |l - lamIn f c.x| ≤ 1e-16 * |lamIn f c.x|) ∧
      lamOut f (lamIn f c.x) = c.x ∧ e.z = c.z ∧ e.t = c.t := by
  refine natearth_final params f st hf hb hg c d e hx hy ok (fun x y hF => ?_) inv he
  have hF' : more.NatEarth.forward ⟨⟩ (lamIn f c.x) c.y = .ok (lamIn f c.x * more.natA c.y, more.natF c.y) := rfl
  rw [hF'] at hF
  simp only [Except.ok.injEq, Prod.mk.injEq] at hF
  rw [← hF.2]
  have p1 := pi_lt_d6
  have p2 := pi_gt_d6
  have odd : ∀ t, more.natF (-t) = -more.natF t := fun t => by unfold more.natF; ring
  have h := mono_of_slope (by norm_num : (0 : ℝ) ≤ 0.12) more.hasDerivAt_natF (fun t => more.natF_slope) odd
    (hy.trans (by norm_num at p1 ⊢; linarith : π / 2 ≤ (1.570797 : ℝ))) (by norm_num)
  refine h.trans (le_trans (b := 0.8707 * 0.52 * 3.141592) ?_ ?_)
  · unfold more.natF; norm_num
  · exact mul_le_mul_of_nonneg_left p2.le (by norm_num)

/-- `+proj=patterson` up to `|lat| <= 1.5707`: the ordinate is inside the range of the map. -/
theorem patterson_low_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : patterson.build "patterson" params f = .ok (some st))
    (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ 1.5707)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) (he : |e.y| ≤ π / 2) :
    e.x = c.x ∧ |e.y - c.y| ≤ 2e-20 ∧ e.z = c.z ∧ e.t = c.t := by
  have p2 := pi_gt_d6
  have hy' : |c.y| ≤ π / 2 := hy.trans (by norm_num at p2 ⊢; linarith)
  refine patterson_final params f st hf hb hg c d e hx hy' ok (fun x y hF => ?_) inv he
  have hF' : patterson.Patterson.forward ⟨⟩ (lamIn f c.x) c.y = .ok (lamIn f c.x, patterson.F c.y) := rfl
  rw [hF'] at hF
  simp only [Except.ok.injEq, Prod.mk.injEq] at hF
  rw [← hF.2]
  have odd : ∀ t, patterson.F (-t) = -patterson.F t := fun t => by unfold patterson.F; ring
  have h := mono_of_slope (by norm_num : (0 : ℝ) ≤ 0.83) patterson.hasDerivAt_F (fun t => patterson.slope) odd
    hy (by norm_num)
  refine h.trans ?_
  unfold patterson.F patterson.K1 patterson.K2 patterson.K3 patterson.K4 patterson.MAX_Y
  norm_num

/-- `+proj=natearth2` up to `|lat| <= 1.5707`: the ordinate is inside the range the inverse does not clamp. -/
theorem natearth2_low_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : more.build "natearth2" params f = .ok (some st))
    (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ 1.5707)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) (he : |e.y| ≤ π / 2) :
    |e.y - c.y| ≤ 1e-17 ∧ e.z = c.z ∧ e.t = c.t := by
  have p2 := pi_gt_d6
  have hy' : |c.y| ≤ π / 2 := hy.trans (by norm_num at p2 ⊢; linarith)
  refine natearth2_final params f st hf hb hg c d e hx hy' ok (fun x y hF => ?_) inv he
  have hF' : ∃ X, more.NatEarth2.forward ⟨⟩ (lamIn f c.x) c.y = .ok (X, more.nat2F c.y) := ⟨_, rfl⟩
  obtain ⟨X, hF'⟩ := hF'
  rw [hF'] at hF
  simp only [Except.ok.injEq, Prod.mk.injEq] at hF
  rw [← hF.2]
  have odd : ∀ t, more.nat2F (-t) = -more.nat2F t := fun t => by unfold more.nat2F; ring
  have h := mono_of_slope (by norm_num : (0 : ℝ) ≤ 0.01) more.hasDerivAt_nat2F
    (fun t => more.nat2F_slope) odd hy (by norm_num)
  refine h.trans (le_trans (b := 0.84719 * 0.535117535153096 * 3.141592) ?_ ?_)
  · unfold more.nat2F; norm_num
  · exact mul_le_mul_of_nonneg_left p2.le (by norm_num)

end ProjModel.Gen.projections.FinalBa
