import ProjProofs.Projections.Globe
import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Lcca
import ProjProofs.Projections.More
import ProjProofs.Projections.SphAEquator
import ProjProofs.Projections.Robin
import ProjModel.Gen.projections.robin.s02
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.lcca.s02
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: `lcca`, van der Grinten on the equator, and `robin` acceptance -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FinalBc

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

/-- The kernel `lcca::build` stores. -/
noncomputable def lccaOf (f : Gen.engine.Frame ℝ) : lcca.Lcca ℝ :=
  { meridian := Gen.projmath.Meridian.new f.earth.n', r0 :=
      √(1 / (1 - f.earth.es' * (sin f.phi0 * sin f.phi0))) / tan f.phi0,
    cone := sin f.phi0, m0 := Gen.projmath.Meridian.forward (Gen.projmath.Meridian.new f.earth.n') f.phi0,
    c_coeff := 1 / (6 * (1 / (1 - f.earth.es' * (sin f.phi0 * sin f.phi0)) *
      (f.earth.one_es * √(1 / (1 - f.earth.es' * (sin f.phi0 * sin f.phi0))))) *
      √(1 / (1 - f.earth.es' * (sin f.phi0 * sin f.phi0)))), k0 := f.k0 }

/-- `+proj=lcca`, its origin in the north or in the south: longitude exact, latitude with the bound of the kernel and
no farther than the pole. -/
theorem lcca_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : lcca.build "lcca" params f = .ok (some st))
    (hn : sin f.phi0 ≠ 0) (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| ≤ π / 2) (hl : |lamIn f c.x| < π) (side : 0 < (lccaOf f).r0 * (lccaOf f).radius c.y)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) :
    e.x = c.x ∧ e.z = c.z ∧ e.t = c.t ∧ ∃ s s' : ℝ,
      e.y = globe.cap (Gen.projmath.Meridian.inverse (lccaOf f).meridian (s' + (lccaOf f).m0)) ∧ |s' - s| < 1e-12 ∧
      |s' - (Gen.projmath.Meridian.forward (lccaOf f).meridian c.y - (lccaOf f).m0)| ≤
        1e-12 * (2 + 3 * (lccaOf f).c_coeff * s ^ 2) := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  have six : (6.0 : ℝ) = 6 := by norm_num
  have h0 : ¬ Num.eq f.phi0 (0.0 : ℝ) := by
    simp only [num_eq, z0]
    intro h
    exact hn (by rw [h, sin_zero])
  have es : st = Gen.engine.classic_step f (lcca.Lcca.toKernel (lccaOf f)) := by
    unfold lcca.build at hb
    simp only [ne_eq, not_true_eq_false, ite_false, h0, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
    unfold lccaOf
    num_goal
    simp only [one, six]
  subst es
  obtain ⟨v, hk, -, -, -, -, -, -, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hc : 0 ≤ (lccaOf f).c_coeff := by
    have e0 : 0 ≤ f.earth.es' := by
      show 0 ≤ f.earth.es
      rw [v.es]; positivity
    have e1 : f.earth.es' < 1 := by
      show f.earth.es < 1
      rw [v.es]; exact pow_lt_one₀ v.e0 v.e1 two_ne_zero
    have s1 : sin f.phi0 * sin f.phi0 ≤ 1 := by nlinarith [sin_le_one f.phi0, neg_one_le_sin f.phi0]
    have r : 0 < 1 - f.earth.es' * (sin f.phi0 * sin f.phi0) := by
      nlinarith [mul_le_mul_of_nonneg_left s1 e0]
    have o : 0 ≤ f.earth.one_es := by
      have : f.earth.one_es = 1 - f.earth.es' := by
        unfold Gen.ellipsoid.Ellipsoid.one_es Gen.ellipsoid.Ellipsoid.es'
        num_goal
        try simp only [one]
      rw [this]; linarith
    unfold lccaOf
    have r' := (one_div_pos.mpr r).le
    positivity
  obtain ⟨x, y, hF, -, hI, hb'⟩ := step_split params f hf hg _ c d hx hy ok
  rw [hI] at inv
  cases hK : (lcca.Lcca.toKernel (lccaOf f)).inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok p =>
    rw [hK] at inv
    obtain ⟨l, q⟩ := p
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    have hlc : |lamIn f c.x * sin f.phi0| < π := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) hl
    have h := abs_lt.mp hlc
    obtain ⟨h1, hrest⟩ := lcca.Lcca.round_trip (lccaOf f) hn hk.ne' hc _ _ x y l q h.1 h.2 side hF hK
    exact ⟨by rw [h1]; exact hb', rfl, rfl, hrest⟩

/-- `+proj=vandg` on the equator: latitude `0` exactly, longitude within `1e-10` before the meridian shift. -/
theorem vandg_equator_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : more.build "vandg" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : c.y = 0)
    (ok : st.forward c = .ok d) :
    ∃ l, st.inverse d = .ok ⟨lamOut f l, 0, c.z, c.t⟩ ∧ |l - lamIn f c.x| ≤ 1e-10 ∧
      lamOut f (lamIn f c.x) = c.x := by
  have es : st = Gen.engine.classic_step f (more.Vandg.toKernel ⟨f.over⟩) := by
    unfold more.build at hb
    simp only [more.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    exact hb.symm
  subst es
  have hy' : |c.y| ≤ π / 2 := by rw [hy, abs_zero]; positivity
  obtain ⟨x, y, hF, -, hI, hl⟩ := step_split params f hf hg _ c d hx hy' ok
  rw [hy] at hF
  have hF' : more.Vandg.forward ⟨f.over⟩ (lamIn f c.x) 0 = .ok (x, y) := hF
  rw [more.Vandg.equator] at hF'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hF'
  obtain ⟨rfl, rfl⟩ := hF'
  obtain ⟨l, hK, h1⟩ := more.Vandg.equator_round_trip ⟨f.over⟩ (lamIn f c.x)
  have hK' : (more.Vandg.toKernel ⟨f.over⟩).inverse (lamIn f c.x) 0 = .ok (l, 0) := hK
  exact ⟨l, by rw [hI, hK']; rfl, h1, hl⟩

/-- `+proj=robin` accepts every point of the globe: the forward of an accepted build never refuses. -/
theorem robin_accepts_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : robin.build "robin" params f = .ok (some st))
    (hg : f.geoc = false) (c : Gen.engine.Coord ℝ) (hx : |c.x| ≤ π) (hy : |c.y| ≤ π / 2) :
    ∃ d, st.forward c = .ok d := by
  have es : st = Gen.engine.classic_step f (robin.Robin.toKernel robin.Robin.mk) := by
    unfold robin.build at hb
    simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at hb
    exact hb.symm
  subst es
  obtain ⟨-, -, -, -, -, -, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamIn f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx hy
  obtain ⟨k, -, -, w, hF⟩ := robin.Robin.forward_total ⟨⟩ (lamIn f c.x) c.y
  change ∃ d, Gen.engine.Classic.forward ⟨f, robin.Robin.toKernel robin.Robin.mk, none⟩ c = .ok d
  have hK : (robin.Robin.toKernel robin.Robin.mk).forward (lamIn f c.x) c.y = robin.Robin.forward ⟨⟩ (lamIn f c.x) c.y := rfl
  unfold Gen.engine.Classic.forward
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, hK, hF, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end ProjModel.Gen.projections.FinalBc
