import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Aeqd
import ProjProofs.Projections.EllAAeqd
import ProjProofs.Projections.EllAAeqdBuild
import ProjProofs.Projections.EllALaea
import ProjProofs.Projections.EllALaeaP
import ProjProofs.Core.RoundTripBounds
import ProjProofs.Projections.EllAGstmerc
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s03

/-! # Final round trips from parameters: `aeqd`, ellipsoidal `laea`, `gstmerc` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.laea

open Real LemmasB

/-- `+proj=laea +lat_0=±90` on an ellipsoid: the kernel built satisfies `Laea.BuiltEllipsoid`, the hypothesis of
`Laea.ellipsoid_polar`. -/
theorem build_polar_n (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es ≠ 0)
    (hee : frame.earth.es = frame.earth.e * frame.earth.e) (e0 : 0 ≤ frame.earth.e) (e1 : frame.earth.e < 1)
    (hp : |frame.phi0| = π / 2) :
    ∃ o : Laea ℝ, (build "laea" params frame = .ok (some (Gen.engine.classic_step frame (Laea.toKernel o))) ∨
        build "laea" params frame = .ok (some (Gen.engine.classic_step_batch frame (Laea.toKernel o) default))) ∧
      o.BuiltEllipsoid 0 ∧ o.mode = (if frame.phi0 < 0 then .South else .North) ∧ o.n = frame.earth.n' := by
  have hq := qp_pos e0 e1
  rw [← hee] at hq
  have hz : |π / 2 - π / 2| < 1e-10 := by rw [sub_self, abs_zero]; norm_num
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es',
    Gen.ellipsoid.Ellipsoid.e', Gen.ellipsoid.Ellipsoid.one_es]
  num_goal
  simp only [hp, fracPi2_real, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, if_pos hz,
    show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num, hes, not_false_eq_true, decide_true, ite_true]
  by_cases hs : frame.phi0 < 0
  all_goals
    first | simp only [if_pos hs] | simp only [if_neg hs]
    split
    all_goals
      refine ⟨_, by first | exact Or.inl rfl | exact Or.inr rfl,
        ⟨rfl, hq, fun h => h.elim (fun a => Mode.noConfusion a) (fun a => Mode.noConfusion a),
          fun h => Mode.noConfusion h⟩, rfl, rfl⟩

/-- `+proj=laea +lat_0=0` on an ellipsoid: the constants of the kernel built. -/
theorem build_equator_n (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es ≠ 0)
    (hee : frame.earth.es = frame.earth.e * frame.earth.e) (e0 : 0 ≤ frame.earth.e) (e1 : frame.earth.e < 1)
    (hp : frame.phi0 = 0) :
    ∃ o : Laea ℝ, (build "laea" params frame =
          .ok (some (Gen.engine.classic_step frame (Laea.toKernel o))) ∨
        build "laea" params frame = .ok (some (Gen.engine.classic_step_batch frame (Laea.toKernel o) default))) ∧
      o.mode = .Equator ∧ o.ellips = true ∧ o.sinb1 = 0 ∧ 0 < o.qp ∧ 0 < o.rq ∧ 0 < o.dd ∧
      o.xmf = o.rq * o.dd ∧ o.ymf = o.rq / o.dd ∧ o.n = frame.earth.n' := by
  have hq := authalic_q_one_pos e0 e1
  rw [← hee] at hq
  have hr : 0 < √(1 / 2 * Gen.projmath.authalic_q 1 frame.earth.e (1 - frame.earth.es)) :=
    sqrt_pos.mpr (by linarith)
  have hz : ¬ |(0 : ℝ) - π / 2| < 1e-10 := by
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    have := pi_gt_three
    norm_num; linarith
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es',
    Gen.ellipsoid.Ellipsoid.e', Gen.ellipsoid.Ellipsoid.one_es]
  num_goal
  simp only [hp, abs_zero, fracPi2_real, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, hz,
    show (0 : ℝ) < 1e-10 by norm_num, show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num,
    show (0.5 : ℝ) = 1 / 2 by norm_num, hes, not_false_eq_true, decide_true, ite_true, ite_false]
  split
  · refine ⟨_, Or.inr rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, hq, hr, one_div_pos.mpr hr, ?_, ?_, rfl⟩
    · exact (mul_one_div_cancel hr.ne').symm
    · dsimp only
      rw [div_div_eq_mul_div, div_one, mul_self_sqrt (by linarith)]
  · refine ⟨_, Or.inl rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, hq, hr, one_div_pos.mpr hr, ?_, ?_, rfl⟩
    · exact (mul_one_div_cancel hr.ne').symm
    · dsimp only
      rw [div_div_eq_mul_div, div_one, mul_self_sqrt (by linarith)]

/-- Under `|n| < 1/100` the latitude the ellipsoidal inverse returns is within `1600 n^7` of the one projected. -/
theorem Laea.lat_near (o : Laea ℝ) (hn : |o.n| < 1 / 100) (phi : ℝ) : |o.lat phi - phi| ≤ 1600 * |o.n| ^ 7 := by
  unfold Laea.lat Laea.beta
  exact Gen.projmath.authalic_round_trip_program hn _ _ _ _ _ _

end ProjModel.Gen.projections.laea

namespace ProjModel.Gen.projections.FullI

open Real LemmasB LotC

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame built from parameters without `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_full (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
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

/-- What a sphere and an ellipsoid of a built frame satisfy. -/
private theorem frame_facts (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) :
    0 < f.k0 ∧ |f.phi0| ≤ π / 2 ∧ 0 ≤ f.earth.e ∧ f.earth.e < 1 ∧ f.earth.es = f.earth.e * f.earth.e := by
  obtain ⟨v, hk, hp, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  exact ⟨hk, hp, v.e0, v.e1, by rw [v.es, sq]⟩

/-- `+proj=aeqd` on a sphere without `+guam`, the four aspects. -/
theorem aeqd_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es = 0) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x)
    (h2 : lamOf f c.x ≤ π)
    (far : 1.0e-10 ≤ √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨-, hp, -⟩ := frame_facts params f hf
  obtain ⟨o, hbo, built, -, -⟩ := aeqd.build_sphere params f hgu hes hp
  rw [hbo] at hb
  cases hb
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  have far' : (aeqd.EPS10 : ℝ) ≤ √(x ^ 2 + y ^ 2) := by rw [ex, ey]; exact far
  have obl : o.mode = .Oblique ∨ o.mode = .Equator →
      aeqd.Aeqd.inverse o x y = .ok (lamOf f c.x, c.y) := fun hm => by
    exact aeqd.Aeqd.round_trip_oblique o built hm _ _ x y h1 h2 hy far' hF
  have pol : o.mode = .North ∨ o.mode = .South → aeqd.Aeqd.inverse o x y = .ok (lamOf f c.x, c.y) := fun hm =>
    aeqd.Aeqd.round_trip_polar o built.geodesic built.meridian built.guam hm _ _ x y h1 h2 hy far' hF
  cases hm : o.mode with
  | North => exact pol (Or.inl hm)
  | South => exact pol (Or.inr hm)
  | Oblique => exact obl (Or.inl hm)
  | Equator => exact obl (Or.inr hm)

/-- `+proj=laea +lat_0=±90` on an ellipsoid: longitude and height exactly; the latitude is what the authalic series
gives for the authalic latitude of the forward. -/
theorem laea_polar_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es ≠ 0) (hp : |f.phi0| = π / 2) (hg : f.geoc = false) :
    ∃ o : laea.Laea ℝ, st.forward = (Gen.engine.classic_step f (laea.Laea.toKernel o)).forward ∧
      (|f.earth.n'| < 1 / 100 → ∀ phi, |o.lat phi - phi| ≤ 1600 * |f.earth.n'| ^ 7) ∧ ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → -π < lamOf f c.x → lamOf f c.x ≤ π →
      |laea.Laea.beta o c.y| < π / 2 →
      0 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2) →
      st.forward c = .ok d → st.inverse d = .ok { c with y := o.lat c.y } := by
  obtain ⟨-, -, e0, e1, hee⟩ := frame_facts params f hf
  obtain ⟨o, hbo, built, hm, hnn⟩ := laea.build_polar_n params f hes hee e0 e1 hp
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  have pm : o.mode = .North ∨ o.mode = .South := by
    rw [hm]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨o, rfl, fun h p => by rw [← hnn] at h ⊢; exact laea.Laea.lat_near o h p, fun c d hx hy h1 h2 hβ far ok => ?_⟩
  refine classic_full params f hf hg _ c d _ hx hy ok fun x y hF ex ey => ?_
  exact laea.Laea.ellipsoid_polar o 0 built pm _ _ x y h1 h2 hβ (by rw [ex, ey]; exact far) hF

/-- `+proj=laea +lat_0=0` on an ellipsoid. -/
theorem laea_equator_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es ≠ 0) (hp : f.phi0 = 0) (hg : f.geoc = false) :
    ∃ o : laea.Laea ℝ, st.forward = (Gen.engine.classic_step f (laea.Laea.toKernel o)).forward ∧ 0 < o.dd ∧
      (|f.earth.n'| < 1 / 100 → ∀ phi, |o.lat phi - phi| ≤ 1600 * |f.earth.n'| ^ 7) ∧ ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 →
      -π < lamOf f c.x → lamOf f c.x ≤ π → |laea.Laea.beta o c.y| < π / 2 →
      1.0e-10 ≤ √((((f.to_meter * d.x - f.x0) * f.earth.ra) / o.dd) ^ 2 +
        (((f.to_meter * d.y - f.y0) * f.earth.ra) * o.dd) ^ 2) →
      st.forward c = .ok d → st.inverse d = .ok { c with y := o.lat c.y } := by
  obtain ⟨-, -, e0, e1, hee⟩ := frame_facts params f hf
  obtain ⟨o, hbo, hm, he, hs, hq, hr, hd, hxm, hym, hnn⟩ := laea.build_equator_n params f hes hee e0 e1 hp
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  refine ⟨o, rfl, hd, fun h p => by rw [← hnn] at h ⊢; exact laea.Laea.lat_near o h p, fun c d hx hy h1 h2 hβ far ok => ?_⟩
  refine classic_full params f hf hg _ c d _ hx hy ok fun x y hF ex ey => ?_
  exact laea.Laea.equator_round_trip o hm he hs hq hr hd hxm hym _ _ x y h1 h2 hβ (by rw [ex, ey]; exact far) hF

/-- `+proj=gstmerc` on a sphere, origin away from the poles. `o` is the step built. -/
theorem gstmerc_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ellip.build "gstmerc" params f = .ok (some st))
    (hes : f.earth.e = 0) (hp : |f.phi0| < π / 2) (hg : f.geoc = false) :
    ∃ o : ellip.Gstmerc ℝ, st = Gen.engine.classic_step f (ellip.Gstmerc.toKernel o) ∧ 1 ≤ o.n1 ∧ ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| < π / 2 → |o.n1 * lamOf f c.x| < π / 2 →
      |tan c.y| < 2 ^ 27 → st.forward c = .ok d → st.inverse d = .ok c := by
  obtain ⟨hk, -, -, -, -⟩ := frame_facts params f hf
  have v := (Gen.engine.Frame.from_params_sound params f hf).1
  have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  obtain ⟨o, hbo, n1, n2, he, -⟩ := ellip.build_gstmerc params f es0 es1 (ne_of_gt hk) hp
  rw [hbo] at hb
  cases hb
  refine ⟨o, rfl, n1, fun c d hx hy hl ht ok => ?_⟩
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF _ _ => ?_
  exact ellip.Gstmerc.round_trip_sphere o (by rw [he, hes]) (by linarith) n2 _ _ x y hl hy ht hF

end ProjModel.Gen.projections.FullI
