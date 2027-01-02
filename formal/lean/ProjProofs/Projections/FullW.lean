import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Sphere2
import ProjProofs.Projections.Sphere3
import ProjProofs.Projections.Ccon
import ProjProofs.Projections.Geos
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.sphere3.s02
import ProjModel.Gen.projections.ccon.s02
import ProjModel.Gen.projections.geos.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: `aitoff`, `loxim`, spherical `sinu`, `ccon`, `geos` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullW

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

/-- `+proj=aitoff` from the parameters. -/
theorem aitoff_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere3.build "aitoff" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2)
    (h1 : -π < lamOf f c.x) (h2 : lamOf f c.x < π) (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have e : st = Gen.engine.classic_step f (sphere3.Aitoff.toKernel { wintri := false, cosphi1 := 1.0 }) := by
    unfold sphere3.build at hb
    simp only [sphere3.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy.le ok fun x y hF => ?_
  exact sphere3.Aitoff.round_trip { wintri := false, cosphi1 := 1.0 } _ _ x y rfl hy h1 h2 hF

/-- `+proj=loxim` from the parameters, `p` being `lat_1` (0 when absent). -/
theorem loxim_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (lat1 : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.radians params "lat_1" = .ok lat1)
    (hb : sphere2.build "loxim" params f = .ok (some st)) (hp1 : |lat1.getD 0| < π / 2) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2 - 2e-8) (ok : st.forward c = .ok d) :
    st.inverse d = .ok c := by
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
  refine from_frame params f hf hg _ c d c.y hx hy' ok fun x y hF => ?_
  exact sphere2.Loxim.round_trip
    { phi1 := lat1.getD 0, cosphi1 := cos (lat1.getD 0), tanphi1 := tan (π / 4 + 1 / 2 * lat1.getD 0) }
    _ _ x y hp1 rfl (ne_of_gt hcos) hy hF

/-- `+proj=sinu` on a sphere, from the parameters. -/
theorem sinu_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere2.build "sinu" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| < π / 2) (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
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
  refine from_frame params f hf hg _ c d c.y hx hy.le ok fun x y hF => ?_
  rw [o0, o1] at hF ⊢
  exact sphere2.GnSinu.sinusoidal_round_trip _ _ _ _ x y (by rwa [o0, o1] at hxx) hyy hy hF

/-- `+proj=ccon` with `lat_1` in the northern hemisphere, on the cone's side of its apex. -/
theorem ccon_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (lat1 : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.radians params "lat_1" = .ok lat1)
    (hb : ccon.build "ccon" params f = .ok (some st)) (hs : sin (lat1.getD 0) ≠ 0) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (h1 : -π < lamOf f c.x * sin (lat1.getD 0)) (h2 : lamOf f c.x * sin (lat1.getD 0) ≤ π)
    (hp : |c.y - lat1.getD 0| < π / 2)
    (north : 0 < sin (lat1.getD 0) → tan (c.y - lat1.getD 0) < cos (lat1.getD 0) / sin (lat1.getD 0))
    (south : sin (lat1.getD 0) < 0 → cos (lat1.getD 0) / sin (lat1.getD 0) < tan (c.y - lat1.getD 0))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have e : st = Gen.engine.classic_step f (ccon.Ccon.toKernel
      { phi1 := lat1.getD 0, cot_phi1 := cos (lat1.getD 0) / sin (lat1.getD 0), sin_phi1 := sin (lat1.getD 0) }) := by
    unfold ccon.build at hb
    simp only [ne_eq, not_true_eq_false, ite_false, hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hb
    split at hb
    · cases hb
    cases hb
    num_goal
    try simp only [o0]
  subst e
  refine from_frame params f hf hg _ c d c.y hx hy ok fun x y hF => ?_
  rcases lt_or_gt_of_ne hs with h | h
  · exact ccon.Ccon.round_trip_south
      { phi1 := lat1.getD 0, cot_phi1 := cos (lat1.getD 0) / sin (lat1.getD 0), sin_phi1 := sin (lat1.getD 0) }
      h _ _ x y h1 h2 hp (south h) hF
  · exact ccon.Ccon.round_trip_north
      { phi1 := lat1.getD 0, cot_phi1 := cos (lat1.getD 0) / sin (lat1.getD 0), sin_phi1 := sin (lat1.getD 0) }
      h _ _ x y h1 h2 hp (north h) hF

/-- A successful `+proj=geos` satisfies `Geos.Built`. -/
theorem geos_built (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (es0 : 0 ≤ f.earth.es) (es1 : f.earth.es < 1) (hb : geos.build "geos" params f = .ok (some st)) :
    ∃ (o : geos.Geos ℝ) (r : ℝ), st = Gen.engine.classic_step f (geos.Geos.toKernel o) ∧ o.Built r ∧
      (f.earth.es = 0 → o.ellips = false) ∧ (f.earth.es ≠ 0 → o.ellips = true) := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  unfold geos.build at hb
  simp only [ne_eq, not_true_eq_false, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.one_es] at hb
  num_at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | skip
  all_goals
    have hn := ‹¬(_ ∨ _)›
    cases hb
    rw [not_or, not_le] at hn
    have hpos := hn.1
    try rw [o0] at hpos
    by_cases z : f.earth.es = 0
    · have d0 : decide (¬ f.earth.es = 0) = false := by simp [z]
      first
        | exact absurd ‹(decide ¬f.earth.es = 0) = true› (by simp [z])
        | (refine ⟨_, 1, rfl, ⟨one_pos, fun _ => rfl, ?_, ?_, ?_, hpos, rfl, rfl⟩, fun _ => d0, fun h => absurd z h⟩
           all_goals simp [d0])
    · have d1 : decide (¬ f.earth.es = 0) = true := by simp [z]
      have w : 0 < 1 - f.earth.es := by linarith
      first
        | exact absurd d1 ‹¬(decide ¬f.earth.es = 0) = true›
        | (refine ⟨_, √(1 - f.earth.es), rfl, ⟨sqrt_pos.mpr w, fun h => absurd (d1.symm.trans h) (by decide), ?_, ?_,
             ?_, hpos, rfl, rfl⟩, fun h => absurd h z, fun _ => d1⟩
           all_goals simp [d1, o1, sq_sqrt w.le])

/-- `+proj=geos` (either `sweep`, sphere or ellipsoid) from the parameters: the forward refuses what the satellite
does not see, on the sphere as on the ellipsoid. -/
theorem geos_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : geos.build "geos" params f = .ok (some st))
    (hg : f.geoc = false) :
    ∃ o : geos.Geos ℝ, st = Gen.engine.classic_step f (geos.Geos.toKernel o) ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.x| < π - 1.0e-12 → |c.y| < π / 2 → -π < lamOf f c.x → lamOf f c.x ≤ π →
      st.forward c = .ok d → st.inverse d = .ok c := by
  obtain ⟨v, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  obtain ⟨o, r, rfl, built, -⟩ := geos_built params f st es0 es1 hb
  refine ⟨o, rfl, fun c d hx hy h1 h2 ok => ?_⟩
  refine from_frame params f hf hg _ c d c.y hx hy.le ok fun x y hF => ?_
  exact geos.Geos.round_trip o r built _ _ x y h1 h2 hy hF

end ProjModel.Gen.projections.FullW
