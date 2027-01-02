import ProjProofs.Projections.GlobeMeridian
import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Eqc
import ProjProofs.Projections.Cea
import ProjProofs.Projections.SphAOeaBuild
import ProjProofs.Projections.Oea
import ProjModel.Gen.projections.eqc.s02
import ProjModel.Gen.projections.cea.s02
import ProjModel.Gen.projections.oea.s02

/-! # Final round trips: built from parameters, frame included (`eqc`, `cea`, `oea`) -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullE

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

/-- `+proj=eqc`, sphere and ellipsoid: exact on the sphere; on the ellipsoid the longitude and height are exact and the
latitude is the meridian arc series inverted on itself, no farther than the pole. -/
theorem eqc_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : eqc.build params f = .ok st) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (ok : st.forward c = .ok d) :
    (f.earth.es = 0 → st.inverse d = .ok c) ∧
    (f.earth.es ≠ 0 → |f.earth.n'| ≤ 1 / 100 → st.inverse d = .ok { c with y := globe.cap ((Gen.projmath.Meridian.new f.earth.n').inverse
      ((Gen.projmath.Meridian.new f.earth.n').forward c.y)) }) := by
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
    refine classic_full params f hf hg _ c d c.y hx hy ok fun x y hF _ _ => ?_
    exact eqc.Eqc.round_trip_sphere _ _ _ x y (ne_of_gt hcos) rfl hy hF
  · intro hes hn
    have z : ¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
      rw [num_eq]; show ¬ f.earth.es = 0.0
      rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes
    erw [if_neg z] at hb
    cases hb
    refine classic_full params f hf hg _ c d _ hx hy ok fun x y hF _ _ => ?_
    refine eqc.Eqc.round_trip_ellipsoid _ _ _ _ x y ?_ rfl (globe.meridian_near hn hy) hF
    refine ne_of_gt (mul_pos (div_pos (by norm_num) (sqrt_pos.mpr ?_)) hcos)
    have hs := sin_sq_le_one (ts.getD (0.0 : ℝ))
    have e2 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
    have e0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
    show 0 < (1.0 : ℝ) - f.earth.es * sin (ts.getD (0.0 : ℝ)) * sin (ts.getD (0.0 : ℝ))
    rw [show (1.0 : ℝ) = 1 by norm_num]
    nlinarith [sq_nonneg (sin (ts.getD (0.0 : ℝ)))]

/-- `+proj=cea` on a sphere, with a standard parallel inside `(-π/2, π/2)` or none. -/
theorem cea_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : ∀ t, ts = some t → |t| < π / 2)
    (hb : cea.build "cea" params f = .ok (some st)) (hes : f.earth.es = 0) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (ok : st.forward c = .ok d) :
    st.inverse d = .ok c := by
  obtain ⟨hk, -⟩ := frame_facts params f hf
  have z : Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show f.earth.es = 0.0; rw [hes]; norm_num
  have ell : decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ)) = false :=
    decide_eq_false (not_not.mpr z)
  obtain ⟨o, rfl, k0, hs⟩ : ∃ o : cea.Cea ℝ, st = Gen.engine.classic_step f (cea.Cea.toKernel o) ∧ o.k0 ≠ 0 ∧
      o.ellips = false := by
    unfold cea.build at hb
    simp only [ne_eq, not_true_eq_false, ite_false, hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, ell, Bool.false_eq_true] at hb
    cases ts with
    | none =>
      simp only at hb
      cases hb
      exact ⟨_, rfl, ne_of_gt hk, rfl⟩
    | some t =>
      simp only at hb
      split at hb
      · cases hb
      cases hb
      obtain ⟨l, u⟩ := abs_lt.mp (ht t rfl)
      exact ⟨_, rfl, ne_of_gt (cos_pos_of_mem_Ioo ⟨l, u⟩), rfl⟩
  refine classic_full params f hf hg _ c d c.y hx hy ok fun x y hF _ _ => ?_
  exact cea.Cea.round_trip o _ _ x y k0 hs hy hF

/-- `+proj=oea` with `+m` and `+n` at least 2: off the two singular points of the rotated frame, the forward answers and
the inverse gives the point back. -/
theorem oea_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : oea.build "oea" params f = .ok (some st))
    (hg : f.geoc = false) :
    ∃ o : oea.Oea ℝ, st = Gen.engine.classic_step f o.toKernel ∧ (2 ≤ o.m → 2 ≤ o.n →
      ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → (1 : ℝ) / 10 ^ 49 ≤ cos c.y →
        -π < lamOf f c.x → lamOf f c.x ≤ π →
        (o.sp0 * sin c.y + o.cp0 * cos c.y * cos (lamOf f c.x)) ^ 2 ≤ 1 - 1 / 10 ^ 98 →
        st.forward c = .ok d → st.inverse d = .ok c) := by
  obtain ⟨o, rfl, -, -, hp, a, b, cc, dd, e, g⟩ := oea.build_ok params f st hb
  refine ⟨o, rfl, fun hm hn c d hx hy hcp h1 h2 hC ok => ?_⟩
  refine classic_full params f hf hg _ c d c.y hx hy ok fun x y hF _ _ => ?_
  obtain ⟨x', y', hf', hi⟩ := oea.Oea.round_trip o _ _ _ hp hm hn a b cc dd e g hy hcp h1 h2 rfl hC
  change oea.Oea.forward o (lamOf f c.x) c.y = .ok (x, y) at hF
  rw [hF] at hf'
  cases hf'
  exact hi

end ProjModel.Gen.projections.FullE
