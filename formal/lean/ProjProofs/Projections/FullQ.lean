import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.EngineSphereTmerc
import ProjProofs.Projections.EllASterea
import ProjProofs.Projections.EllALaeaS
import ProjProofs.Projections.EllABuild
import ProjProofs.Projections.Sterea
import ProjProofs.Projections.Laea
import ProjProofs.Projections.Ortho
import ProjModel.Gen.engine.s02

/-! # Final round trips of spherical `ortho`, equatorial and polar aspects -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullQ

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

/-- `+proj=ortho +lat_0=0` on a sphere: the visible hemisphere comes back. -/
theorem ortho_equator_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (h0 : f.phi0 = 0)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x)
    (h2 : lamOf f c.x ≤ π) (vis : 0 ≤ cos c.y * cos (lamOf f c.x))
    (far : ∀ o : ortho.Ortho ℝ, st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) → 1.0e-10 <
      √((ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).1 ^ 2 +
        (ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).2 ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨hk, hp, -⟩ := frame_facts params f hf
  obtain ⟨a, ha⟩ : ∃ a, Gen.engine.Params.radians (α := ℝ) params "alpha" = .ok a := by
    cases h : Gen.engine.Params.radians (α := ℝ) params "alpha" with
    | ok a => exact ⟨a, rfl⟩
    | error e => unfold ortho.build at hb; simp only [h, bind, Except.bind] at hb; cases hb
  obtain ⟨o, rfl, built, mode, hphi, es⟩ : ∃ o : ortho.Ortho ℝ,
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .Equator ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have hpi : (1e-10 : ℝ) < π / 2 := by
      have := pi_gt_three
      norm_num; linarith
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun _ => ⟨by rw [h0, abs_zero]; positivity, rfl, rfl⟩⟩, ?_, rfl, ?_⟩
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real]
      have n1 : ¬ |(|f.phi0| - π / 2)| ≤ 1e-10 := by
        rw [h0, abs_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]; exact not_le.mpr hpi
      have n2 : ¬ (1e-10 : ℝ) < |f.phi0| := by rw [h0, abs_zero]; norm_num
      rw [if_neg n1, if_neg n2]
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · intro _; exact vis
  · rw [mode]; intro h; cases h
  · have := far o rfl
    rw [ex, ey]; exact this

/-- `+proj=ortho +lat_0=90` on a sphere: the northern hemisphere comes back. -/
theorem ortho_north_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (h0 : f.phi0 = π / 2)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x)
    (h2 : lamOf f c.x ≤ π) (vis : 0 ≤ c.y)
    (far : ∀ o : ortho.Ortho ℝ, st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) → 1.0e-10 <
      √((ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).1 ^ 2 +
        (ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).2 ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨hk, hp, -⟩ := frame_facts params f hf
  obtain ⟨a, ha⟩ : ∃ a, Gen.engine.Params.radians (α := ℝ) params "alpha" = .ok a := by
    cases h : Gen.engine.Params.radians (α := ℝ) params "alpha" with
    | ok a => exact ⟨a, rfl⟩
    | error e => unfold ortho.build at hb; simp only [h, bind, Except.bind] at hb; cases hb
  obtain ⟨o, rfl, built, mode, hphi, es⟩ : ∃ o : ortho.Ortho ℝ,
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .North ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have n1 : |(|f.phi0| - π / 2)| ≤ 1e-10 := by
      rw [h0, abs_of_pos (by positivity : (0 : ℝ) < π / 2), sub_self, abs_zero]; norm_num
    have n2 : ¬ f.phi0 < 0 := by rw [h0]; exact not_lt.mpr (by positivity)
    have nm : (if |(|f.phi0| - π / 2)| ≤ 1e-10 then (if f.phi0 < 0 then ortho.Mode.South else ortho.Mode.North)
        else if 1e-10 < |f.phi0| then ortho.Mode.Oblique else ortho.Mode.Equator) = ortho.Mode.North := by
      rw [if_pos n1, if_neg n2]
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun h => ?_⟩, ?_, rfl, ?_⟩
    rotate_left
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      exact nm
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
    · exfalso
      revert h
      dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      rw [nm]
      intro h
      cases h
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · intro _; exact vis
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · have := far o rfl
    rw [ex, ey]; exact this

/-- `+proj=ortho +lat_0=-90` on a sphere: the southern hemisphere comes back. -/
theorem ortho_south_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (h0 : f.phi0 = -(π / 2))
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x)
    (h2 : lamOf f c.x ≤ π) (vis : c.y ≤ 0)
    (far : ∀ o : ortho.Ortho ℝ, st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) → 1.0e-10 <
      √((ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).1 ^ 2 +
        (ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).2 ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨hk, hp, -⟩ := frame_facts params f hf
  obtain ⟨a, ha⟩ : ∃ a, Gen.engine.Params.radians (α := ℝ) params "alpha" = .ok a := by
    cases h : Gen.engine.Params.radians (α := ℝ) params "alpha" with
    | ok a => exact ⟨a, rfl⟩
    | error e => unfold ortho.build at hb; simp only [h, bind, Except.bind] at hb; cases hb
  obtain ⟨o, rfl, built, mode, hphi, es⟩ : ∃ o : ortho.Ortho ℝ,
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .South ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have n1 : |(|f.phi0| - π / 2)| ≤ 1e-10 := by
      rw [h0, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < π / 2), sub_self, abs_zero]; norm_num
    have n2 : f.phi0 < 0 := by rw [h0]; exact neg_lt_zero.mpr (by positivity)
    have nm : (if |(|f.phi0| - π / 2)| ≤ 1e-10 then (if f.phi0 < 0 then ortho.Mode.South else ortho.Mode.North)
        else if 1e-10 < |f.phi0| then ortho.Mode.Oblique else ortho.Mode.Equator) = ortho.Mode.South := by
      rw [if_pos n1, if_pos n2]
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun h => ?_⟩, ?_, rfl, ?_⟩
    rotate_left
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      exact nm
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
    · exfalso
      revert h
      dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      rw [nm]
      intro h
      cases h
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · rw [mode]; intro h; cases h
  · intro _; exact vis
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · have := far o rfl
    rw [ex, ey]; exact this

end ProjModel.Gen.projections.FullQ
