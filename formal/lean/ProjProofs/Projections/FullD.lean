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

/-! # Final round trips: built from parameters, frame included (`tmerc`, `sterea`, `laea`, `ortho`) -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullD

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

/-- `+proj=tmerc` on a sphere, whatever `+algo`: parameters to coordinates and back. -/
theorem tmerc_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_tmerc params f = .ok st)
    (hes : f.earth.es = 0) (c d : Gen.engine.Coord ℝ) (hlon : |c.x - f.from_greenwich| < π - 1.0e-12)
    (hlat : |c.y| < π / 2) (hx : 0.11 ≤ |cos c.y * sin (Gen.angle.adjlon (c.x - f.from_greenwich - f.lam0))|)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨v, hk, -, -, hu, hv, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  unfold Gen.engine.build_tmerc at hb
  simp only [bind, Except.bind, pure, Except.pure] at hb
  cases ha : Gen.engine.tmerc_algo (α := ℝ) params with
  | error e => rw [ha] at hb; cases hb
  | ok algo =>
    have z : Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
      rw [num_eq]; show f.earth.es = 0.0; rw [hes]; norm_num
    simp only [ha] at hb
    erw [if_pos z] at hb
    cases hb
    exact Gen.engine.sphere_tmerc_step_round_trip f c d v.a hk hu hv hlon hlat hx ok

/-- `+proj=sterea` on an ellipsoid: longitude and height exactly; the latitude is the Gauss series applied to the exact
conformal latitude. `n` is the Gauss constant built. -/
theorem sterea_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sterea.build "sterea" params f = .ok (some st))
    (hp : |f.phi0| < π / 2) (hg : f.geoc = false) :
    ∃ o : sterea.Sterea ℝ, st = Gen.engine.classic_step_batch f (sterea.Sterea.toKernel o) default ∧ 0 < o.gauss.c ∧ o.gauss.e = f.earth.e ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.x| < π - 1.0e-12 → |c.y| < π / 2 → -π < o.gauss.c * lamOf f c.x → o.gauss.c * lamOf f c.x ≤ π →
      0 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2) →
      st.forward c = .ok d → st.inverse d = .ok { c with y := (
        Gen.projmath.auxlat_convert (2 * arctan (krovak.chi o.gauss.e c.y) - π / 2) o.gauss.cgb) } := by
  obtain ⟨hk, -, e0, e1, -⟩ := frame_facts params f hf
  obtain ⟨o, χ, hbo, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, oe, -⟩ :=
    sterea.build_built params f e0 e1 hp hk
  rw [hbo] at hb
  cases hb
  refine ⟨o, rfl, a1, oe, fun c d hx hy h1 h2 far ok => ?_⟩
  have built : o.Built χ := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  refine classic_full params f hf hg _ c d _ hx hy.le ok fun x y hF ex ey => ?_
  exact sterea.Sterea.round_trip o χ built _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- `+proj=laea` on a sphere, the four aspects. -/
theorem laea_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x) (h2 : lamOf f c.x ≤ π)
    (far : 1.0e-10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨-, hp, -⟩ := frame_facts params f hf
  obtain ⟨o, hbo, built, -⟩ := laea.build_sphere params f hes hp
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  cases hm : o.mode with
  | North => exact laea.Laea.round_trip_polar o built.1 (Or.inl hm) _ _ x y h1 h2 hy hF
  | South => exact laea.Laea.round_trip_polar o built.1 (Or.inr hm) _ _ x y h1 h2 hy hF
  | Oblique => exact laea.Laea.round_trip_oblique o built (Or.inl hm) _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF
  | Equator => exact laea.Laea.round_trip_oblique o built (Or.inr hm) _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- `+proj=ortho` on a sphere, oblique aspect: the visible hemisphere comes back. -/
theorem ortho_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (ob1 : 1e-10 < |f.phi0|) (ob2 : 1e-10 < |(|f.phi0| - π / 2)|)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x)
    (h2 : lamOf f c.x ≤ π) (vis : 0 ≤ sin f.phi0 * sin c.y + cos f.phi0 * cos c.y * cos (lamOf f c.x))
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
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .Oblique ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have lt : |f.phi0| < π / 2 := lt_of_not_pole hp fun h => by linarith
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun _ => ⟨lt, rfl, rfl⟩⟩, ?_, rfl, ?_⟩
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real]
      rw [if_neg (not_le.mpr ob2), if_pos ob1]
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · intro _; rw [hphi]; exact vis
  · have := far o rfl
    rw [ex, ey]; exact this

end ProjModel.Gen.projections.FullD
