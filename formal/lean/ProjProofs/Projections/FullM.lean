import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.TmercMeridian
import ProjProofs.Core.EngineUtm
import ProjModel.Gen.engine.s02
import ProjModel.Gen.tmerc.s01

/-! # Final round trip of `utm` on the central meridian of the zone -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullM

open Real LemmasB LotC
open ProjModel.Gen.tmerc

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


private def Utm (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) : Prop :=
  ∃ lam0 y0 : ℝ, st = Gen.engine.classic_tmerc { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 }

/-- With the exact algorithm, a successful `+proj=utm` is the exact transverse Mercator with origin on the equator,
`k0 = 0.9996` and false easting 500 km. -/
theorem utm_build (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : Gen.engine.build_utm params f = .ok st) (ha : Gen.engine.tmerc_algo (α := ℝ) params = .ok .Exact) :
    ∃ lam0 y0 : ℝ, st = Gen.engine.classic_tmerc
      { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold Gen.engine.build_utm at hb
  simp only [ha, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | (cases hb; exact ⟨_, _, by rw [z]⟩)

/-- `+proj=utm +algo=exact` (or any way to the exact algorithm), points on the central meridian of the zone: the
longitude and height come back exactly and the latitude within `32100 n^7`. `lam0` is the central meridian built. -/
theorem utm_meridian_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_utm params f = .ok st)
    (ha : Gen.engine.tmerc_algo (α := ℝ) params = .ok .Exact) (hn : |f.earth.n'| ≤ 1 / 100) (hg : f.geoc = false) :
    ∃ lam0 y0 : ℝ, st = Gen.engine.classic_tmerc
      { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } ∧ ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| < π / 2 →
      lamOf { f with lam0 := lam0 } c.x = 0 → st.forward c = .ok d →
      ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 32100 * |f.earth.n'| ^ 7 := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have haa : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨lam0, y0, rfl⟩ := utm_build params f st hb ha
  refine ⟨lam0, y0, rfl, fun c d hx hy central ok => ?_⟩
  have z : (0.0 : ℝ) = 0 := by norm_num
  have hk : (0.9996 : ℝ) ≠ 0 := by norm_num
  obtain ⟨yy, p, hF, hI, bnd⟩ := Tmerc.meridian_round_trip f.earth (0.0 : ℝ) 0 0.9996 (0.0 : ℝ) (0.0 : ℝ) hk hn hy
  have kf : (Tmerc.toKernel (Tmerc.from_radians f.earth (0.0 : ℝ) 0 0.9996 (0.0 : ℝ) (0.0 : ℝ))).forward
      (lamOf { f with lam0 := lam0 } c.x) c.y = .ok (0, yy) := by
    rw [central]; change Except.mapError _ (Tmerc.fwd_unit _ 0 c.y) = _; rw [hF]; rfl
  refine ⟨p, ?_, bnd⟩
  refine classic_frame { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } haa hu hv hr hg _
    c d p hx hy.le ok fun x y h _ _ => ?_
  change (Tmerc.toKernel (Tmerc.from_radians f.earth (0.0 : ℝ) 0 0.9996 (0.0 : ℝ) (0.0 : ℝ))).forward
    (lamOf { f with lam0 := lam0 } c.x) c.y = _ at h
  rw [kf] at h
  cases h
  change (Tmerc.toKernel (Tmerc.from_radians f.earth (0.0 : ℝ) 0 0.9996 (0.0 : ℝ) (0.0 : ℝ))).inverse 0 yy =
    .ok (lamOf { f with lam0 := lam0 } c.x, p)
  rw [central]; change Except.mapError _ (Tmerc.inv_unit _ 0 yy) = _; rw [hI]; rfl

end ProjModel.Gen.projections.FullM
