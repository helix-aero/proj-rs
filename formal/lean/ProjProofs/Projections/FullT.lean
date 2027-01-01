import ProjProofs.Projections.GlobeMeridian
import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Eqdc
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.eqdc.s02
import ProjModel.Gen.engine.s03

/-! # Final round trip of `eqdc` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullT

open Real LemmasB LotC
open ProjModel.Gen.projections.eqdc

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

/-- A successful `+proj=eqdc` is the classic step around some cone, with the meridian series of the ellipsoid or none. -/
theorem eqdc_is_built (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : eqdc.build params f = .ok st) :
    ∃ o : Eqdc ℝ, st = Gen.engine.classic_step f (Eqdc.toKernel o) ∧
      (o.meridian = none ∨ o.meridian = some (Gen.projmath.Meridian.new f.earth.n')) := by
  unfold eqdc.build at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | (cases hb; exact ⟨_, rfl, .inl rfl⟩)
    | (cases hb; exact ⟨_, rfl, .inr rfl⟩)

/-- The latitude found is never refused, for a third flattening up to `1/100`. -/
theorem eqdc_near (f : Gen.engine.Frame ℝ) (o : Eqdc ℝ) (hn : |f.earth.n'| ≤ 1 / 100)
    (hm : o.meridian = none ∨ o.meridian = some (Gen.projmath.Meridian.new f.earth.n')) {phi : ℝ} (h : |phi| ≤ π / 2) :
    |o.back (o.along phi)| ≤ π / 2 + 1e-9 := by
  unfold Eqdc.back Eqdc.along
  rcases hm with e | e <;> simp only [e]
  · linarith [(by norm_num : (0 : ℝ) < 1e-9)]
  · exact globe.meridian_near hn h

/-- `+proj=eqdc` from the parameters, on the side of the apex: longitude and height exactly, latitude `o.back` of the
meridian length `o.along` of the forward (the identity on the sphere). -/
theorem eqdc_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : eqdc.build params f = .ok st) (hg : f.geoc = false)
    (hn : |f.earth.n'| ≤ 1 / 100) :
    ∃ o : Eqdc ℝ, st = Gen.engine.classic_step f (Eqdc.toKernel o) ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → -π < lamOf f c.x * o.n → lamOf f c.x * o.n ≤ π →
      0 < (o.c - o.along c.y) * o.n → st.forward c = .ok d →
      st.inverse d = .ok { c with y := globe.cap (o.back (o.along c.y)) } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨o, rfl, hm⟩ := eqdc_is_built params f st hb
  refine ⟨o, rfl, fun c d hx hy h1 h2 side ok => ?_⟩
  refine classic_frame f ha hu hv hr hg _ c d _ hx hy ok fun x y hF _ _ => ?_
  exact Eqdc.round_trip o _ _ x y h1 h2 side (eqdc_near f o hn hm hy) hF

end ProjModel.Gen.projections.FullT
