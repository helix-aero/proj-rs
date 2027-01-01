import ProjProofs.Core.Infinite
import ProjProofs.Projections.RestLabrd
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame

/-! # `+proj=labrd` from its parameters: the natural origin and the false origin -/

namespace ProjModel.Gen.projections.labrd

open Real LemmasB LotC

/-- Whatever `+azi`, `+k_0` and the ellipsoid: the point on the central meridian at `lat_0` goes to the false origin
(in output units), and the inverse of that point is the input. -/
theorem labrd_origin_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : build "labrd" params f = .ok (some st))
    (hg : f.geoc = false) (c : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (hlam : (if f.over then c.x - f.from_greenwich - f.lam0 else Gen.angle.adjlon (c.x - f.from_greenwich - f.lam0)) = 0)
    (hphi : c.y = f.phi0) :
    st.forward c = .ok { c with x := f.fr_meter * f.x0, y := f.fr_meter * f.y0, z := f.vfr_meter * (c.z + f.z0) } ∧
    st.inverse { c with x := f.fr_meter * f.x0, y := f.fr_meter * f.y0, z := f.vfr_meter * (c.z + f.z0) } = .ok c := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨-, o, a, -, rfl, built⟩ := build_constants params f st hb
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (0, c.y) := by
    rw [Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy, hlam]
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f 0 c.y =
      (if f.over = true then 0 + f.from_greenwich + f.lam0
        else Gen.angle.adjlon (0 + f.from_greenwich + f.lam0), c.y) := by
    unfold Gen.engine.finish_angular
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  have hF : (Labrd.toKernel o).forward 0 c.y = .ok (0, 0) := by
    rw [hphi, ← built.phi0]
    exact Labrd.forward_originE7 o built.p0s built.shift
  have hI : (Labrd.toKernel o).inverse 0 0 = .ok (0, c.y) := by
    rw [hphi, ← built.phi0]
    exact Labrd.inverse_originE7 o built.p0s (by rw [built.phi0, ← hphi]; exact hy) built.shift
  constructor
  · show Gen.engine.Classic.forward ⟨f, Labrd.toKernel o, none⟩ c = _
    unfold Gen.engine.Classic.forward
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure, hF,
      num_mul, num_add, mul_zero, zero_add]
  · show Gen.engine.Classic.inverse ⟨f, Labrd.toKernel o, none⟩ _ = _
    have cancel : ∀ off : ℝ, (f.to_meter * (f.fr_meter * off) - off) * f.earth.ra = 0 := by
      intro off
      rw [← mul_assoc, hu', one_mul, sub_self, zero_mul]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.ra', cancel,
      hI, hg, num_add, bind, Except.bind, pure, Except.pure]
    obtain ⟨X, Y, z, t⟩ := c
    simp only at b1 hz ⊢
    cases ho : f.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true,
      ite_false] at b1 ⊢ <;> simp only [b1, hz]

end ProjModel.Gen.projections.labrd
