import ProjProofs.Projections.ImwP
import ProjProofs.Projections.RestImw
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame

/-! # `+proj=imw_p` from its parameters: the equator and the central meridian -/

namespace ProjModel.Gen.projections.imw_p

open Real LemmasB LotC

/-- Whatever `+lat_1`, `+lat_2`, `+lon_1` and the ellipsoid: the equator is the line `y = y_0`, true to scale along it,
and off the equator the central meridian is the line `x = x_0` (in output units). -/
theorem imw_p_lines_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : build "imw_p" params f = .ok (some st)) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (c : Gen.engine.Coord ℝ) (hx : |c.x| ≤ π) (hy : |c.y| ≤ π / 2) (lam : ℝ)
    (hlam : lam = if f.over then c.x - f.from_greenwich - f.lam0
      else Gen.angle.adjlon (c.x - f.from_greenwich - f.lam0)) :
    (c.y = 0 → st.forward c = .ok { c with x := f.fr_meter * (f.earth.a * lam + f.x0), y := f.fr_meter * f.y0, z := f.vfr_meter * (c.z + f.z0) }) ∧
    (c.y ≠ 0 → lam = 0 → ∀ d, st.forward c = .ok d → d.x = f.fr_meter * f.x0) := by
  obtain ⟨o, a, b, rfl, -⟩ := build_pointsE7 params f st hb
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lam, c.y) := by
    rw [Gen.engine.prepare_forward_ok f c.x c.y hr hg hx hy, hlam]
  have fw : (Gen.engine.classic_step f (Imw.toKernel o)).forward c = Gen.engine.Classic.forward ⟨f, Imw.toKernel o, none⟩ c :=
    rfl
  constructor
  · intro h0
    have hF : (Imw.toKernel o).forward lam c.y = .ok (lam, 0) := by rw [h0]; exact Imw.equator o lam
    rw [fw]
    unfold Gen.engine.Classic.forward
    simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure, hF,
      num_mul, num_add, mul_zero, zero_add, Gen.ellipsoid.Ellipsoid.a']
  · intro h0 hl d ok
    rw [fw] at ok
    unfold Gen.engine.Classic.forward at ok
    simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
    cases hF : (Imw.toKernel o).forward lam c.y with
    | error e => rw [hF] at ok; cases ok
    | ok p =>
      obtain ⟨x, y⟩ := p
      have h0x : x = 0 := by
        rw [hl] at hF
        exact Imw.central_meridianE7 o c.y x y h0 hF
      rw [hF] at ok
      cases ok
      simp only [num_mul, num_add, h0x, mul_zero, zero_add]

end ProjModel.Gen.projections.imw_p
