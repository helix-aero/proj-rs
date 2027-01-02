import ProjProofs.Core.Infinite
import ProjProofs.Projections.ImwP
import ProjProofs.Projections.RestImw
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.ProjmathSeries
import ProjProofs.Core.Frame

/-! # `+proj=imw_p` from its parameters: the equator and the central meridian -/

namespace ProjModel.Gen.projections.imw_p

open Real LemmasB LotC

/-- Whatever `+lat_1`, `+lat_2`, `+lon_1` and the ellipsoid: the equator is drawn as a horizontal straight line, and the
central meridian as the vertical line `x = x_0` (in output units). -/
theorem imw_p_lines_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : build "imw_p" params f = .ok (some st)) (hr : f.prepare = .Run) (hg : f.geoc = false)
    :
    ∃ line : ℝ, ∀ (c d : Gen.engine.Coord ℝ), |c.x| ≤ π → |c.y| ≤ π / 2 → st.forward c = .ok d →
      (c.y = 0 → d.y = line) ∧
      ((if f.over then c.x - f.from_greenwich - f.lam0
        else Gen.angle.adjlon (c.x - f.from_greenwich - f.lam0)) = 0 → d.x = f.fr_meter * f.x0) := by
  obtain ⟨o, a, b, rfl, -, -, -, -, -, hm, -⟩ := build_pointsE7 params f st hb
  have hs : o.meridian.to_mu.size ≤ Rs.loopFuel := by
    rw [hm]
    have size : ∀ i j, ((Gen.projmath.auxlat_coeffs f.earth.n' i j).getD default).size ≤ Rs.loopFuel := by
      intro i j
      cases h : Gen.projmath.auxlat_coeffs f.earth.n' i j with
      | none => exact Nat.zero_le _
      | some t => rw [Option.getD_some, Gen.projmath.coeffs_size _ i j t h]; simp [Rs.loopFuel]
    exact size _ _
  refine ⟨f.fr_meter * (f.earth.a * o.p_coeff + f.y0), fun c d hx hy ok => ?_⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = if f.over then c.x - f.from_greenwich - f.lam0
      else Gen.angle.adjlon (c.x - f.from_greenwich - f.lam0) := ⟨_, rfl⟩
  rw [← hlam]
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lam, c.y) := by
    rw [Gen.engine.prepare_forward_ok f c.x c.y hr hg hx hy, hlam]
  have fw : (Gen.engine.classic_step f (Imw.toKernel o)).forward c = Gen.engine.Classic.forward ⟨f, Imw.toKernel o, none⟩ c :=
    rfl
  rw [fw] at ok
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : (Imw.toKernel o).forward lam c.y with
  | error e => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    constructor
    · intro h0
      rw [h0] at hF
      have hy0 : y = o.p_coeff := Imw.equator o lam x y hs hF
      simp only [num_mul, num_add, hy0, Gen.ellipsoid.Ellipsoid.a']
    · intro hl
      rw [hl] at hF
      have hx0 : x = 0 := Imw.central_meridianE7 o c.y x y hF
      simp only [num_mul, num_add, hx0, mul_zero, zero_add]

end ProjModel.Gen.projections.imw_p
