import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.EngineCartStep
import ProjProofs.Core.UnitsCreate
import ProjProofs.Projections.Conversions
import ProjProofs.Projections.Topocentric
import ProjProofs.Projections.ModelsTopocentricBuild
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.conversions.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from parameters: `cart`, `topocentric`, `unitconvert` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullH

open Real LemmasB LotC

/-- `+proj=cart` from the parameters: a point of the ellipsoid (height 0) comes back. -/
theorem cart_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_cart params f = .ok st)
    (hg : f.geoc = false) (ho : f.over = false) (c d : Gen.engine.Coord ℝ) (hz : c.z = 0)
    (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (h6 : 1.0e-6 ≤ cos c.y)
    (hl : |c.x - f.from_greenwich - f.lam0| < π) (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨v, -, -, -, hu, -, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  cases hb
  have f1 : (0 : ℝ) ≤ 1 - f.earth.f := by linarith [v.f1]
  have s : Gen.engine.Sane f.earth := by
    refine ⟨v.a, ?_, ?_, ?_, ?_⟩
    · rw [v.es]; positivity
    · rw [v.es]; nlinarith [v.e0, v.e1]
    · rw [v.es_f, show 1 - f.earth.f * (2 - f.earth.f) = (1 - f.earth.f) ^ 2 by ring, sqrt_sq f1]; ring
    · exact eq_one_div_of_mul_eq_one_left v.ra
  exact Gen.engine.CartStep.round_trip ⟨f⟩ c d s hu hr hg ho hz hx hy h6 hl ok

/-- `+proj=topocentric`: every accepted parameter set is undone by its inverse, everywhere. -/
theorem topocentric_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : topocentric.build "topocentric" params f = .ok (some st)) (c q : Gen.engine.Coord ℝ)
    (ok : st.forward c = .ok q) : st.inverse q = .ok c := by
  obtain ⟨o, rfl, ⟨lam, phi, h⟩, -⟩ := topocentric.build_at params f st hb
  exact topocentric.Topo.round_trip o lam phi h c q ok

/-- `+proj=unitconvert` without `t_in`/`t_out`, from the parameters: inverse(forward(p)) = p, whatever the units. -/
theorem unitconvert_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f)
    (hb : conversions.build "unitconvert" params f = .ok (some st))
    (t1 : conversions.parse_time (α := ℝ) params "t_in" = .ok none)
    (t2 : conversions.parse_time (α := ℝ) params "t_out" = .ok none)
    (hg : f.geoc = false) (hm : f.from_greenwich + f.lam0 = 0) (hz : f.z0 = 0) (hv : f.vfr_meter = 1)
    (hw : f.lon_wrap = none)
    (c q : Gen.engine.Coord ℝ) (hx : |c.x| < π) (ok : st.forward c = .ok q) : st.inverse q = .ok c := by
  unfold conversions.build at hb
  simp only [bind, Except.bind, pure, Except.pure] at hb
  cases hu : conversions.UnitConvert.create params f with
  | error e => rw [hu] at hb; cases hb
  | ok u =>
    rw [hu] at hb
    cases hb
    obtain ⟨a, b, c1, c2, c3, c4, -, c6, cw, c7, c8⟩ := conversions.UnitConvert.create_spec params f u hu
    rw [t1] at c7; rw [t2] at c8
    refine conversions.UnitConvert.round_trip u c q a b (by injection c7 with h; exact h.symm)
      (by injection c8 with h; exact h.symm) (fun _ => ⟨by rw [c4, hv], by rw [c3, hz], by rw [cw, hw]⟩)
      (fun _ => ⟨by rw [c6, hg], by rw [c2, c1, hm], Or.inr hx⟩) ok

end ProjModel.Gen.projections.FullH
