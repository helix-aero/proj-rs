import ProjProofs.Core.Cart
import ProjProofs.Core.Framed

/-! # The `cart` step of `engine.rs`, there and back -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine

open LotC

/-- `cart`, then `cart` inverted, gives the longitude and latitude back for a point of the ellipsoid (height 0), for
`cos φ ≥ 1e-6`, geographic latitudes and a longitude within `π` of the central meridian. -/
theorem CartStep.round_trip (self : CartStep ℝ) (c d : Coord ℝ) (hs : Sane self.frame.earth) (hu : self.frame.fr_meter * self.frame.to_meter = 1)
    (hr : self.frame.prepare = .Run) (hg : self.frame.geoc = false) (ho : self.frame.over = false) (hz : c.z = 0)
    (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| < Real.pi / 2) (h6 : 1.0e-6 ≤ Real.cos c.y)
    (hl : |c.x - self.frame.from_greenwich - self.frame.lam0| < Real.pi) (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  have hx' : |c.x| < Real.pi := by norm_num at hx; linarith
  have hu' : self.frame.to_meter * self.frame.fr_meter = 1 := by rw [mul_comm]; exact hu
  unfold CartStep.forward at ok
  rw [prepare_forward_ok self.frame c.x c.y hr hg hx'.le hy.le] at ok
  simp only [ho, Bool.false_eq_true, ite_false, angle.adjlon_of_lt _ hl, ok_bind', hz, num_mul] at ok
  cases ok
  have hlam : c.x - self.frame.from_greenwich - self.frame.lam0 ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨(abs_lt.mp hl).1, (abs_lt.mp hl).2.le⟩
  have rt := cart_round_trip self.frame.earth hs _ c.y hlam hy h6
  unfold CartStep.inverse
  simp only [num_mul, ← mul_assoc, hu', one_mul]
  have e1 : c.x - self.frame.from_greenwich - self.frame.lam0 + self.frame.from_greenwich + self.frame.lam0 = c.x := by ring
  simp only [rt, ho, hg, Bool.false_eq_true, not_false_eq_true, ite_true, ite_false, num_add, e1, angle.adjlon_of_lt c.x hx']
  obtain ⟨x, y, z, t⟩ := c
  simp only at hz
  subst hz
  rfl

end ProjModel.Gen.engine
