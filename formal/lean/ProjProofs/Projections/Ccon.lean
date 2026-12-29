import ProjProofs.LemmasB
import ProjModel.Gen.projections.ccon.s01

/-! # `ccon`: the central conic projection -/

namespace ProjModel.Gen.projections.ccon

open Real LemmasB

/-- What `build` stores. -/
structure Ccon.Built (o : Ccon ℝ) : Prop where
  cot : o.cot_phi1 = cos o.phi1 / o.sin_phi1
  sin : o.sin_phi1 = Real.sin o.phi1

/-- With `+lat_1` in the north, every point on the side of the apex comes back. -/
theorem Ccon.round_trip_north (self : Ccon ℝ) (h0 : 0 < self.sin_phi1) (lam phi x y : ℝ)
    (h1 : -π < lam * self.sin_phi1) (h2 : lam * self.sin_phi1 ≤ π) (hp : |phi - self.phi1| < π / 2)
    (side : tan (phi - self.phi1) < self.cot_phi1) (ok : Ccon.forward self lam phi = .ok (x, y)) :
    Ccon.inverse self x y = .ok (lam, phi) := by
  have hm := abs_lt.mp hp
  unfold Ccon.forward at ok
  num_at ok
  rw [ite_eq_right (not_le.mpr hp)] at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hr : 0 < (self.cot_phi1 - tan (phi - self.phi1)) * self.sin_phi1 := mul_pos (by linarith) h0
  obtain ⟨a, -, c⟩ := (cone_back hr h1 h2).2 h0
  have hy' : self.cot_phi1 - y = (self.cot_phi1 - tan (phi - self.phi1)) * cos (lam * self.sin_phi1) := by
    rw [← hy]; ring
  unfold Ccon.inverse
  num_goal
  simp only [ite_eq_right (not_lt.mpr h0.le), one_mul]
  rw [hy', ← hx, a, c, mul_div_cancel_right₀ _ h0.ne',
    show self.cot_phi1 - tan (phi - self.phi1) - self.cot_phi1 = tan (-(phi - self.phi1)) by rw [tan_neg]; ring,
    arctan_tan (by linarith) (by linarith)]
  congr 2
  ring

/-- With `+lat_1` in the south too: the radius and both coordinates take the sign of the cone. PROJ 9.9.1 lacks this
change of sign, and never gives the longitude back. -/
theorem Ccon.round_trip_south (self : Ccon ℝ) (h0 : self.sin_phi1 < 0) (lam phi x y : ℝ)
    (h1 : -π < lam * self.sin_phi1) (h2 : lam * self.sin_phi1 ≤ π) (hp : |phi - self.phi1| < π / 2)
    (side : self.cot_phi1 < tan (phi - self.phi1)) (ok : Ccon.forward self lam phi = .ok (x, y)) :
    Ccon.inverse self x y = .ok (lam, phi) := by
  have hm := abs_lt.mp hp
  unfold Ccon.forward at ok
  num_at ok
  rw [ite_eq_right (not_le.mpr hp)] at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hr : 0 < (self.cot_phi1 - tan (phi - self.phi1)) * self.sin_phi1 :=
    mul_pos_of_neg_of_neg (by linarith) h0
  obtain ⟨a, -, c⟩ := (cone_back hr h1 h2).1 h0
  have hy' : self.cot_phi1 - y = (self.cot_phi1 - tan (phi - self.phi1)) * cos (lam * self.sin_phi1) := by
    rw [← hy]; ring
  unfold Ccon.inverse
  num_goal
  simp only [ite_eq_left h0, neg_one_mul]
  rw [hy', ← hx, a, c, mul_div_cancel_right₀ _ h0.ne,
    show - -(self.cot_phi1 - tan (phi - self.phi1)) - self.cot_phi1 = tan (-(phi - self.phi1)) by
      rw [tan_neg]; ring,
    arctan_tan (by linarith) (by linarith)]
  congr 2
  ring

/-- A latitude a quarter turn or more from `+lat_1` is refused: `tan` starts over there, and another point would be
drawn at the same place. -/
theorem Ccon.refuses_far (self : Ccon ℝ) (lam phi : ℝ) (h : π / 2 ≤ |phi - self.phi1|) :
    Ccon.forward self lam phi = .error .OutsideDomain := by
  unfold Ccon.forward
  num_goal
  rw [ite_eq_left h]

end ProjModel.Gen.projections.ccon
