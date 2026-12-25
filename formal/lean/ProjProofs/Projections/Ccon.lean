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
theorem Ccon.round_trip (self : Ccon ℝ) (h0 : 0 < self.sin_phi1) (lam phi x y : ℝ)
    (h1 : -π < lam * self.sin_phi1) (h2 : lam * self.sin_phi1 ≤ π) (hp : |phi - self.phi1| < π / 2)
    (side : tan (phi - self.phi1) < self.cot_phi1) (ok : Ccon.forward self lam phi = .ok (x, y)) :
    Ccon.inverse self x y = .ok (lam, phi) := by
  have hm := abs_lt.mp hp
  unfold Ccon.forward at ok
  num_at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hr : 0 < (self.cot_phi1 - tan (phi - self.phi1)) * self.sin_phi1 := mul_pos (by linarith) h0
  obtain ⟨a, -, c⟩ := (cone_back hr h1 h2).2 h0
  have hy' : self.cot_phi1 - y = (self.cot_phi1 - tan (phi - self.phi1)) * cos (lam * self.sin_phi1) := by
    rw [← hy]; ring
  unfold Ccon.inverse
  num_goal
  rw [hy', ← hx, a, c, mul_div_cancel_right₀ _ h0.ne',
    show self.cot_phi1 - tan (phi - self.phi1) - self.cot_phi1 = tan (-(phi - self.phi1)) by rw [tan_neg]; ring,
    arctan_tan (by linarith) (by linarith)]
  congr 2
  ring

/-- Defect: with `+lat_1` in the south, on the side of the apex, the inverse answers and its longitude is never the
right one: the change of sign of the other conics is missing. PROJ 9.9.1 has the same formula. -/
theorem Ccon.south_wrong (self : Ccon ℝ) (h0 : self.sin_phi1 < 0) (lam phi x y : ℝ)
    (side : self.cot_phi1 < tan (phi - self.phi1)) (ok : Ccon.forward self lam phi = .ok (x, y)) :
    ∃ lam' phi', Ccon.inverse self x y = .ok (lam', phi') ∧ lam' ≠ lam := by
  unfold Ccon.forward at ok
  num_at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hy' : self.cot_phi1 - y = (self.cot_phi1 - tan (phi - self.phi1)) * cos (lam * self.sin_phi1) := by
    rw [← hy]; ring
  unfold Ccon.inverse
  num_goal
  refine ⟨_, _, rfl, fun h => ?_⟩
  rw [hy', ← hx, div_eq_iff h0.ne] at h
  exact cone_flipped (by linarith) h

end ProjModel.Gen.projections.ccon
