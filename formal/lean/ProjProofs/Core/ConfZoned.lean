import ProjProofs.Projections.Tmerczoned
import ProjModel.Gen.projections.tmerczoned.s01

/-! # `tmerczoned`: from the forward back to the point -/

namespace ProjModel.Gen.projections.tmerczoned

open Real LemmasB

set_option linter.all false

/-- The inverse of a forward finds the zone again, hands `tmerc` back exactly the zone coordinates, and gives the
point with its longitude in `[0, 2π)`, provided `tmerc` itself comes back and the easting in the zone is under half
the zone spacing. -/
theorem Zoned.back (self : Zoned ℝ) (lam phi lam' center : ℝ) (n : ℤ) (xy : coord.Projected ℝ)
    (hl : lam' = if lam < 0 then lam + 2 * π else lam) (hn : n = trunc_i32 (lam' / self.zone_width + 1.0e-12) + 1)
    (hc : center = ((n : ℝ) - 0.5) * self.zone_width)
    (hf : tmerc.Tmerc.forward_rad self.tmerc (lam' - center) phi = .ok xy)
    (ho : 0 < self.offset) (hra : self.ra ≠ 0) (he : |xy.east * self.ra| < self.offset / 2) (h0 : 0 < n)
    (h1 : n < 2 ^ 31 - 1)
    (hi : tmerc.Tmerc.inverse self.tmerc xy = .ok ⟨Rs.toDegrees (lam' - center), Rs.toDegrees phi⟩) :
    (Zoned.forward self lam phi >>= fun p => Zoned.inverse self p.1 p.2) = .ok (lam', phi) := by
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  rw [half] at hc
  have rad : ∀ a : ℝ, Rs.toRadians (Rs.toDegrees a) = a := by
    intro a
    unfold Rs.toDegrees Rs.toRadians
    num_goal
    have : (180.0 : ℝ) = 180 := by norm_num
    rw [this]; field_simp
  have fw : Zoned.forward self lam phi =
      .ok (xy.east * self.ra + (n : ℝ) * self.offset, xy.north * self.ra) := by
    have hl' : (if lam < 0 then lam + (Rs.tau : ℝ) else lam) = lam' := by rw [hl, tau_real]
    unfold Zoned.forward
    num_goal
    have split : (if lam < 0 then
        (fun x => x) (lam + (Rs.tau : ℝ)) else lam) = lam' := hl'
    have z : trunc_i32 (lam' / self.zone_width + 1.0e-12) + 1 = n := hn.symm
    by_cases h : lam < 0
    · have e : lam + (Rs.tau : ℝ) = lam' := by rw [← hl', if_pos h]
      rw [tau_real] at e
      simp only [if_pos h, e, z]
      rw [← hc, hf]
      rfl
    · have e : lam = lam' := by rw [hl, if_neg h]
      simp only [if_neg h]
      rw [e, z, ← hc, hf]
      rfl
  rw [fw]
  show Zoned.inverse self (xy.east * self.ra + (n : ℝ) * self.offset) (xy.north * self.ra) = _
  have zf := zone_found (e := xy.east * self.ra) (offset := self.offset) ho he h0 h1
  have loc : xy.east * self.ra + (n : ℝ) * self.offset - (n : ℝ) * self.offset = xy.east * self.ra := by ring
  unfold Zoned.inverse
  num_goal
  rw [half] at zf
  simp only [half, zf, loc, mul_div_cancel_right₀ _ hra]
  have eta : ({ east := xy.east, north := xy.north } : coord.Projected ℝ) = xy := rfl
  rw [eta, hi]
  simp only [Except.mapError, rad, ← hc, sub_add_cancel]

end ProjModel.Gen.projections.tmerczoned
