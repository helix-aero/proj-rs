import ProjProofs.Projections.Tmerczoned
import ProjModel.Gen.projections.tmerczoned.s01

/-! # `tmerczoned`: from the forward back to the point -/

namespace ProjModel.Gen.projections.tmerczoned

open Real LemmasB

set_option linter.all false

/-- The inverse of a forward finds the zone again, hands `tmerc` back exactly the zone coordinates, and gives the
point with its longitude in `[0, 2π)`, provided `tmerc` itself comes back, the easting in the zone is under half
the zone spacing, and, where zones overlap, the neighbour does not claim the point as well. -/
theorem Zoned.back (self : Zoned ℝ) (lam phi lam' center : ℝ) (n : ℤ) (xy : coord.Projected ℝ)
    (hl : lam' = if lam < 0 then lam + 2 * π else lam) (hn : whole_zone (lam' / self.zone_width + 1.0e-12) = .ok (n - 1))
    (hc : center = ((n : ℝ) - 0.5) * self.zone_width)
    (hf : tmerc.Tmerc.forward_rad self.tmerc (lam' - center) phi = .ok xy)
    (ho : 0 < self.offset) (hra : self.ra ≠ 0) (he : |xy.east * self.ra| < self.offset / 2) (h0 : 0 < n)
    (h1 : n < 2 ^ 31 - 1)
    (alone : self.overlap = true → ∀ m p, 1 ≤ m → m ≠ n →
      Zoned.inverse_in self m (xy.east * self.ra + (n : ℝ) * self.offset) (xy.north * self.ra) = .ok p →
      Zoned.holds self p.1 = false)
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
    have z : n - 1 + 1 = n := by ring
    by_cases h : lam < 0
    · have e : lam + (Rs.tau : ℝ) = lam' := by rw [← hl', if_pos h]
      rw [tau_real] at e
      simp only [if_pos h, e, hn, bind, Except.bind, z]
      rw [← hc, hf]
      rfl
    · have e : lam = lam' := by rw [hl, if_neg h]
      simp only [if_neg h]
      simp only [e, hn, bind, Except.bind, z]
      rw [← hc, hf]
      rfl
  rw [fw]
  show Zoned.inverse self (xy.east * self.ra + (n : ℝ) * self.offset) (xy.north * self.ra) = _
  have zf := zone_found (e := xy.east * self.ra) (offset := self.offset) ho he h0 h1
  have loc : xy.east * self.ra + (n : ℝ) * self.offset - (n : ℝ) * self.offset = xy.east * self.ra := by ring
  have own : Zoned.inverse_in self n (xy.east * self.ra + (n : ℝ) * self.offset) (xy.north * self.ra) =
      .ok (lam' - center, phi) := by
    unfold Zoned.inverse_in
    num_goal
    simp only [loc, mul_div_cancel_right₀ _ hra]
    have eta : ({ east := xy.east, north := xy.north } : coord.Projected ℝ) = xy := rfl
    rw [eta, hi]
    simp only [Except.mapError, rad, bind, Except.bind, pure, Except.pure]
  have back : Zoned.longitude self n (lam' - center) = lam' := by
    unfold Zoned.longitude
    num_goal
    rw [← hc]; ring
  unfold Zoned.inverse
  num_goal
  rw [half] at zf
  simp only [zf, own, bind, Except.bind, pure, Except.pure, back]
  split
  · next ov =>
    split
    all_goals
      split
      · rename_i h1m
        split
        · rename_i hm
          simp only [alone ov _ _ h1m (by omega) hm, Bool.false_eq_true, ite_false]
        · rfl
      · rfl
  · rfl

/-- Where zones overlap, a first answer that lies outside its own zone gives way to the neighbour's. -/
theorem Zoned.inverse_next (self : Zoned ℝ) (x y : ℝ) (n m : ℤ) (p q : ℝ × ℝ) (ov : self.overlap = true)
    (hn : whole_zone (x / self.offset + 0.5) = .ok n) (hp : Zoned.inverse_in self n x y = .ok p)
    (out : Zoned.holds self p.1 = false) (hm : m = if x - (n : ℝ) * self.offset < 0 then n - 1 else n + 1) (h1 : 1 ≤ m)
    (hq : Zoned.inverse_in self m x y = .ok q) (inside : Zoned.holds self q.1 = true) :
    Zoned.inverse self x y = .ok (Zoned.longitude self m q.1, q.2) := by
  unfold Zoned.inverse
  num_goal
  have h1' : m ≥ 1 := h1
  rw [show (0.5 : ℝ) = 1 / 2 by norm_num] at hn
  simp only [hn, hp, ov, bind, Except.bind, pure, Except.pure, ← hm, h1', hq, inside, out, ite_true, Bool.false_eq_true,
    ite_false]

/-- A point that two zones claim has two pre-images: the inverse refuses it rather than choose one. -/
theorem Zoned.inverse_twice (self : Zoned ℝ) (x y : ℝ) (n m : ℤ) (p q : ℝ × ℝ) (ov : self.overlap = true)
    (hn : whole_zone (x / self.offset + 0.5) = .ok n) (hp : Zoned.inverse_in self n x y = .ok p)
    (own : Zoned.holds self p.1 = true) (hm : m = if x - (n : ℝ) * self.offset < 0 then n - 1 else n + 1) (h1 : 1 ≤ m)
    (hq : Zoned.inverse_in self m x y = .ok q) (inside : Zoned.holds self q.1 = true) :
    Zoned.inverse self x y = .error .OutsideDomain := by
  unfold Zoned.inverse
  num_goal
  have h1' : m ≥ 1 := h1
  rw [show (0.5 : ℝ) = 1 / 2 by norm_num] at hn
  simp only [hn, hp, ov, bind, Except.bind, pure, Except.pure, ← hm, h1', hq, inside, own, ite_true]

end ProjModel.Gen.projections.tmerczoned
