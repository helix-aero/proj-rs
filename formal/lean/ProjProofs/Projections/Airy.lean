import ProjProofs.LemmasA
import ProjModel.Gen.projections.airy.s01

/-! # `airy`: Airy's minimum-error azimuthal projection -/

namespace ProjModel.Gen.projections.airy

open Real ProjModel.LotA

/-- Polar cases: the distance to the centre depends on the latitude only, and the azimuth is the longitude. -/
theorem Airy.polar_azimuthal (self : Airy ℝ) (phi : ℝ) (hm : self.mode = .North ∨ self.mode = .South) :
    (∀ lam, Airy.forward self lam phi = .error .OutsideDomain) ∨
    ∃ r, ∀ lam, Airy.forward self lam phi = .ok (r * sin lam, if self.mode = .North then -r * cos lam else r * cos lam) := by
  unfold Airy.forward EPS
  rcases hm with hm | hm <;>
  · simp only [hm, num_abs, num_sin, num_cos, num_tan, num_ln, lit0, fracPi2_real, pure_ok, throw_error]
    split
    · exact .inl fun _ => rfl
    · right
      split
      · exact ⟨-2.0 * (log (cos (|self.p_halfpi - phi| * 0.5)) / tan (|self.p_halfpi - phi| * 0.5) +
          tan (|self.p_halfpi - phi| * 0.5) * self.cb), fun lam => by simp⟩
      · exact ⟨0, fun lam => by simp⟩

/-- Oblique case: with `cosz` the cosine of the angular distance to the centre, the distance on the plane is a function of
`cosz` alone. -/
theorem Airy.oblique_azimuthal (self : Airy ℝ) (lam phi x y : ℝ) (hm : self.mode = .Oblique)
    (hp : self.sinph0 ^ 2 + self.cosph0 ^ 2 = 1) (ok : Airy.forward self lam phi = .ok (x, y)) :
    let cosz := self.sinph0 * sin phi + self.cosph0 * (cos phi * cos lam)
    let s := 1 - cosz
    let t := 1 / 2 * (1 + cosz)
    x ^ 2 + y ^ 2 = (if |s| > EPS then -log t / s - self.cb / t else 1 / 2 - self.cb) ^ 2 * (1 - cosz ^ 2) := by
  intro cosz s t
  have key : ∀ k : ℝ, (k * cos phi * sin lam) ^ 2 + (k * (self.cosph0 * sin phi - self.sinph0 * cos phi * cos lam)) ^ 2 =
      k ^ 2 * (1 - cosz ^ 2) := by
    intro k
    have s1 := sin_sq_add_cos_sq phi
    have s2 := sin_sq_add_cos_sq lam
    simp only [cosz]
    linear_combination k ^ 2 * (cos phi ^ 2 * s2 + (sin phi ^ 2 + cos phi ^ 2 * cos lam ^ 2) * hp + s1)
  unfold Airy.forward at ok
  simp only [hm, ite_true, num_abs, num_sin, num_cos, num_ln, num_eq, lit0, lit1, litHalf, pure_ok, throw_error] at ok
  split at ok
  · cases ok
  · split at ok
    · next h =>
      split at ok
      · cases ok
      · cases ok
        rw [key, ite_eq_left h]
    · next h =>
      cases ok
      rw [key, ite_eq_right h]

/-- On the equator, or oblique, without `+no_cut`, the hemisphere behind the centre is refused. -/
theorem Airy.equator_cut (self : Airy ℝ) (lam phi : ℝ) (hm : self.mode = .Equator) (hc : self.no_cut = false)
    (h : cos phi * cos lam < -EPS) : Airy.forward self lam phi = .error .OutsideDomain := by
  unfold Airy.forward
  simp only [hm, hc, num_cos, Bool.false_eq_true, not_false_eq_true, true_and, h, ite_true, ite_false, throw_error]
  rfl

end ProjModel.Gen.projections.airy
