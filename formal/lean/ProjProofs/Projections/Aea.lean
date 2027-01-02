import ProjProofs.LemmasB
import ProjModel.Gen.projections.aea.s01

/-! # `aea`, `leac`: the Albers equal-area conic projection -/

namespace ProjModel.Gen.projections.aea

open Real LemmasB

/-- What `build` stores: `dd = 1 / n`, and `n2 = 2 n` on the sphere. -/
structure Aea.Built (o : Aea ℝ) : Prop where
  n : o.cone_n ≠ 0
  dd : o.dd = 1 / o.cone_n
  n2 : o.ellips = false → o.n2 = o.cone_n + o.cone_n

/-- The area function of the forward: `n q(φ)`, `q` being `2 sin φ` on the sphere. -/
noncomputable def Aea.area (o : Aea ℝ) (phi : ℝ) : ℝ :=
  if o.ellips = true then o.cone_n * Gen.projmath.authalic_q (sin phi) o.e o.one_es else o.n2 * sin phi

/-- The latitude `inverse` computes from `ratio² = c - n q`. -/
noncomputable def Aea.lat (o : Aea ℝ) (qs : ℝ) : ℝ :=
  if TOL7 < |(o.ec - |qs|)| then Gen.projmath.authalic_inverse (arcsin (qs / o.qp)) o.third_n o.e o.es o.one_es o.qp
  else if qs < 0 then -(π / 2) else π / 2

/-- Off the apex, the longitude comes back exactly, in both hemispheres; on the sphere the latitude too. -/
theorem Aea.sphere_round_trip (self : Aea ℝ) (hb : self.Built) (hs : self.ellips = false) (lam phi x y : ℝ)
    (h1 : -π < lam * self.cone_n) (h2 : lam * self.cone_n ≤ π) (hp : |phi| ≤ π / 2)
    (apex : self.c - self.n2 * sin phi ≠ 0) (ok : Aea.forward self lam phi = .ok (x, y)) :
    Aea.inverse self x y = .ok (lam, phi) := by
  obtain ⟨hn, hd, h2n⟩ := hb
  have hn2 : self.n2 ≠ 0 := by rw [h2n hs, ← two_mul]; exact mul_ne_zero two_ne_zero hn
  unfold Aea.forward at ok
  simp only [hs] at ok
  num_at ok
  split at ok
  · cases ok
  rename_i hv
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hA : 0 < self.c - self.n2 * sin phi := lt_of_le_of_ne (not_lt.mp hv) (Ne.symm apex)
  have hq := sqrt_pos.mpr hA
  have hq2 := sq_sqrt hA.le
  have hdn : self.dd * self.cone_n = 1 := by rw [hd]; field_simp
  have hdd : self.dd ≠ 0 := left_ne_zero_of_mul_eq_one hdn
  have side : 0 < self.dd * √(self.c - self.n2 * sin phi) * self.cone_n := by
    rw [mul_right_comm, hdn, one_mul]; exact hq
  have hy' : self.rho0 - y = self.dd * √(self.c - self.n2 * sin phi) * cos (lam * self.cone_n) := by rw [← hy]; ring
  have hratio : self.dd * √(self.c - self.n2 * sin phi) / self.dd = √(self.c - self.n2 * sin phi) :=
    mul_div_cancel_left₀ _ hdd
  have hqs : (self.c - √(self.c - self.n2 * sin phi) * √(self.c - self.n2 * sin phi)) / self.n2 = sin phi := by
    rw [← sq, hq2]; field_simp; ring
  obtain ⟨neg, pos⟩ := cone_back side h1 h2
  unfold Aea.inverse
  simp only [hs]
  num_goal
  rw [hy', ← hx]
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨a, b, c⟩ := neg h
    rw [a, ite_eq_right (neg_ne_zero.mpr b.ne), ite_eq_left h, c, neg_neg, mul_div_cancel_right₀ _ hn]
    simp only [hratio, hqs, ite_eq_left (abs_sin_le_one phi), arcsin_sin' hp]
  · obtain ⟨a, b, c⟩ := pos h
    rw [a, ite_eq_right b.ne', ite_eq_right (not_lt.mpr (le_of_lt h)), c, mul_div_cancel_right₀ _ hn]
    simp only [hratio, hqs, ite_eq_left (abs_sin_le_one phi), arcsin_sin' hp]

/-- On the ellipsoid, off the apex: the longitude comes back exactly and the latitude is `Aea.lat` of the very value
`q(φ)` of the forward; all the error is that of the authalic latitude. -/
theorem Aea.ellipsoid_round_trip (self : Aea ℝ) (hb : self.Built) (hs : self.ellips = true) (lam phi x y : ℝ)
    (h1 : -π < lam * self.cone_n) (h2 : lam * self.cone_n ≤ π)
    (hq2 : |Gen.projmath.authalic_q (sin phi) self.e self.one_es| ≤ 2)
    (apex : self.c - self.cone_n * Gen.projmath.authalic_q (sin phi) self.e self.one_es ≠ 0)
    (ok : Aea.forward self lam phi = .ok (x, y)) :
    Aea.inverse self x y = .ok (lam, self.lat (Gen.projmath.authalic_q (sin phi) self.e self.one_es)) := by
  obtain ⟨hn, hd, -⟩ := hb
  unfold Aea.forward at ok
  simp only [hs] at ok
  num_at ok
  generalize Gen.projmath.authalic_q (sin phi) self.e self.one_es = q at *
  split at ok
  · cases ok
  rename_i hv
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hA : 0 < self.c - self.cone_n * q := lt_of_le_of_ne (not_lt.mp hv) (Ne.symm apex)
  have hq := sqrt_pos.mpr hA
  have hs2 := sq_sqrt hA.le
  have hdn : self.dd * self.cone_n = 1 := by rw [hd]; field_simp
  have hdd : self.dd ≠ 0 := left_ne_zero_of_mul_eq_one hdn
  have side : 0 < self.dd * √(self.c - self.cone_n * q) * self.cone_n := by
    rw [mul_right_comm, hdn, one_mul]; exact hq
  have hy' : self.rho0 - y = self.dd * √(self.c - self.cone_n * q) * cos (lam * self.cone_n) := by rw [← hy]; ring
  have hratio : self.dd * √(self.c - self.cone_n * q) / self.dd = √(self.c - self.cone_n * q) :=
    mul_div_cancel_left₀ _ hdd
  have hqs : (self.c - √(self.c - self.cone_n * q) * √(self.c - self.cone_n * q)) / self.cone_n = q := by
    rw [← sq, hs2]; field_simp; ring
  obtain ⟨neg, pos⟩ := cone_back side h1 h2
  unfold Aea.inverse Aea.lat
  simp only [hs]
  num_goal
  rw [hy', ← hx]
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨a, b, c⟩ := neg h
    rw [a, ite_eq_right (neg_ne_zero.mpr b.ne), ite_eq_left h, c, neg_neg, mul_div_cancel_right₀ _ hn]
    simp only [hratio, hqs, ite_eq_right (not_lt.mpr hq2)]
    split
    · rfl
    · split <;> rfl
  · obtain ⟨a, b, c⟩ := pos h
    rw [a, ite_eq_right b.ne', ite_eq_right (not_lt.mpr (le_of_lt h)), c, mul_div_cancel_right₀ _ hn]
    simp only [hratio, hqs, ite_eq_right (not_lt.mpr hq2)]
    split
    · rfl
    · split <;> rfl

/-- The apex goes back to the pole on its side, longitude `0`. -/
theorem Aea.apex (self : Aea ℝ) : Aea.inverse self 0 self.rho0 = .ok (0, if 0 < self.cone_n then π / 2 else -(π / 2)) := by
  unfold Aea.inverse
  num_goal
  simp

/-- Equal area: at every latitude the scale along the meridian times the scale along the parallel is `1`. On the
sphere, with `ρ(φ)` the radius of the parallel, `ρ' · n ρ = -cos φ`. -/
theorem Aea.sphere_equal_area (self : Aea ℝ) (hb : self.Built) (hs : self.ellips = false) (phi : ℝ)
    (hA : 0 < self.c - self.n2 * sin phi) :
    ∃ r' : ℝ, HasDerivAt (fun t => self.dd * √(self.c - self.n2 * sin t)) r' phi ∧
      r' * (self.cone_n * (self.dd * √(self.c - self.n2 * sin phi))) = -cos phi := by
  obtain ⟨hn, hd, h2n⟩ := hb
  have hq := sqrt_pos.mpr hA
  refine ⟨_, ((((hasDerivAt_sin phi).const_mul self.n2).const_sub self.c).sqrt hA.ne').const_mul self.dd, ?_⟩
  rw [hd]
  have h2 := h2n hs
  have hq0 := hq.ne'
  generalize √(self.c - self.n2 * sin phi) = s at *
  rw [h2]
  field_simp
  ring

end ProjModel.Gen.projections.aea
