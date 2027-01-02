import ProjProofs.LemmasB
import ProjModel.Gen.projections.nsper.s01

/-! # `nsper`, `tpers`: the near-sided perspective of the sphere, tilted or not -/

namespace ProjModel.Gen.projections.nsper

open Real LemmasB

/-- What `finish` stores, for a height `pn1 > 0`. -/
structure NsPer.Built (self : NsPer ℝ) : Prop where
  pn1 : 0 < self.pn1
  p : self.p = 1 + self.pn1
  rp : self.rp = 1 / self.p
  pfact : self.pfact = (self.p + 1) / self.pn1
  h : self.h = 1 / self.pn1
  oblique : self.mode = .Oblique →
    |self.phi0| < π / 2 ∧ self.sinph0 = sin self.phi0 ∧ self.cosph0 = cos self.phi0

/-- The distance `z` from the origin comes back from `rh`: `sin z = S`, for a visible point, `C ≥ 1 / p`. -/
theorem dist_facts {n S C : ℝ} (hn : 0 < n) (hS : 0 < S) (hC : 1 / (1 + n) ≤ C) (h : S ^ 2 + C ^ 2 = 1) :
    0 ≤ 1 - n / (1 + n - C) * S * (n / (1 + n - C) * S) * ((1 + n + 1) / n) ∧
      (1 + n - √(1 - n / (1 + n - C) * S * (n / (1 + n - C) * S) * ((1 + n + 1) / n))) /
        (n / (n / (1 + n - C) * S) + n / (1 + n - C) * S / n) = S ∧ √(1 - S * S) = C := by
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hC1 : C ≤ 1 := by nlinarith
  have hd : 0 < 1 + n - C := by linarith
  have hC' : 0 ≤ (1 + n) * C - 1 := by
    rw [div_le_iff₀ (by positivity)] at hC; linarith
  have e : 1 - n / (1 + n - C) * S * (n / (1 + n - C) * S) * ((1 + n + 1) / n) =
      (((1 + n) * C - 1) / (1 + n - C)) ^ 2 := by
    have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith
    field_simp
    rw [hS2]; ring
  refine ⟨e ▸ sq_nonneg _, ?_, ?_⟩
  · rw [e, sqrt_sq (by positivity)]
    have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith
    have : 0 < (1 + n - C) ^ 2 + S ^ 2 := by positivity
    field_simp
    rw [hS2]; ring
  · rw [show 1 - S * S = C ^ 2 by linarith, sqrt_sq hC0.le]

/-- Without tilt: every visible point farther than `EPS10` from the origin comes back, in the four modes. -/
theorem NsPer.round_trip (self : NsPer ℝ) (hb : self.Built) (ht : self.tilt = false) (lam phi x y : ℝ)
    (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| < π / 2) (far : EPS10 < √(x ^ 2 + y ^ 2))
    (ok : NsPer.forward self lam phi = .ok (x, y)) : NsPer.inverse self x y = .ok (lam, phi) := by
  obtain ⟨hn, hpp, hrp, hpf, -, hob⟩ := hb
  have hE : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num
  have hcos := cos_pos' hp
  have hp' := abs_lt.mp hp
  have far' : ¬ |√(x ^ 2 + y ^ 2)| ≤ (EPS10 : ℝ) := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact not_le.mpr far
  have hvis : ∀ C : ℝ, ¬ C < 1 / (1 + self.pn1) → C ≤ 1 → 1 / (1 + self.pn1) ≤ C ∧ 0 < self.pn1 / (1 + self.pn1 - C) :=
    fun C a b => ⟨not_lt.mp a, by have : 0 < 1 + self.pn1 - C := by linarith
                                  positivity⟩
  unfold NsPer.forward at ok
  unfold NsPer.inverse
  cases hm : self.mode
  · simp only [ht, hm, hrp, hpp, hpf] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    obtain ⟨hC, hK⟩ := hvis _ hv (sin_le_one phi)
    have hrh : √(x ^ 2 + y ^ 2) = self.pn1 / (1 + self.pn1 - sin phi) * cos phi := by
      rw [← hx, ← hy, mul_neg, neg_sq, sqrt_polar (by positivity)]
    obtain ⟨a, b, c⟩ := dist_facts hn hcos hC (cos_sq_add_sin_sq phi)
    rw [← hrh] at a b
    simp only [ite_eq_right far', ite_eq_right (not_lt.mpr a), b, c, arcsin_sin' hp.le]
    rw [arg_of (θ := lam) (r := self.pn1 / (1 + self.pn1 - sin phi) * cos phi) (by positivity)
      (by rw [← hy]; ring) hx.symm h1 h2]
  · simp only [ht, hm, hrp, hpp, hpf] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    obtain ⟨hC, hK⟩ := hvis _ hv (by linarith [neg_one_le_sin phi])
    have hrh : √(x ^ 2 + y ^ 2) = self.pn1 / (1 + self.pn1 - -sin phi) * cos phi := by
      rw [← hx, ← hy, sqrt_polar (by positivity)]
    obtain ⟨a, b, c⟩ := dist_facts hn hcos hC (by rw [neg_sq]; exact cos_sq_add_sin_sq phi)
    rw [← hrh] at a b
    simp only [ite_eq_right far', ite_eq_right (not_lt.mpr a), b, c, arcsin_neg, neg_neg, arcsin_sin' hp.le]
    rw [arg_of (θ := lam) (r := self.pn1 / (1 + self.pn1 - -sin phi) * cos phi) (by positivity) hy.symm hx.symm h1 h2]
  · simp only [ht, hm, hrp, hpp, hpf] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hle : cos phi * cos lam ≤ 1 := by nlinarith [cos_le_one phi, cos_le_one lam, neg_one_le_cos lam]
    obtain ⟨hC, hK⟩ := hvis _ hv hle
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth_eq hK hp h1 h2 (by rw [← hx]; ring) hy.symm (hE.trans far)
    rw [← hCd] at hrh hC
    obtain ⟨a, b, c⟩ := dist_facts hn hS hC hSC
    rw [← hrh] at a b
    simp only [ite_eq_right far', ite_eq_right (not_lt.mpr a), b, c, hphi, hlam, arcsin_sin' hp.le]
  · obtain ⟨h0, hs0, hc0⟩ := hob hm
    have hc0' := cos_pos' h0
    simp only [ht, hm, hrp, hpp, hpf, hs0, hc0] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hle : sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam ≤ 1 := by
      nlinarith [sphere_sum self.phi0 phi lam, sq_nonneg (cos phi * sin lam),
        sq_nonneg (cos self.phi0 * sin phi - sin self.phi0 * cos phi * cos lam),
        sq_nonneg (sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam - 1)]
    obtain ⟨hC, hK⟩ := hvis _ hv hle
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth hK hc0' hp h1 h2 (by rw [← hx]; ring) hy.symm (hE.trans far)
    rw [← hCd] at hrh hC
    obtain ⟨a, b, c⟩ := dist_facts hn hS hC hSC
    rw [← hrh] at a b
    simp only [ite_eq_right far', ite_eq_right (not_lt.mpr a), b, c, hphi, hlam, arcsin_sin' hp.le]

/-- The tilted plane goes back to the untilted one: `tpers` inverts as `nsper` does. -/
theorem NsPer.untilt (self : NsPer ℝ) (hb : self.Built) (ht : self.tilt = true) (hcg : self.cg ^ 2 + self.sg ^ 2 = 1)
    (hcw : self.cw ≠ 0) (lam phi x y x' y' : ℝ)
    (flat : NsPer.forward { self with tilt := false } lam phi = .ok (x, y))
    (front : (y * self.cg + x * self.sg) * self.sw * self.h + self.cw ≠ 0)
    (ok : NsPer.forward self lam phi = .ok (x', y')) :
    NsPer.inverse self x' y' = NsPer.inverse { self with tilt := false } x y := by
  obtain ⟨hn, hpp, hrp, hpf, hh, hob⟩ := hb
  have key : ∀ u v a b : ℝ, (v * self.cg + u * self.sg) * self.sw * self.h + self.cw ≠ 0 →
      (u * self.cg - v * self.sg) * self.cw * (1 / ((v * self.cg + u * self.sg) * self.sw * self.h + self.cw)) = a →
      (v * self.cg + u * self.sg) * (1 / ((v * self.cg + u * self.sg) * self.sw * self.h + self.cw)) = b →
      self.pn1 * a * (1 / (self.pn1 - b * self.sw)) = u * self.cg - v * self.sg ∧
        self.pn1 * b * self.cw * (1 / (self.pn1 - b * self.sw)) = v * self.cg + u * self.sg := by
    intro u v a b hd ha hb'
    rw [hh] at hd ha hb'
    generalize v * self.cg + u * self.sg = t at *
    generalize u * self.cg - v * self.sg = s at *
    generalize hD : t * self.sw * (1 / self.pn1) + self.cw = D at *
    have e : self.pn1 - b * self.sw = self.pn1 * self.cw * (1 / D) := by
      have : self.pn1 * D = t * self.sw + self.pn1 * self.cw := by rw [← hD]; field_simp
      rw [← hb']; field_simp; linarith
    rw [e, ← ha, ← hb']
    constructor <;> field_simp
  have back : ∀ u v : ℝ, (u * self.cg - v * self.sg) * self.cg + (v * self.cg + u * self.sg) * self.sg = u ∧
      (v * self.cg + u * self.sg) * self.cg - (u * self.cg - v * self.sg) * self.sg = v :=
    fun u v => ⟨by linear_combination u * hcg, by linear_combination v * hcg⟩
  have step : self.pn1 * x' * (1 / (self.pn1 - y' * self.sw)) = x * self.cg - y * self.sg ∧
      self.pn1 * y' * self.cw * (1 / (self.pn1 - y' * self.sw)) = y * self.cg + x * self.sg := by
    unfold NsPer.forward at ok flat
    cases hm : self.mode <;>
    · simp only [ht, hm] at ok flat
      num_at ok
      num_at flat
      split at ok
      · cases ok
      rename_i hv
      rw [ite_eq_right hv] at flat
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok flat
      refine key x y x' y' front ?_ ?_
      · rw [← ok.1, ← flat.1, ← flat.2]
      · rw [← ok.2, ← flat.1, ← flat.2]
  unfold NsPer.inverse
  simp only [ht]
  num_goal
  rw [step.1, step.2, (back x y).1, (back x y).2]

end ProjModel.Gen.projections.nsper
