import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.omerc.s01

/-! # `omerc`: the oblique Mercator projection of Hotine -/

namespace ProjModel.Gen.projections.omerc

open Real LemmasB projmath

/-- What `build` stores that the round trip needs. -/
structure Omerc.Built (o : Omerc ℝ) : Prop where
  b : 0 < o.b
  e : 0 < o.e_coef
  ar_b : o.ar_b ≠ 0
  br_a : o.br_a = 1 / o.ar_b
  r_b : o.r_b = 1 / o.b
  gam : o.singam ^ 2 + o.cosgam ^ 2 = 1
  rot : o.no_rot = false → o.sinrot ^ 2 + o.cosrot ^ 2 = 1

/-- The heart of the projection: with `S = sinh`, `V = sin(Bλ)`, `c = cos(Bλ)`, the oblique coordinates give back `S/T`
and the direction `(-V, c)`. -/
theorem oblique {S T V c sg cg U R : ℝ} (hT : 0 < T) (hT2 : T ^ 2 = 1 + S ^ 2) (hV : V ^ 2 + c ^ 2 = 1)
    (hg : sg ^ 2 + cg ^ 2 = 1) (hU : U = (S * sg - V * cg) / T) (hR : R = √((S * cg + V * sg) ^ 2 + c ^ 2))
    (hR0 : 0 < R) :
    1 - U ^ 2 = (R / T) ^ 2 ∧ (S * cg + V * sg) / R * cg * (R / T) + U * sg = S / T ∧
      U * (T / R) * cg - (S * cg + V * sg) / R * sg = -V / R := by
  have hR2 : R ^ 2 = (S * cg + V * sg) ^ 2 + c ^ 2 := by rw [hR, sq_sqrt (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hU, div_pow, div_pow, hR2, hT2]
    have : 1 + S ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination -(S ^ 2 + V ^ 2) * hg - hV
  · rw [hU]
    field_simp
    linear_combination S * hg
  · rw [hU]
    field_simp
    linear_combination -V * hg

set_option maxHeartbeats 1600000 in
/-- Off the poles, wherever the forward answers, the inverse gives the longitude back exactly and, as
latitude, `phi2` of the very `tsfn(φ)` of the forward. -/
theorem Omerc.back (self : Omerc ℝ) (hb : self.Built) (lam phi x y : ℝ)
    (h1 : -π < self.b * lam) (h2 : self.b * lam < π) (hp : |phi| < π / 2)
    (off : EPS < |(|phi| - π / 2)|)
    (ok : Omerc.forward self lam phi = .ok (x, y)) (w : ℝ)
    (hw : w = self.e_coef / Gen.projmath.tsfn phi (sin phi) self.ecc ^ self.b)
    (pole : ¬ |(|1 / 2 * (w - 1 / w) / (1 / 2 * (w + 1 / w))| - 1)| < EPS) :
    Omerc.inverse self x y = (Except.mapError (fun _ => Gen.engine.TransformError.OutsideDomain)
      (Gen.projmath.phi2 (Gen.projmath.tsfn phi (sin phi) self.ecc) self.ecc)).map (fun p => (lam, p)) := by
  obtain ⟨hB, hE, ha, hbr, hrb, hg, hrot⟩ := hb
  have ht : 0 < Gen.projmath.tsfn phi (sin phi) self.ecc := by rw [tsfn_eq hp, tan_quarter hp]; positivity
  unfold Omerc.forward at ok
  num_at ok
  rw [← hw, ite_eq_left off] at ok
  generalize htd : Gen.projmath.tsfn phi (sin phi) self.ecc = t at *
  have hw0 : 0 < w := by rw [hw]; positivity
  set S := 1 / 2 * (w - 1 / w) with hS
  set T := 1 / 2 * (w + 1 / w) with hT
  have hTp : 0 < T := by rw [hT]; positivity
  have hT2 : T ^ 2 = 1 + S ^ 2 := by rw [hS, hT]; field_simp; ring
  set V := sin (self.b * lam) with hV
  set c := cos (self.b * lam) with hc
  have hVc : V ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  set R := √((S * self.cosgam + V * self.singam) ^ 2 + c ^ 2) with hR
  set U := (S * self.singam - V * self.cosgam) / T with hU
  split at ok
  · cases ok
  next far =>
  have hR0 : 0 < R := by
    refine lt_of_le_of_ne (sqrt_nonneg _) fun h0 => far ?_
    have z : (S * self.cosgam + V * self.singam) ^ 2 + c ^ 2 = 0 := (sqrt_eq_zero (by positivity)).mp h0.symm
    have u1 : U ^ 2 = 1 := by
      rw [hU, div_pow, hT2, div_eq_one_iff_eq (by positivity)]
      linear_combination (S ^ 2 + V ^ 2) * hg - z + hVc
    have a1 : |U| = 1 := by rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, u1, one_pow]
    rw [a1, sub_self, abs_zero]
    show (0 : ℝ) < 1.0e-10
    norm_num
  obtain ⟨g1, g2, g3⟩ := oblique hTp hT2 hVc hg hU hR hR0
  have hU1 : -1 < U ∧ U < 1 := by
    have : 0 < 1 - U ^ 2 := by rw [g1]; positivity
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one U).mp (by linarith))
  set A := Complex.arg ⟨c, S * self.cosgam + V * self.singam⟩ with hA
  -- the coordinates before the rotation
  have huv : (if self.no_rot = true then (x, y) else
      (y * self.cosrot + x * self.sinrot + self.u_0, x * self.cosrot - y * self.sinrot)) =
      (self.ar_b * A, 1 / 2 * self.ar_b * log ((1 - U) / (1 + U))) := by
    by_cases hn : self.no_rot = true
    · simp only [hn, ite_true, Except.ok.injEq] at ok ⊢
      rw [ok]
    · simp only [hn, ite_false, Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
      have hr := hrot (by simpa using hn)
      rw [← ok.1, ← ok.2]
      constructor
      · linear_combination (self.ar_b * A - self.u_0) * hr
      · linear_combination (1 / 2 * self.ar_b * log ((1 - U) / (1 + U))) * hr
  have hz : (⟨c, S * self.cosgam + V * self.singam⟩ : ℂ) ≠ 0 := by
    intro h
    have a : c = 0 := congrArg Complex.re h
    have b : S * self.cosgam + V * self.singam = 0 := congrArg Complex.im h
    rw [hR, a, b] at hR0
    norm_num at hR0
  have hnorm : ‖(⟨c, S * self.cosgam + V * self.singam⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR]; congr 1; ring
  have hsA : sin A = (S * self.cosgam + V * self.singam) / R := by rw [hA, Complex.sin_arg, hnorm]
  have hcA : cos A = c / R := by rw [hA, Complex.cos_arg hz, hnorm]
  have hqp : exp (-self.br_a * (1 / 2 * self.ar_b * log ((1 - U) / (1 + U)))) = (1 + U) / (R / T) := by
    have e1 : -self.br_a * (1 / 2 * self.ar_b * log ((1 - U) / (1 + U))) = 1 / 2 * log ((1 + U) / (1 - U)) := by
      rw [hbr, ← inv_div (1 + U) (1 - U), log_inv]; field_simp
    have p1 : 0 < 1 - U := by linarith [hU1.2]
    have p2 : 0 < 1 + U := by linarith [hU1.1]
    rw [e1, one_div, ← div_eq_inv_mul, ← log_sqrt (by positivity), exp_log (by positivity)]
    rw [show (1 + U) / (1 - U) = ((1 + U) / (R / T)) ^ 2 by
      rw [div_pow, ← g1]
      have : 1 - U ^ 2 ≠ 0 := by rw [show 1 - U ^ 2 = (1 - U) * (1 + U) by ring]; positivity
      field_simp; ring]
    exact sqrt_sq (by positivity)
  have hsp : 1 / 2 * ((1 + U) / (R / T) - 1 / ((1 + U) / (R / T))) = U * (T / R) ∧
      1 / 2 * ((1 + U) / (R / T) + 1 / ((1 + U) / (R / T))) = T / R := by
    have p2 : 0 < 1 + U := by linarith [hU1.1]
    have g1' : R ^ 2 = T ^ 2 * (1 - U ^ 2) := by rw [g1]; field_simp
    constructor <;> field_simp <;> rw [g1'] <;> ring
  have hbA : self.br_a * (self.ar_b * A) = A := by rw [hbr]; field_simp
  have hne : ¬ (1 + U) / (R / T) = 0 := by
    have p2 : 0 < 1 + U := by linarith [hU1.1]
    positivity
  have hup : ((S * self.cosgam + V * self.singam) / R * self.cosgam + U * (T / R) * self.singam) / (T / R) = S / T := by
    rw [← g2]; field_simp
  have hratio : (self.e_coef / √((1 + S / T) / (1 - S / T))) ^ (1 / self.b) = t := by
    have : (1 + S / T) / (1 - S / T) = w ^ 2 := by
      have h1 : 1 + S / T = w / T := by rw [hS]; field_simp; rw [hT]; field_simp; ring
      have h2 : 1 - S / T = 1 / (w * T) := by rw [hS]; field_simp; rw [hT]; field_simp; ring
      rw [h1, h2]; field_simp
    rw [this, sqrt_sq hw0.le, hw, div_div_cancel₀ hE.ne', ← rpow_mul ht.le, mul_one_div_cancel hB.ne', rpow_one]
  have hlam : -self.r_b * Complex.arg ⟨c / R, -V / R⟩ = lam := by
    · rw [arg_of (r := 1 / R) (θ := -(self.b * lam)) (by positivity) (by rw [cos_neg]; ring) (by rw [sin_neg]; ring)
        (by linarith) (by linarith), hrb]
      field_simp
  unfold Omerc.inverse
  num_goal
  rw [huv]
  simp only [hqp, hsp.1, hsp.2, hbA, hsA, hcA, ite_eq_right hne, hup, ite_eq_right pole, hratio, g3, hlam]
  cases Gen.projmath.phi2 t self.ecc <;> rfl

end ProjModel.Gen.projections.omerc
