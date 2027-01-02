import ProjProofs.Projections.Polyhedral
import ProjProofs.LemmasA
import ProjModel.Gen.projections.polyhedral.s01

/-! # `polyhedral`: arcs stay on the sphere, geographic coordinates come back, corners go to corners -/

set_option linter.all false

namespace ProjModel.Gen.projections.polyhedral

open Real LemmasB LotA

theorem dot_eq (a b c d e f : ℝ) : dot #[a, b, c] #[d, e, f] = a * d + b * e + c * f := by
  unfold dot; num_goal; simp only [idx0, idx1, idx2]

/-- On two unit vectors the computed `angle` is the angle between them. -/
theorem angle_cos (a b c d e f : ℝ) (ha : a * a + b * b + c * c = 1) (hb : d * d + e * e + f * f = 1) :
    cos (angle #[a, b, c] #[d, e, f]) = a * d + b * e + c * f := by
  set s := a * d + b * e + c * f with hs
  have l1 : length #[a, b, c] = 1 := by rw [length_eq, dot_eq, ha, sqrt_one]
  have l2 : length #[d, e, f] = 1 := by rw [length_eq, dot_eq, hb, sqrt_one]
  have hm : length (sub (scale #[a, b, c] 1) (scale #[d, e, f] 1)) = √(2 - 2 * s) := by
    rw [length_eq]; unfold sub scale; num_goal; simp only [idx0, idx1, idx2, dot_eq]
    congr 1; rw [hs]; linear_combination ha + hb
  have hp : length (add (scale #[a, b, c] 1) (scale #[d, e, f] 1)) = √(2 + 2 * s) := by
    rw [length_eq]; unfold add scale; num_goal; simp only [idx0, idx1, idx2, dot_eq]
    congr 1; rw [hs]; linear_combination ha + hb
  have h1 : 0 ≤ 2 - 2 * s := by
    nlinarith [sq_nonneg (a - d), sq_nonneg (b - e), sq_nonneg (c - f)]
  have h2 : 0 ≤ 2 + 2 * s := by
    nlinarith [sq_nonneg (a + d), sq_nonneg (b + e), sq_nonneg (c + f)]
  unfold angle
  num_goal
  rw [l1, l2, hm, hp]
  set z : ℂ := ⟨√(2 + 2 * s), √(2 - 2 * s)⟩ with hz
  have hn : ‖z‖ = 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : √(2 + 2 * s) * √(2 + 2 * s) + √(2 - 2 * s) * √(2 - 2 * s) = 2 ^ 2 := by
      rw [mul_self_sqrt h2, mul_self_sqrt h1]; ring
    show √(√(2 + 2 * s) * √(2 + 2 * s) + √(2 - 2 * s) * √(2 - 2 * s)) = 2
    rw [this, sqrt_sq (by norm_num)]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; norm_num at hn
  have hc : cos z.arg = √(2 + 2 * s) / 2 := by
    rw [Complex.cos_arg hz0, hn]
  rw [cos_two_mul, hc, div_pow, sq_sqrt h2]
  ring

/-- `slerp` between two unit vectors stays on the unit sphere, for every `t`. -/
theorem slerp_unit (a b c d e f t : ℝ) (ha : a * a + b * b + c * c = 1) (hb : d * d + e * e + f * f = 1)
    (h : sin (angle #[a, b, c] #[d, e, f]) ≠ 0) :
    dot (slerp #[a, b, c] #[d, e, f] t) (slerp #[a, b, c] #[d, e, f] t) = 1 := by
  have hc := angle_cos a b c d e f ha hb
  set g := angle #[a, b, c] #[d, e, f] with hg
  have h0 : g ≠ 0 := by intro k; rw [k, sin_zero] at h; exact h rfl
  have es : slerp #[a, b, c] #[d, e, f] t =
      #[a * (sin ((1 - t) * g) / sin g) + d * (sin (t * g) / sin g),
        b * (sin ((1 - t) * g) / sin g) + e * (sin (t * g) / sin g),
        c * (sin ((1 - t) * g) / sin g) + f * (sin (t * g) / sin g)] := by
    unfold slerp add scale
    num_goal
    simp only [← hg, ite_eq_right h0, idx0, idx1, idx2, Id.run, pure]
  have key : sin ((1 - t) * g) ^ 2 + sin (t * g) ^ 2 + 2 * sin ((1 - t) * g) * sin (t * g) * cos g = sin g ^ 2 := by
    have eg : g = (1 - t) * g + t * g := by ring
    have k1 := sin_sq_add_cos_sq ((1 - t) * g)
    have k2 := sin_sq_add_cos_sq (t * g)
    conv_lhs => arg 2; arg 2; rw [eg, cos_add]
    conv_rhs => rw [eg, sin_add]
    linear_combination (-(sin (t * g) ^ 2)) * k1 - sin ((1 - t) * g) ^ 2 * k2
  rw [es, dot_eq]
  set p := sin ((1 - t) * g)
  set q := sin (t * g)
  field_simp
  linear_combination p ^ 2 * ha + q ^ 2 * hb - 2 * p * q * hc + key

/-- `slerp` moves at constant angular speed: after the fraction `t` it is at the angle `t · angle a b` from `a`. -/
theorem slerp_speed (a b c d e f t : ℝ) (ha : a * a + b * b + c * c = 1) (hb : d * d + e * e + f * f = 1)
    (h : sin (angle #[a, b, c] #[d, e, f]) ≠ 0) :
    dot #[a, b, c] (slerp #[a, b, c] #[d, e, f] t) = cos (t * angle #[a, b, c] #[d, e, f]) := by
  have hc := angle_cos a b c d e f ha hb
  set g := angle #[a, b, c] #[d, e, f] with hg
  have h0 : g ≠ 0 := by intro k; rw [k, sin_zero] at h; exact h rfl
  have es : slerp #[a, b, c] #[d, e, f] t =
      #[a * (sin ((1 - t) * g) / sin g) + d * (sin (t * g) / sin g),
        b * (sin ((1 - t) * g) / sin g) + e * (sin (t * g) / sin g),
        c * (sin ((1 - t) * g) / sin g) + f * (sin (t * g) / sin g)] := by
    unfold slerp add scale
    num_goal
    simp only [← hg, ite_eq_right h0, idx0, idx1, idx2, Id.run, pure]
  have key : sin ((1 - t) * g) = sin g * cos (t * g) - cos g * sin (t * g) := by
    rw [show (1 - t) * g = g - t * g by ring, sin_sub]
  rw [es, dot_eq]
  set p := sin ((1 - t) * g) with hp
  set q := sin (t * g) with hq
  field_simp
  linear_combination p * ha + q * (-hc) + key

/-- The matrix returned second by `orient_matrix` undoes the first one. -/
theorem orient_undone (la lo az x y z : ℝ) :
    mat_vec (orient_matrix la lo az).2 (mat_vec (orient_matrix la lo az).1 #[x, y, z]) = #[x, y, z] := by
  unfold orient_matrix mat_vec
  num_goal
  simp only [idx0, idx1, idx2]
  generalize π / 2 - Rs.toRadians la = a
  generalize (Rs.toRadians lo : ℝ) = b
  generalize (Rs.toRadians az : ℝ) = c
  have ha := sin_sq_add_cos_sq a
  have hb := sin_sq_add_cos_sq b
  have hc := sin_sq_add_cos_sq c
  congr 1
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩
  · linear_combination
      (x * (cos a ^ 2 * cos b ^ 2 + sin b ^ 2) + y * (cos a ^ 2 * cos b * sin b - sin b * cos b)
        - z * cos a * sin a * cos b) * hc + (x * cos b ^ 2 + y * cos b * sin b) * ha + x * hb
  · linear_combination
      (x * (cos a ^ 2 * cos b * sin b - sin b * cos b) + y * (cos a ^ 2 * sin b ^ 2 + cos b ^ 2)
        - z * cos a * sin a * sin b) * hc + (x * cos b * sin b + y * sin b ^ 2) * ha + y * hb
  · linear_combination
      (x * (-(cos a * sin a * cos b)) + y * (-(cos a * sin a * sin b)) + z * sin a ^ 2) * hc + z * ha

/-- Geographic coordinates come back from the rotated sphere: `to_lonlat` undoes `to_cart` on a sphere, away from the
poles, for any orientation built by `orient_matrix`. -/
theorem lonlat_round_trip (self : Poly ℝ) (la lo az lam phi : ℝ) (hm : self.orient = (orient_matrix la lo az).1)
    (hi : self.orient_inv = (orient_matrix la lo az).2) (hs : self.ellipsoidal = false) (hp : |phi| < π / 2)
    (hc : 2 / 10 ^ 50 ≤ cos phi) (h1 : -π < lam) (h2 : lam ≤ π) :
    Poly.to_lonlat self (Poly.to_cart self lam phi) = .ok (lam, phi) := by
  have e : mat_vec self.orient_inv (Poly.to_cart self lam phi) =
      #[cos phi * cos lam, cos phi * sin lam, sin phi] := by
    unfold Poly.to_cart
    num_goal
    rw [hm, hi]
    simp only [hs, Bool.false_eq_true, if_false]
    exact orient_undone la lo az _ _ _
  have hsn : |sin phi| < 1 := abs_sin_lt_one hp
  have hat : aatan2 (cos phi * sin lam) (cos phi * cos lam) = lam := by
    have hr : 0 < cos phi := lt_of_lt_of_le (by positivity) hc
    have big : ¬ (|cos phi * sin lam| < 1.0e-50 ∧ |cos phi * cos lam| < 1.0e-50) := by
      rintro ⟨u, v⟩
      have eu : (1.0e-50 : ℝ) = 1 / 10 ^ 50 := by norm_num
      rw [eu] at u v
      have h3 := abs_lt.1 u
      have h4 := abs_lt.1 v
      have k := sin_sq_add_cos_sq lam
      have hcc : cos phi * cos phi = (cos phi * sin lam) ^ 2 + (cos phi * cos lam) ^ 2 := by
        linear_combination (-(cos phi) ^ 2) * k
      have b1 : (cos phi * sin lam) ^ 2 ≤ (1 / 10 ^ 50) ^ 2 := sq_le_sq' h3.1.le h3.2.le
      have b2 : (cos phi * cos lam) ^ 2 ≤ (1 / 10 ^ 50) ^ 2 := sq_le_sq' h4.1.le h4.2.le
      have b3 : (2 / 10 ^ 50) ^ 2 ≤ cos phi ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
      rw [sq (cos phi), hcc] at b3
      have := b3.trans (add_le_add b1 b2)
      norm_num at this
    unfold aatan2 ATOL
    num_goal
    rw [ite_eq_right big]
    exact arg_polar hr h1 h2
  have ha : aasin (sin phi) = .ok phi := by
    unfold aasin
    num_goal
    rw [if_neg (not_le.2 hsn), arcsin_sin_abs hp.le]
  unfold Poly.to_lonlat
  num_goal
  rw [e]
  simp only [idx0, idx1, idx2, ha, hs, Bool.false_eq_true, if_false, hat]

/-- `aasin` of the polyhedral projections refuses exactly the values beyond the tolerance. -/
theorem aasin_refusal (v : ℝ) :
    aasin v = .error engine.TransformError.OutsideDomain ↔ 1.00000000000001 < |v| := by
  unfold aasin ONE_TOL
  num_goal
  by_cases h : 1.00000000000001 < |v|
  · have h1 : (1.0 : ℝ) ≤ |v| := le_trans (by norm_num) h.le
    have h1' : (1 : ℝ) ≤ |v| := le_trans (by norm_num) h.le
    simp only [if_pos h1', iff_true_intro h, iff_true, if_true]
  · simp only [if_neg h, iff_false_intro h, iff_false]
    split <;> intro k <;> cases k

end ProjModel.Gen.projections.polyhedral
