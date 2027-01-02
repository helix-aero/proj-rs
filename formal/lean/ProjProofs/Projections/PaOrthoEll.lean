import ProjProofs.Reals
import ProjModel.Gen.projections.ortho.s01

/-!
# `ortho` on the ellipsoid

The polar and equatorial inverses are closed formulas: they give the place back exactly. In every aspect, what the forward
draws lies inside the outline of the ellipsoid seen from infinity, so the domain test of the oblique inverse never refuses
a point the forward draws.
-/

namespace ProjModel.PaOrthoEll

open Real

section ops
variable (a b : ℝ)
theorem nadd : @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b = a + b := rfl
theorem nsub : @HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b = a - b := rfl
theorem nmul : @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b = a * b := rfl
theorem ndiv : @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b = a / b := rfl
theorem nneg : @Neg.neg ℝ Num.toNeg a = -a := rfl
theorem nlt : @LT.lt ℝ Num.toLT a b = (a < b) := rfl
theorem nle : @LE.le ℝ Num.toLE a b = (a ≤ b) := rfl
theorem ngt : @GT.gt ℝ Num.toLT a b = (b < a) := rfl
theorem nge : @GE.ge ℝ Num.toLE a b = (b ≤ a) := rfl
theorem lit0 : (0.0 : ℝ) = 0 := by norm_num
theorem lit1 : (1.0 : ℝ) = 1 := by norm_num
theorem lit2 : (2.0 : ℝ) = 2 := by norm_num
theorem lit05 : (0.5 : ℝ) = 1 / 2 := by norm_num
end ops

theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- Reads the generated term over `ℝ`. -/
macro "pa_ell" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)

theorem arg_of {x y r θ : ℝ} (hr : 0 < r) (hx : x = r * cos θ) (hy : y = r * sin θ) (h1 : -π < θ) (h2 : θ ≤ π) :
    Complex.arg ⟨x, y⟩ = θ := by
  have h := Complex.arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩
  have e : (⟨x, y⟩ : ℂ) = r * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext
    · simp [hx, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    · simp [hy, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [e, h]

/-- The normal `ν = 1 / √(1 - e² sin² φ)`. -/
theorem normal {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (φ : ℝ) :
    0 < 1 / √(1 - es * sin φ * sin φ) ∧ (1 / √(1 - es * sin φ * sin φ)) ^ 2 * (1 - es * sin φ ^ 2) = 1 ∧
      0 < 1 - es * sin φ ^ 2 := by
  have h : 0 < 1 - es * sin φ ^ 2 := by nlinarith [sin_sq_le_one φ, sq_nonneg (sin φ)]
  rw [show 1 - es * sin φ * sin φ = 1 - es * sin φ ^ 2 by ring]
  refine ⟨by positivity, ?_, h⟩
  rw [div_pow, sq_sqrt h.le]
  field_simp

end ProjModel.PaOrthoEll

namespace ProjModel.Gen.projections.ortho

open Real PaOrthoEll

/-- What `build` stores on an ellipsoid, for the origin `(sin φ₀, cos φ₀)`. -/
structure Ortho.PaEll (o : Ortho ℝ) : Prop where
  ellips : o.ellips = true
  es0 : 0 ≤ o.es
  es1 : o.es < 1
  one_es : o.one_es = 1 - o.es
  k0 : o.k0 ≠ 0
  alpha : o.sinalpha ^ 2 + o.cosalpha ^ 2 = 1
  shift : o.y_shift = o.es * o.nu0 * o.sinph0 * o.cosph0

theorem Ortho.pa_unrotate (o : Ortho ℝ) (hk : o.k0 ≠ 0) (ha : o.sinalpha ^ 2 + o.cosalpha ^ 2 = 1) (x y : ℝ) :
    Ortho.rotate_inv o (Ortho.rotate_fwd o x y).1 (Ortho.rotate_fwd o x y).2 = (x, y) := by
  unfold Ortho.rotate_inv Ortho.rotate_fwd
  pa_ell
  congr 1
  · field_simp; linear_combination x * ha
  · field_simp; linear_combination y * ha

/-- North polar aspect of an ellipsoid: any place of the northern hemisphere, pole and a ring next to the equator
excluded, comes back exactly, whatever `+alpha` and `+k_0`. -/
theorem Ortho.pa_ell_north_round_trip (o : Ortho ℝ) (h : o.PaEll) (hm : o.mode = .North) (hs : o.sinph0 = 1)
    (hc : o.cosph0 = 0) (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp0 : 0 ≤ phi) (hp : phi < π / 2)
    (hrim : (1 / √(1 - o.es * sin phi * sin phi) * cos phi) ^ 2 < 1 - 1e-15)
    (ok : Ortho.forward o lam phi = .ok (x, y)) : Ortho.inverse o x y = .ok (lam, phi) := by
  obtain ⟨hn, hnn, hd⟩ := normal h.es0 h.es1 phi
  have hcos : 0 < cos phi := cos_pos_of_mem_Ioo ⟨by linarith, hp⟩
  have hes := h.es1
  unfold Ortho.forward at ok
  simp only [h.ellips, hs, hc] at ok
  pa_ell at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  unfold Ortho.inverse
  simp only [h.ellips, hm, h.one_es]
  pa_ell
  rw [show x = (x, y).1 from rfl, show y = (x, y).2 from rfl, ← ok, o.pa_unrotate h.k0 h.alpha]
  generalize 1 / √(1 - o.es * sin phi * sin phi) = N at *
  simp only
  have e : N * cos phi * sin lam * (N * cos phi * sin lam) +
      (N * (sin phi * 0 - cos phi * 1 * cos lam) + o.es * (o.nu0 * 1 - N * sin phi) * 0) *
        (N * (sin phi * 0 - cos phi * 1 * cos lam) + o.es * (o.nu0 * 1 - N * sin phi) * 0) = (N * cos phi) ^ 2 := by
    linear_combination (N * cos phi) ^ 2 * sin_sq_add_cos_sq lam
  rw [e, ite_eq_right (not_le.mpr (by convert hrim using 2; norm_num))]
  have e2 : (N * cos phi) ^ 2 * (1 - o.es) / (1 - o.es * (N * cos phi) ^ 2) = cos phi ^ 2 := by
    have hq : (1 - o.es * (N * cos phi) ^ 2) = N ^ 2 * (1 - o.es) := by
      linear_combination -hnn - o.es * N ^ 2 * sin_sq_add_cos_sq phi
    rw [hq]
    have : 1 - o.es ≠ 0 := by linarith
    field_simp
  rw [e2, sqrt_sq hcos.le, arccos_cos hp0 (by linarith)]
  congr 2
  · exact arg_of (r := N * cos phi) (by positivity) (by ring) (by ring) h1 h2
  · ring

/-- South polar aspect: the same for the southern hemisphere. -/
theorem Ortho.pa_ell_south_round_trip (o : Ortho ℝ) (h : o.PaEll) (hm : o.mode = .South) (hs : o.sinph0 = -1)
    (hc : o.cosph0 = 0) (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp0 : phi ≤ 0) (hp : -(π / 2) < phi)
    (hrim : (1 / √(1 - o.es * sin phi * sin phi) * cos phi) ^ 2 < 1 - 1e-15)
    (ok : Ortho.forward o lam phi = .ok (x, y)) : Ortho.inverse o x y = .ok (lam, phi) := by
  obtain ⟨hn, hnn, hd⟩ := normal h.es0 h.es1 phi
  have hcos : 0 < cos phi := cos_pos_of_mem_Ioo ⟨hp, by linarith⟩
  have hes := h.es1
  unfold Ortho.forward at ok
  simp only [h.ellips, hs, hc] at ok
  pa_ell at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  unfold Ortho.inverse
  simp only [h.ellips, hm, h.one_es]
  pa_ell
  rw [show x = (x, y).1 from rfl, show y = (x, y).2 from rfl, ← ok, o.pa_unrotate h.k0 h.alpha]
  generalize 1 / √(1 - o.es * sin phi * sin phi) = N at *
  simp only
  have e : N * cos phi * sin lam * (N * cos phi * sin lam) +
      (N * (sin phi * 0 - cos phi * -1 * cos lam) + o.es * (o.nu0 * -1 - N * sin phi) * 0) *
        (N * (sin phi * 0 - cos phi * -1 * cos lam) + o.es * (o.nu0 * -1 - N * sin phi) * 0) = (N * cos phi) ^ 2 := by
    linear_combination (N * cos phi) ^ 2 * sin_sq_add_cos_sq lam
  rw [e, ite_eq_right (not_le.mpr (by convert hrim using 2; norm_num))]
  have e2 : (N * cos phi) ^ 2 * (1 - o.es) / (1 - o.es * (N * cos phi) ^ 2) = cos phi ^ 2 := by
    have hq : (1 - o.es * (N * cos phi) ^ 2) = N ^ 2 * (1 - o.es) := by
      linear_combination -hnn - o.es * N ^ 2 * sin_sq_add_cos_sq phi
    rw [hq]
    have : 1 - o.es ≠ 0 := by linarith
    field_simp
  rw [e2, sqrt_sq hcos.le, show arccos (cos phi) = -phi by
    rw [← cos_neg phi, arccos_cos (by linarith) (by linarith)]]
  congr 2
  · exact arg_of (r := N * cos phi) (by positivity) (by ring) (by ring) h1 h2
  · ring

theorem pa_copysign {a b : ℝ} (h : 0 < a) (s : ℝ) (hb : b = a * s) :
    (if b < 0 then -|(|s|)| else |(|s|)|) = s := by
  rw [abs_abs, hb]
  split
  · rename_i hn
    have : s < 0 := by by_contra hs; nlinarith [mul_nonneg h.le (not_lt.mp hs)]
    rw [abs_of_neg this, neg_neg]
  · rename_i hn
    have : 0 ≤ s := by by_contra hs; exact hn (mul_neg_of_pos_of_neg h (not_le.mp hs))
    exact abs_of_nonneg this

theorem pa_arcsin_abs {φ : ℝ} (h : |φ| ≤ π / 2) : arcsin |sin φ| = |φ| := by
  have h' := abs_le.mp h
  rcases le_total 0 φ with hp | hp
  · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp (by linarith [pi_pos])), arcsin_sin h'.1 h'.2, abs_of_nonneg hp]
  · rw [abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hp (by linarith [pi_pos])), ← sin_neg,
      arcsin_sin (by linarith) (by linarith), abs_of_nonpos hp]

/-- Equatorial aspect of an ellipsoid: any place of the visible half, but next to the poles and to the limb, comes back
exactly, whatever `+alpha` and `+k_0`. -/
theorem Ortho.pa_ell_equator_round_trip (o : Ortho ℝ) (h : o.PaEll) (hm : o.mode = .Equator) (hs : o.sinph0 = 0)
    (hc : o.cosph0 = 1) (lam phi x y : ℝ) (h1 : |lam| ≤ π / 2) (hp : |phi| ≤ π / 2)
    (pole : sin phi ^ 2 ≤ 1 - 1e-11) (limb : |sin lam| ≤ 1 - 1e-15)
    (ok : Ortho.forward o lam phi = .ok (x, y)) : Ortho.inverse o x y = .ok (lam, phi) := by
  obtain ⟨hn, hnn, hd⟩ := normal h.es0 h.es1 phi
  have hes := h.es1
  have hes0 : 0 < 1 - o.es := by linarith
  have hc2 : 0 < cos phi ^ 2 := by
    rw [cos_sq']
    have : (0 : ℝ) < 1e-11 := by norm_num
    linarith
  have hcos : 0 < cos phi := lt_of_le_of_ne
    (cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hp).1], (abs_le.mp hp).2⟩) (by rintro e; rw [← e] at hc2; simp at hc2)
  unfold Ortho.forward at ok
  simp only [h.ellips, hs, hc] at ok
  pa_ell at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  unfold Ortho.inverse
  simp only [h.ellips, hm, h.one_es]
  pa_ell
  rw [show x = (x, y).1 from rfl, show y = (x, y).2 from rfl, ← ok, o.pa_unrotate h.k0 h.alpha]
  generalize 1 / √(1 - o.es * sin phi * sin phi) = N at *
  simp only
  have hy : N * (sin phi * 1 - cos phi * 0 * cos lam) + o.es * (o.nu0 * 0 - N * sin phi) * 1 =
      N * (1 - o.es) * sin phi := by ring
  rw [hy]
  have in1 : N * cos phi * sin lam * (N * cos phi * sin lam) +
      N * (1 - o.es) * sin phi * (1 / √(1 - o.es)) * (N * (1 - o.es) * sin phi * (1 / √(1 - o.es))) ≤ 1 := by
    have e : 1 / √(1 - o.es) * (1 / √(1 - o.es)) = 1 / (1 - o.es) := by
      rw [div_mul_div_comm, one_mul, mul_self_sqrt hes0.le]
    have e2 : N * cos phi * sin lam * (N * cos phi * sin lam) +
        N * (1 - o.es) * sin phi * (1 / √(1 - o.es)) * (N * (1 - o.es) * sin phi * (1 / √(1 - o.es))) =
        N ^ 2 * (cos phi ^ 2 * sin lam ^ 2 + (1 - o.es) * sin phi ^ 2) := by
      rw [show N * (1 - o.es) * sin phi * (1 / √(1 - o.es)) * (N * (1 - o.es) * sin phi * (1 / √(1 - o.es))) =
        N ^ 2 * (1 - o.es) ^ 2 * sin phi ^ 2 * (1 / √(1 - o.es) * (1 / √(1 - o.es))) by ring, e]
      field_simp
    rw [e2, ← hnn]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg N)
    nlinarith [sin_sq_le_one lam, sin_sq_add_cos_sq phi]
  have hsin : (if N * (1 - o.es) * sin phi = 0 then 0 else
      1 / (((1 - o.es) / (N * (1 - o.es) * sin phi)) ^ (2 : ℤ) + o.es)) = sin phi ^ 2 := by
    split
    · rename_i h0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rcases mul_eq_zero.mp h0 with h0 | h0 <;> linarith
      · rw [h0]; ring
    · rename_i h0
      have hs0 : sin phi ≠ 0 := fun h => h0 (by rw [h, mul_zero])
      have e : ((1 - o.es) / (N * (1 - o.es) * sin phi)) ^ (2 : ℤ) + o.es = 1 / sin phi ^ 2 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, eq_div_iff (by positivity)]
        have : N ≠ 0 := hn.ne'
        field_simp
        linear_combination -hnn
      rw [e, one_div_one_div]
  rw [hsin, ite_eq_right (not_lt.mpr (in1.trans (by norm_num))),
    ite_eq_right (not_lt.mpr (pole.trans_eq (by norm_num))), sqrt_sq_eq_abs, pa_arcsin_abs hp]
  have hback : N * cos phi * sin lam * √((1 - o.es * sin phi ^ 2) / (1 - sin phi ^ 2)) = sin lam := by
    have e : (1 - o.es * sin phi ^ 2) / (1 - sin phi ^ 2) = (1 / (N * cos phi)) ^ 2 := by
      rw [← cos_sq', div_eq_iff hc2.ne', one_div, inv_pow, mul_pow]
      have : N ≠ 0 := hn.ne'
      field_simp
      linear_combination hnn
    rw [e, sqrt_sq (by positivity)]
    field_simp
  rw [hback, ite_eq_right (by norm_num at limb ⊢; linarith), arcsin_sin (abs_le.mp h1).1 (abs_le.mp h1).2]
  congr 2
  have hphi : N * (1 - o.es) * sin phi < 0 ↔ phi < 0 := by
    have hk : 0 < N * (1 - o.es) := by positivity
    constructor
    · intro hs; by_contra hn'
      have := sin_nonneg_of_nonneg_of_le_pi (not_lt.mp hn') (by linarith [(abs_le.mp hp).2, pi_pos])
      linarith [mul_nonneg hk.le this]
    · intro hs
      exact mul_neg_of_pos_of_neg hk (sin_neg_of_neg_of_neg_pi_lt hs (by linarith [(abs_le.mp hp).1, pi_pos]))
  simp only [hphi, abs_abs]
  split
  · rename_i hn'; rw [abs_of_neg hn', neg_neg]
  · rename_i hn'; exact abs_of_nonneg (not_lt.mp hn')

/-- Every aspect, whatever `+alpha` and `+k_0`: what the forward draws lies in the ellipse of half-axes 1 and
`√(1 - e² cos² φ₀)` centred at `y_shift`, the outline of the ellipsoid seen from infinity. -/
theorem Ortho.pa_ell_outline (o : Ortho ℝ) (h : o.PaEll) (h0 : o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1) (lam phi x y : ℝ)
    (ok : Ortho.forward o lam phi = .ok (x, y)) :
    (Ortho.rotate_inv o x y).1 ^ 2 +
      ((Ortho.rotate_inv o x y).2 - o.y_shift) ^ 2 / (1 - o.es * o.cosph0 ^ 2) ≤ 1 := by
  obtain ⟨hn, hnn, hd⟩ := normal h.es0 h.es1 phi
  have hes0 : 0 < 1 - o.es := by linarith [h.es1]
  unfold Ortho.forward at ok
  simp only [h.ellips] at ok
  pa_ell at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  rw [show x = (x, y).1 from rfl, show y = (x, y).2 from rfl, ← ok, o.pa_unrotate h.k0 h.alpha, h.shift]
  generalize 1 / √(1 - o.es * sin phi * sin phi) = N at *
  simp only
  generalize o.sinph0 = s at *
  generalize o.cosph0 = c at *
  have hq : 0 < 1 - o.es * c ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg c, h.es0]
  rw [← sub_nonneg]
  have e : 1 - ((N * cos phi * sin lam) ^ 2 +
      (N * (sin phi * c - cos phi * s * cos lam) + o.es * (o.nu0 * s - N * sin phi) * c - o.es * o.nu0 * s * c) ^ 2 /
        (1 - o.es * c ^ 2)) =
      (1 - o.es) * (N * (c * cos phi * cos lam + s * sin phi)) ^ 2 / (1 - o.es * c ^ 2) := by
    rw [eq_div_iff hq.ne', sub_mul, add_mul, div_mul_cancel₀ _ hq.ne']
    linear_combination (-(1 - o.es * c ^ 2)) * hnn -
      (1 - o.es * c ^ 2) * N ^ 2 * cos phi ^ 2 * sin_sq_add_cos_sq lam -
      (1 - o.es * c ^ 2) * N ^ 2 * sin_sq_add_cos_sq phi -
      N ^ 2 * (cos phi ^ 2 * cos lam ^ 2 + (1 - o.es) * sin phi ^ 2) * h0
  rw [e]
  positivity

end ProjModel.Gen.projections.ortho
