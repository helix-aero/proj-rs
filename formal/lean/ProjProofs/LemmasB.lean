import ProjProofs.Reals
import ProjModel.Gen.angle
import ProjModel.Gen.fmath

/-! # Lemmas shared by the azimuthal, conic and cylindrical proofs of lot B -/

namespace ProjModel.LemmasB

open Real

/-! The operators of `Num ℝ`, for `rw`, which looks at the instances. -/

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
theorem lit4 : (4.0 : ℝ) = 4 := by norm_num
theorem lit05 : (0.5 : ℝ) = 1 / 2 := by norm_num
end ops

theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

theorem tau_real : (Rs.tau : ℝ) = 2 * π := by
  show (2.0 : ℝ) * π = 2 * π
  norm_num

/-- Reads the generated term over `ℝ`: the operators, the constants and the `Except` steps. -/
macro "num_at" h:ident : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub, nmul, ndiv, nneg,
    nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit4, lit05, num_eq, num_ofInt, num_pi, num_sqrt, num_exp,
    num_expM1, num_ln, num_ln1p, num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_sinh, num_cosh,
    num_tanh, num_asinh, num_hypot, num_abs, num_floor, num_powf, num_powi, num_max, num_min, num_copysign, num_signum,
    num_fma, num_isNan, num_isFinite, num_isInfinite, fracPi2_real, fracPi4_real, tau_real, not_true_eq_false,
    not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and, and_true,
    ite_false, ite_true] at $h:ident)

macro "num_goal" : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub, nmul, ndiv, nneg,
    nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit4, lit05, num_eq, num_ofInt, num_pi, num_sqrt, num_exp,
    num_expM1, num_ln, num_ln1p, num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_sinh, num_cosh,
    num_tanh, num_asinh, num_hypot, num_abs, num_floor, num_powf, num_powi, num_max, num_min, num_copysign, num_signum,
    num_fma, num_isNan, num_isFinite, num_isInfinite, fracPi2_real, fracPi4_real, tau_real, not_true_eq_false,
    not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and, and_true,
    ite_false, ite_true])

/-! ## `atan2` -/

theorem arg_of {x y r θ : ℝ} (hr : 0 < r) (hx : x = r * cos θ) (hy : y = r * sin θ) (h1 : -π < θ) (h2 : θ ≤ π) :
    Complex.arg ⟨x, y⟩ = θ := by
  have h := Complex.arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩
  have e : (⟨x, y⟩ : ℂ) = r * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext
    · simp [hx, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    · simp [hy, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [e, h]

theorem sqrt_scaled {K : ℝ} (hK : 0 ≤ K) (A B : ℝ) : √((K * A) ^ 2 + (K * B) ^ 2) = K * √(A ^ 2 + B ^ 2) := by
  rw [show (K * A) ^ 2 + (K * B) ^ 2 = K ^ 2 * (A ^ 2 + B ^ 2) by ring, sqrt_mul (sq_nonneg K), sqrt_sq hK]

theorem sqrt_polar {K : ℝ} (hK : 0 ≤ K) (θ : ℝ) : √((K * sin θ) ^ 2 + (K * cos θ) ^ 2) = K := by
  rw [sqrt_scaled hK, sin_sq_add_cos_sq, sqrt_one, mul_one]

/-! ## The point seen from the origin of an azimuthal projection -/

/-- `sin z sin A`, `sin z cos A`, `cos z`: distance `z` and azimuth `A` from the origin `(0, φ₀)`. -/
theorem sphere_sum (φ₀ φ lam : ℝ) :
    (cos φ * sin lam) ^ 2 + (cos φ₀ * sin φ - sin φ₀ * cos φ * cos lam) ^ 2 +
      (sin φ₀ * sin φ + cos φ₀ * cos φ * cos lam) ^ 2 = 1 := by
  linear_combination (cos φ) ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq φ +
    ((sin φ) ^ 2 + (cos φ * cos lam) ^ 2) * sin_sq_add_cos_sq φ₀

theorem sphere_sin (φ₀ φ lam : ℝ) :
    (sin φ₀ * sin φ + cos φ₀ * cos φ * cos lam) * sin φ₀ + (cos φ₀ * sin φ - sin φ₀ * cos φ * cos lam) * cos φ₀ =
      sin φ := by
  linear_combination sin φ * sin_sq_add_cos_sq φ₀

theorem sphere_cos (φ₀ φ lam : ℝ) :
    (sin φ₀ * sin φ + cos φ₀ * cos φ * cos lam) - sin φ₀ * sin φ = cos φ₀ * cos φ * cos lam := by ring

theorem arcsin_sin' {φ : ℝ} (h : |φ| ≤ π / 2) : arcsin (sin φ) = φ := by
  have := abs_le.mp h
  exact arcsin_sin (by linarith) (by linarith)

theorem cos_pos' {φ : ℝ} (h : |φ| < π / 2) : 0 < cos φ := by
  have := abs_lt.mp h
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem abs_sin_lt {φ : ℝ} (h : |φ| < π / 2) : ¬ 1 ≤ |sin φ| := by
  have := cos_pos' h
  rw [not_le, abs_lt]
  constructor <;> nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (sin φ - 1), sq_nonneg (sin φ + 1)]

/-- What every spherical azimuthal inverse computes from `S = sin z` and `C = cos z`, for a forward that puts the
point at `K` times its direction. -/
theorem azimuth {φ₀ φ lam x y K : ℝ} (hK : 0 < K) (h0 : 0 < cos φ₀) (hφ : |φ| < π / 2)
    (h1 : -π < lam) (h2 : lam ≤ π) (hx : x = K * (cos φ * sin lam))
    (hy : y = K * (cos φ₀ * sin φ - sin φ₀ * cos φ * cos lam)) (hne : 0 < √(x ^ 2 + y ^ 2)) :
    ∃ S C, C = sin φ₀ * sin φ + cos φ₀ * cos φ * cos lam ∧ 0 < S ∧ S ^ 2 + C ^ 2 = 1 ∧ √(x ^ 2 + y ^ 2) = K * S ∧
      C * sin φ₀ + y * S * cos φ₀ / √(x ^ 2 + y ^ 2) = sin φ ∧
      Complex.arg ⟨(C - sin φ₀ * sin φ) * √(x ^ 2 + y ^ 2), x * (S * cos φ₀)⟩ = lam := by
  have hc := cos_pos' hφ
  refine ⟨√((cos φ * sin lam) ^ 2 + (cos φ₀ * sin φ - sin φ₀ * cos φ * cos lam) ^ 2), _, rfl, ?_⟩
  have hrh : √(x ^ 2 + y ^ 2) =
      K * √((cos φ * sin lam) ^ 2 + (cos φ₀ * sin φ - sin φ₀ * cos φ * cos lam) ^ 2) := by
    rw [hx, hy, sqrt_scaled hK.le]
  generalize hS : √((cos φ * sin lam) ^ 2 + (cos φ₀ * sin φ - sin φ₀ * cos φ * cos lam) ^ 2) = S at hrh ⊢
  have hS0 : 0 < S := by
    rw [hrh] at hne
    exact pos_of_mul_pos_right hne hK.le
  refine ⟨hS0, ?_, hrh, ?_, ?_⟩
  · rw [← hS, sq_sqrt (by positivity)]
    exact sphere_sum φ₀ φ lam
  · have e : y * S * cos φ₀ / √(x ^ 2 + y ^ 2) = (cos φ₀ * sin φ - sin φ₀ * cos φ * cos lam) * cos φ₀ := by
      rw [hrh, hy]; field_simp
    rw [e, sphere_sin]
  · refine arg_of (r := K * S * cos φ₀ * cos φ) (by positivity) ?_ ?_ h1 h2
    · rw [sphere_cos, hrh]; ring
    · rw [hx]; ring

/-- The same from an origin on the equator. -/
theorem azimuth_eq {φ lam x y K : ℝ} (hK : 0 < K) (hφ : |φ| < π / 2)
    (h1 : -π < lam) (h2 : lam ≤ π) (hx : x = K * (cos φ * sin lam)) (hy : y = K * sin φ)
    (hne : 0 < √(x ^ 2 + y ^ 2)) :
    ∃ S C, C = cos φ * cos lam ∧ 0 < S ∧ S ^ 2 + C ^ 2 = 1 ∧ √(x ^ 2 + y ^ 2) = K * S ∧
      y * S / √(x ^ 2 + y ^ 2) = sin φ ∧ Complex.arg ⟨C * √(x ^ 2 + y ^ 2), x * S⟩ = lam := by
  simpa using azimuth (φ₀ := 0) hK (by simp) hφ h1 h2 hx (by simpa using hy) hne

/-! ## The point seen from the apex of a cone -/

/-- `(r sin θ, r cos θ)` with `r` of the sign of the cone constant `n`: distance and angle come back once both
coordinates take the sign of `n`. -/
theorem cone_back {r θ n : ℝ} (hr : 0 < r * n) (h1 : -π < θ) (h2 : θ ≤ π) :
    (n < 0 → √((r * sin θ) ^ 2 + (r * cos θ) ^ 2) = -r ∧ r < 0 ∧
      Complex.arg ⟨-(r * cos θ), -(r * sin θ)⟩ = θ) ∧
    (0 < n → √((r * sin θ) ^ 2 + (r * cos θ) ^ 2) = r ∧ 0 < r ∧ Complex.arg ⟨r * cos θ, r * sin θ⟩ = θ) := by
  constructor
  · intro hn
    have h : r < 0 := by by_contra h; nlinarith [not_lt.mp h]
    refine ⟨?_, h, arg_of (r := -r) (by linarith) (by ring) (by ring) h1 h2⟩
    simpa only [neg_mul, neg_sq] using sqrt_polar (K := -r) (by linarith) θ
  · intro hn
    have h : 0 < r := by by_contra h; nlinarith [not_lt.mp h]
    exact ⟨sqrt_polar h.le θ, h, arg_of h rfl rfl h1 h2⟩

/-- Without this change of sign, a negative radius never gives its angle back. -/
theorem cone_flipped {r θ : ℝ} (hr : r < 0) : Complex.arg ⟨r * cos θ, r * sin θ⟩ ≠ θ := by
  intro h
  have hn : ‖(⟨r * cos θ, r * sin θ⟩ : ℂ)‖ = -r := by
    rw [Complex.norm_def, Complex.normSq_mk,
      show r * cos θ * (r * cos θ) + r * sin θ * (r * sin θ) = (-r) ^ 2 by
        linear_combination r ^ 2 * sin_sq_add_cos_sq θ]
    exact sqrt_sq (by linarith)
  have hc := Complex.norm_mul_cos_arg (⟨r * cos θ, r * sin θ⟩ : ℂ)
  have hs := Complex.norm_mul_sin_arg (⟨r * cos θ, r * sin θ⟩ : ℂ)
  rw [h, hn] at hc hs
  simp only at hc hs
  have a : cos θ = 0 := by nlinarith
  have b : sin θ = 0 := by nlinarith
  have := sin_sq_add_cos_sq θ
  rw [a, b] at this
  norm_num at this

/-! ## Loops

`n` counts the rounds left. -/

theorem forIn_rule {ε β γ : Type} (f : γ → β → Except ε (ForInStep β)) (I : ℕ → β → Prop) (P : β → Prop)
    (step : ∀ n a b b', I (n + 1) b → f a b = .ok (.yield b') → I n b')
    (stop : ∀ n a b b', I (n + 1) b → f a b = .ok (.done b') → P b') (last : ∀ b, I 0 b → P b) :
    ∀ (l : List γ) (b r : β), I l.length b → forIn l b f = .ok r → P r := by
  intro l
  induction l with
  | nil =>
    intro b r hb h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ last b hb
  | cons a l ih =>
    intro b r hb h
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hv
      cases v with
      | done b' =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact h ▸ stop _ a b b' hb hv
      | yield b' => exact ih b' r (step _ a b b' hb hv) h

theorem forIn_rule_id {β γ : Type} (f : γ → β → Id (ForInStep β)) (I : ℕ → β → Prop) (P : β → Prop)
    (step : ∀ n a b b', I (n + 1) b → f a b = ForInStep.yield b' → I n b')
    (stop : ∀ n a b b', I (n + 1) b → f a b = ForInStep.done b' → P b') (last : ∀ b, I 0 b → P b) :
    ∀ (l : List γ) (b : β), I l.length b → P (forIn (m := Id) l b f) := by
  intro l
  induction l with
  | nil => intro b hb; exact last b hb
  | cons a l ih =>
    intro b hb
    simp only [List.forIn_cons, bind]
    split
    · rename_i b' hv
      exact stop _ a b b' hb hv
    · rename_i b' hv
      exact ih b' (step _ a b b' hb hv)

/-! ## `fmath::hypot` and `angle::adjlon` -/

theorem fmath_hypot (x y : ℝ) : Gen.fmath.hypot x y = √(x ^ 2 + y ^ 2) := by
  unfold Gen.fmath.hypot
  num_goal
  split
  · congr 1
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h, min_eq_left h, ← sq, ← sq, sq_abs, sq_abs, add_comm]
    · rw [max_eq_left h, min_eq_right h, ← sq, ← sq, sq_abs, sq_abs]
  · rfl

theorem adjlon_id {lon : ℝ} (h : |lon| ≤ π) : Gen.angle.adjlon lon = lon := by
  unfold Gen.angle.adjlon
  simp only [Id.run, num_abs, num_pi, pure]
  rw [ite_eq_left]
  num_goal
  have : (0 : ℝ) < 1.0e-12 := by norm_num
  linarith

theorem toDegrees_toRadians (x : ℝ) : Rs.toDegrees (Rs.toRadians x) = x := by
  unfold Rs.toDegrees Rs.toRadians
  num_goal
  have := pi_ne_zero
  norm_num
  field_simp

theorem toRadians_toDegrees (x : ℝ) : Rs.toRadians (Rs.toDegrees x) = x := by
  unfold Rs.toDegrees Rs.toRadians
  num_goal
  have := pi_ne_zero
  norm_num
  field_simp

end ProjModel.LemmasB
