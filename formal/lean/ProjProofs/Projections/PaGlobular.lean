import ProjProofs.Reals
import ProjModel.Gen.projections.more.s01

/-!
# The globular projections `nicol` and `vandg4`

Nicolosi draws a meridian as the arc through the two poles and its place on the equator, a parallel as the arc through its
place on the central meridian and its two places on the circle of the hemisphere. The forward gives the point where the two
arcs meet, in the hemisphere of the central meridian.
-/

namespace ProjModel.PaGlob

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
macro "pa_glob" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)

theorem sign_flip {t : ℝ} (h : t ≠ 0) (a : ℝ) : (if -t < 0 then -a else a) = -(if t < 0 then -a else a) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_right (by linarith), ite_eq_left h, neg_neg]
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]

theorem ne_of_far {t e : ℝ} (he : 0 < e) (h : ¬ |t| < e) : t ≠ 0 := by
  rintro rfl
  exact h (by simpa using he)

/-- Where the meridian `X² + Y² + r d X = 1` meets the parallel `X² + Y² - d Y = 1 - d s`, `C2 = 1 - s²`: both roots the
code takes are those of one same point when `r > 0`. -/
theorem arcs_meet {r d s : ℝ} (hr : 0 < r) (hs : s ^ 2 ≤ 1) :
    let m := (r * s - 1 / 2 * (r * d)) / (1 + r * r)
    let n := (s / (r * r) + 1 / 2 * d) / (1 + 1 / (r * r))
    let X := m + √(m * m + (1 - s ^ 2) / (1 + r * r))
    let Y := n - √(n * n - (s * s / (r * r) + d * s - 1) / (1 + 1 / (r * r)))
    X ^ 2 + Y ^ 2 + r * d * X = 1 ∧ X ^ 2 + Y ^ 2 - d * Y = 1 - d * s := by
  intro m n X Y
  have hq : 0 ≤ m * m + (1 - s ^ 2) / (1 + r * r) := by
    exact add_nonneg (mul_self_nonneg _) (div_nonneg (by linarith) (by positivity))
  have hS := sq_sqrt hq
  have hn : n = s - r * m := by
    simp only [n, m]
    field_simp
    ring
  have hin : n * n - (s * s / (r * r) + d * s - 1) / (1 + 1 / (r * r)) =
      (r * √(m * m + (1 - s ^ 2) / (1 + r * r))) ^ 2 := by
    rw [mul_pow, hS, hn]
    simp only [m]
    field_simp
    ring
  have hY : Y = s - r * X := by
    show n - √_ = _
    rw [hin, sqrt_sq (by positivity), hn]
    ring
  have hX : (X - m) ^ 2 = m * m + (1 - s ^ 2) / (1 + r * r) := by
    show (m + √_ - m) ^ 2 = _
    rw [add_sub_cancel_left, hS]
  have hmm : (1 + r * r) * m = r * s - 1 / 2 * (r * d) := by simp only [m]; field_simp
  have hcc : (1 + r * r) * ((1 - s ^ 2) / (1 + r * r)) = 1 - s ^ 2 := by field_simp
  have key : X ^ 2 + Y ^ 2 + r * d * X = 1 := by
    rw [hY]
    linear_combination (1 + r * r) * hX + 2 * X * hmm + hcc
  exact ⟨key, by linear_combination key - d * hY⟩

theorem off_the_arc {r d s : ℝ} (hr : r < 0) (hd : 0 < d) (hs0 : 0 < s) (hs : 0 < 1 - s ^ 2) :
    let m := (r * s - 1 / 2 * (r * d)) / (1 + r * r)
    let n := (s / (r * r) + 1 / 2 * d) / (1 + 1 / (r * r))
    let X := m + √(m * m + (1 - s ^ 2) / (1 + r * r))
    let Y := n - √(n * n - (s * s / (r * r) + d * s - 1) / (1 + 1 / (r * r)))
    X ^ 2 + Y ^ 2 + r * d * X < 1 := by
  intro m n X Y
  have h0 : r ≠ 0 := hr.ne
  have hrr : 0 < r * r := mul_pos_of_neg_of_neg hr hr
  have hq : 0 < m * m + (1 - s ^ 2) / (1 + r * r) := add_pos_of_nonneg_of_pos (mul_self_nonneg _) (by positivity)
  have hS := sq_sqrt hq.le
  have hS0 := sqrt_pos.mpr hq
  have hn : n = s - r * m := by
    simp only [n, m]
    field_simp
    ring
  have hn0 : 0 < n := by positivity
  have hin : n * n - (s * s / (r * r) + d * s - 1) / (1 + 1 / (r * r)) =
      (-r * √(m * m + (1 - s ^ 2) / (1 + r * r))) ^ 2 := by
    rw [mul_pow, hS, hn]
    simp only [m]
    field_simp
    ring
  have hY : Y = n + r * √(m * m + (1 - s ^ 2) / (1 + r * r)) := by
    show n - √_ = _
    rw [hin, sqrt_sq (mul_nonneg (by linarith) hS0.le)]
    ring
  have hmm : (1 + r * r) * m = r * s - 1 / 2 * (r * d) := by simp only [m]; field_simp
  have hcc : (1 + r * r) * ((1 - s ^ 2) / (1 + r * r)) = 1 - s ^ 2 := by field_simp
  have hX : X = m + √(m * m + (1 - s ^ 2) / (1 + r * r)) := rfl
  generalize √(m * m + (1 - s ^ 2) / (1 + r * r)) = S at *
  have : X ^ 2 + Y ^ 2 + r * d * X = 1 + 4 * (r * (n * S)) := by
    rw [hY, hX]
    linear_combination (1 + r * r) * hS + 2 * (m + S) * hmm + hcc + (n + s - r * m - 2 * r * S) * hn
  have : r * (n * S) < 0 := mul_neg_of_neg_of_pos hr (mul_pos hn0 hS0)
  linarith

end ProjModel.PaGlob

namespace ProjModel.Gen.projections.more

open Real PaGlob

/-- `nicol`, between 1e-10 and 90° from the central meridian and from the equator: the point drawn is on the meridian arc,
through the poles `(0, ±π/2)` and `(lam, 0)`, and on the parallel arc, through `(0, phi)` and `(±π/2 cos phi, π/2 sin phi)`. -/
theorem Nicol.pa_arcs (lam phi x y : ℝ) (h1 : 1e-10 ≤ lam) (h2 : lam ≤ π / 2 - 1e-10) (h3 : 1e-10 ≤ phi)
    (h4 : phi ≤ π / 2 - 1e-10) (ok : Nicol.forward Nicol.mk lam phi = .ok (x, y)) :
    x ^ 2 + y ^ 2 + ((π / 2) ^ 2 / lam - lam) * x = (π / 2) ^ 2 ∧
      (x ^ 2 + y ^ 2 - phi ^ 2) * (π / 2 * sin phi - phi) = ((π / 2) ^ 2 - phi ^ 2) * (y - phi) := by
  have he : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have hp : (0 : ℝ) < 1e-10 := by norm_num
  have hH : 0 < π / 2 := by positivity
  have a1 : ¬ |lam| < 1.0e-10 := by rw [he, abs_of_nonneg (by linarith)]; linarith
  have a2 : ¬ |phi| < 1.0e-10 := by rw [he, abs_of_nonneg (by linarith)]; linarith
  have a3 : ¬ |(|lam| - π / 2)| < 1.0e-10 := by
    rw [he, abs_of_nonneg (by linarith : 0 ≤ lam), abs_of_nonpos (by linarith)]; linarith
  have a4 : ¬ |(|phi| - π / 2)| < 1.0e-10 := by
    rw [he, abs_of_nonneg (by linarith : 0 ≤ phi), abs_of_nonpos (by linarith)]; linarith
  unfold Nicol.forward at ok
  pa_glob at ok
  simp only [a1, a2, a3, a4, not_lt.mpr (by linarith : 0 ≤ lam), not_lt.mpr (by linarith : 0 ≤ phi), ite_false,
    Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hl : 0 < lam := by linarith
  have hjordan : 0 < sin phi - phi / (π / 2) := by
    have := mul_lt_sin (by linarith : 0 < phi) (by linarith)
    rw [show phi / (π / 2) = 2 / π * phi by field_simp]
    linarith
  have hc1 : phi / (π / 2) < 1 := by rw [div_lt_one hH]; linarith
  have hc0 : 0 < phi / (π / 2) := div_pos (by linarith) hH
  generalize hd : (1 - phi / (π / 2) * (phi / (π / 2))) / (sin phi - phi / (π / 2)) = d at *
  have hd0 : 0 < d := by rw [← hd]; exact div_pos (by nlinarith) hjordan
  have hdc : d * (sin phi - phi / (π / 2)) = 1 - phi / (π / 2) * (phi / (π / 2)) := by
    rw [← hd]; exact div_mul_cancel₀ _ hjordan.ne'
  generalize hB : π / 2 / lam - lam / (π / 2) = B at *
  have hB0 : 0 < B := by
    rw [← hB, sub_pos, div_lt_div_iff₀ hH hl]
    nlinarith
  obtain ⟨c1, c2⟩ := arcs_meet (r := B / d) (d := d) (s := sin phi) (by positivity) (sin_sq_le_one phi)
  have hBr : B / d * d = B := div_mul_cancel₀ _ hd0.ne'
  have hBs : B * sin phi / d = B / d * sin phi := by ring
  have hcs : cos phi ^ (2 : ℤ) = 1 - sin phi ^ 2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, cos_sq']
  rw [hBs, hcs] at hx
  rw [hBr] at c1 c2
  generalize (B / d * sin phi - 1 / 2 * B) / (1 + B / d * (B / d)) = m at *
  generalize m + √(m * m + (1 - sin phi ^ 2) / (1 + B / d * (B / d))) = X at *
  generalize (sin phi / (B / d * (B / d)) + 1 / 2 * d) / (1 + 1 / (B / d * (B / d))) = n at *
  rw [sub_eq_add_neg n] at c1 c2
  generalize n + -√(n * n - (sin phi * sin phi / (B / d * (B / d)) + d * sin phi - 1) / (1 + 1 / (B / d * (B / d)))) = Y
    at *
  rw [← hx, ← hy]
  constructor
  · have : (π / 2) ^ 2 / lam - lam = π / 2 * B := by rw [← hB]; field_simp
    rw [this]
    linear_combination (π / 2) ^ 2 * c1
  · have hf : phi = π / 2 * (phi / (π / 2)) := by field_simp
    generalize phi / (π / 2) = c at *
    rw [show (π / 2 * X) ^ 2 + (π / 2 * Y) ^ 2 - phi ^ 2 = (π / 2) ^ 2 * (X ^ 2 + Y ^ 2 - c ^ 2) by rw [hf]; ring,
      show π / 2 * sin phi - phi = π / 2 * (sin phi - c) by linear_combination -hf,
      show (π / 2) ^ 2 - phi ^ 2 = (π / 2) ^ 2 * (1 - c * c) by rw [hf]; ring,
      show π / 2 * Y - phi = π / 2 * (Y - c) by linear_combination -hf, ← hdc]
    linear_combination (π / 2) ^ 3 * (sin phi - c) * (c2 - hdc)

/-- `nicol` more than 90° from the central meridian: the point drawn is strictly inside the meridian arc, never on it. The
root taken for the northing is that of the hemisphere of the central meridian. PROJ 9.9.1 has the same formula. -/
theorem Nicol.pa_off_the_arc (lam phi x y : ℝ) (h1 : π / 2 + 1e-10 ≤ lam) (h3 : 1e-10 ≤ phi)
    (h4 : phi ≤ π / 2 - 1e-10) (ok : Nicol.forward Nicol.mk lam phi = .ok (x, y)) :
    x ^ 2 + y ^ 2 + ((π / 2) ^ 2 / lam - lam) * x < (π / 2) ^ 2 := by
  have he : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have hp : (0 : ℝ) < 1e-10 := by norm_num
  have hH : 0 < π / 2 := by positivity
  have a1 : ¬ |lam| < 1.0e-10 := by rw [he, abs_of_nonneg (by linarith)]; linarith
  have a2 : ¬ |phi| < 1.0e-10 := by rw [he, abs_of_nonneg (by linarith)]; linarith
  have a3 : ¬ |(|lam| - π / 2)| < 1.0e-10 := by
    rw [he, abs_of_nonneg (by linarith : 0 ≤ lam), abs_of_nonneg (by linarith)]; linarith
  have a4 : ¬ |(|phi| - π / 2)| < 1.0e-10 := by
    rw [he, abs_of_nonneg (by linarith : 0 ≤ phi), abs_of_nonpos (by linarith)]; linarith
  unfold Nicol.forward at ok
  pa_glob at ok
  simp only [a1, a2, a3, a4, not_lt.mpr (by linarith : 0 ≤ lam), not_lt.mpr (by linarith : 0 ≤ phi), ite_false,
    Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hl : 0 < lam := by linarith
  have hjordan : 0 < sin phi - phi / (π / 2) := by
    have := mul_lt_sin (by linarith : 0 < phi) (by linarith)
    rw [show phi / (π / 2) = 2 / π * phi by field_simp]
    linarith
  have hc1 : phi / (π / 2) < 1 := by rw [div_lt_one hH]; linarith
  have hc0 : 0 < phi / (π / 2) := div_pos (by linarith) hH
  generalize hd : (1 - phi / (π / 2) * (phi / (π / 2))) / (sin phi - phi / (π / 2)) = d at *
  have hd0 : 0 < d := by rw [← hd]; exact div_pos (by nlinarith) hjordan
  have hdc : d * (sin phi - phi / (π / 2)) = 1 - phi / (π / 2) * (phi / (π / 2)) := by
    rw [← hd]; exact div_mul_cancel₀ _ hjordan.ne'
  generalize hB : π / 2 / lam - lam / (π / 2) = B at *
  have hB0 : B < 0 := by
    rw [← hB, sub_neg, div_lt_div_iff₀ hl hH]
    nlinarith
  have hr : B / d < 0 := div_neg_of_neg_of_pos hB0 hd0
  have hs0 : 0 < sin phi := by linarith
  have hc2 : 0 < cos phi := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hBr : B / d * d = B := div_mul_cancel₀ _ hd0.ne'
  have hBs : B * sin phi / d = B / d * sin phi := by ring
  have hcs : cos phi ^ (2 : ℤ) = 1 - sin phi ^ 2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, cos_sq']
  have hcp : 0 < 1 - sin phi ^ 2 := by rw [← cos_sq']; positivity
  rw [hBs, hcs] at hx
  have key := off_the_arc hr hd0 hs0 hcp
  rw [hBr] at key
  simp only at key
  rw [← hx, ← hy, ← sub_eq_add_neg]
  have : (π / 2) ^ 2 / lam - lam = π / 2 * B := by rw [← hB]; field_simp
  rw [this]
  have hH2 : 0 < (π / 2) ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left key hH2]

/-- `nicol` is symmetric about the equator and the central meridian. -/
theorem Nicol.pa_symmetric (lam phi x y : ℝ) (ok : Nicol.forward Nicol.mk lam phi = .ok (x, y)) :
    Nicol.forward Nicol.mk (-lam) phi = .ok (-x, y) ∧ Nicol.forward Nicol.mk lam (-phi) = .ok (x, -y) := by
  have he : (0 : ℝ) < 1.0e-10 := by norm_num
  have hB : π / 2 / -lam - -lam / (π / 2) = -(π / 2 / lam - lam / (π / 2)) := by ring
  have hc : -phi / (π / 2) = -(phi / (π / 2)) := by ring
  have hd : (1 - -(phi / (π / 2)) * -(phi / (π / 2))) / (-sin phi - -(phi / (π / 2))) =
      -((1 - phi / (π / 2) * (phi / (π / 2))) / (sin phi - phi / (π / 2))) := by
    rw [neg_mul_neg, show -sin phi - -(phi / (π / 2)) = -(sin phi - phi / (π / 2)) by ring, div_neg]
  unfold Nicol.forward at ok ⊢
  pa_glob at ok
  pa_glob
  simp only [abs_neg, cos_neg, sin_neg, hB, hc, hd]
  by_cases a1 : |lam| < 1.0e-10
  · simp only [a1, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  by_cases a2 : |phi| < 1.0e-10
  · simp only [a1, a2, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  by_cases a3 : |(|lam| - π / 2)| < 1.0e-10
  · simp only [a1, a2, a3, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  by_cases a4 : |(|phi| - π / 2)| < 1.0e-10
  · simp only [a1, a2, a3, a4, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  have hl := ne_of_far he a1
  have hp := ne_of_far he a2
  simp only [a1, a2, a3, a4, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨rfl, rfl⟩ := ok
  generalize (1 - phi / (π / 2) * (phi / (π / 2))) / (sin phi - phi / (π / 2)) = d
  generalize π / 2 / lam - lam / (π / 2) = B
  have fl : ∀ a : ℝ, (if -phi < 0 then a else -a) = -(if phi < 0 then a else -a) := fun a => by
    have := sign_flip hp (-a)
    simpa only [neg_neg] using this
  simp only [sign_flip hl, fl, neg_div, div_neg, neg_neg, neg_mul, mul_neg]
  refine ⟨⟨?_, trivial⟩, trivial, ?_⟩ <;> ring_nf

end ProjModel.Gen.projections.more
