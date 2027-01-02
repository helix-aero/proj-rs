import ProjProofs.Reals
import ProjModel.Gen.projections.stere.s01
import ProjModel.Gen.projections.laea.s01
import ProjModel.Gen.projections.gnom.s01
import ProjModel.Gen.projections.ortho.s01
import ProjModel.Gen.projections.nsper.s01

/-!
# The azimuthal projections of the sphere, from the plane to the plane

The round trips of `Stere.lean`, `Laea.lean`, `Gnom.lean`, `Ortho.lean` and `Nsper.lean` start from a place. These start
from a point of the plane: the place the inverse answers is drawn on that very point. With both, each inverse is the
inverse function of its forward, and the domain it accepts is the one stated.
-/

namespace ProjModel.PaAz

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
macro "pa_num" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)

/-- `cos` and `sin` of `atan2`, on the axis too, scaled by the distance. -/
theorem arg_scaled (r a b : ℝ) (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    r * cos (Complex.arg ⟨a, b⟩) = a ∧ r * sin (Complex.arg ⟨a, b⟩) = b := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk, show a * a + b * b = r ^ 2 by linarith, sqrt_sq hr]
  have hc := Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ)
  have hs := Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ)
  rw [hn] at hc hs
  exact ⟨hc, hs⟩

theorem arg_zero' : Complex.arg ⟨0, 0⟩ = 0 := Complex.arg_zero

theorem ite_arg (a b : ℝ) (p : Prop) [Decidable p] (h : p → a = 0 ∧ b = 0) :
    (if p then 0 else Complex.arg ⟨a, b⟩) = Complex.arg ⟨a, b⟩ := by
  split
  · rename_i hp
    obtain ⟨rfl, rfl⟩ := h hp
    exact (Complex.arg_zero).symm
  · rfl

theorem ite_arg_or (a b : ℝ) (p : Prop) [Decidable p] (h : ¬ p → a = 0 ∧ b = 0) :
    (if p then Complex.arg ⟨a, b⟩ else 0) = Complex.arg ⟨a, b⟩ := by
  split
  · rfl
  · rename_i hp
    obtain ⟨rfl, rfl⟩ := h hp
    exact arg_zero'.symm

/-- `asin` of a sine that may have been rounded past 1. -/
theorem clamped (v : ℝ) : (if 1 ≤ |v| then if 0 < v then π / 2 else -(π / 2) else arcsin v) = arcsin v := by
  split
  · rename_i h
    split
    · rename_i h0
      rw [abs_of_pos h0] at h
      exact (arcsin_of_one_le h).symm
    · rename_i h0
      rw [abs_of_nonpos (not_lt.mp h0)] at h
      exact (arcsin_of_le_neg_one (by linarith)).symm
  · rfl

theorem clamped' (v : ℝ) : (if 1 ≤ |v| then if v < 0 then -(π / 2) else π / 2 else arcsin v) = arcsin v := by
  split
  · rename_i h
    split
    · rename_i h0
      rw [abs_of_neg h0] at h
      exact (arcsin_of_le_neg_one (by linarith)).symm
    · rename_i h0
      rw [abs_of_nonneg (not_lt.mp h0)] at h
      exact (arcsin_of_one_le h).symm
  · rfl

/-- The radius of the forward undoes the unit vector. -/
theorem scaled {K S r : ℝ} (v : ℝ) (hr : 0 < r) (hK : K * S = r) : K * (v * S / r) = v := by
  rw [show K * (v * S / r) = v * (K * S) / r by ring, hK, mul_div_cancel_right₀ _ hr.ne']

theorem dist_pos {x y e : ℝ} (he : 0 ≤ e) (h : e < √(x ^ 2 + y ^ 2)) :
    0 < √(x ^ 2 + y ^ 2) ∧ √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 ∧ ¬ |√(x ^ 2 + y ^ 2)| ≤ e :=
  ⟨he.trans_lt h, sq_sqrt (by positivity), by rw [abs_of_nonneg (sqrt_nonneg _)]; exact not_le.mpr h⟩

/-- The place at the distance `z` from the origin `(0, φ₀)`, `S = sin z`, `C = cos z`, towards the point `(x, y)` of the
plane at `r` from its origin: what the oblique inverses compute, `k` being any positive factor of the arguments of
`atan2`. Its three direction cosines, seen from the origin, are those of `(x, y)`. -/
theorem place {s₀ c₀ x y r S C : ℝ} (h0 : s₀ ^ 2 + c₀ ^ 2 = 1) (hc : 0 < c₀) (hr : 0 < r) (hxy : r ^ 2 = x ^ 2 + y ^ 2)
    (h : S ^ 2 + C ^ 2 = 1) :
    let φ := arcsin (C * s₀ + y * S * c₀ / r)
    let lam := Complex.arg ⟨(C - s₀ * sin φ) * r, x * S * c₀⟩
    sin φ = C * s₀ + y * S * c₀ / r ∧ s₀ * sin φ + c₀ * cos φ * cos lam = C ∧ cos φ * sin lam = x * S / r ∧
      c₀ * sin φ - s₀ * cos φ * cos lam = y * S / r := by
  intro φ lam
  set P := C * s₀ + y * S * c₀ / r with hP
  have e1 : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by field_simp; linarith
  have key : (C * c₀ - y / r * S * s₀) ^ 2 + (x / r * S) ^ 2 = 1 - P ^ 2 := by
    rw [hP, show y * S * c₀ / r = y / r * S * c₀ by ring]
    linear_combination S ^ 2 * e1 + (C ^ 2 + (y / r) ^ 2 * S ^ 2) * h0 + h
  have hP1 : P ^ 2 ≤ 1 := by nlinarith [sq_nonneg (C * c₀ - y / r * S * s₀), sq_nonneg (x / r * S)]
  have hs : sin φ = P := sin_arcsin (by nlinarith) (by nlinarith)
  have hcp : 0 ≤ cos φ := cos_arcsin_nonneg _
  have hc2 : cos φ ^ 2 = 1 - P ^ 2 := by rw [← hs]; linarith [sin_sq_add_cos_sq φ]
  obtain ⟨a, b⟩ := arg_scaled (r * c₀ * cos φ) ((C - s₀ * sin φ) * r) (x * S * c₀) (by positivity) (by
    have e2 : C - s₀ * (C * s₀ + y * S * c₀ / r) = c₀ * (C * c₀ - y / r * S * s₀) := by linear_combination -C * h0
    rw [show (r * c₀ * cos φ) ^ 2 = r ^ 2 * c₀ ^ 2 * cos φ ^ 2 by ring, hc2, ← key, hs, hP, e2]
    field_simp)
  have hrc : r * c₀ ≠ 0 := by positivity
  have hA : c₀ * (cos φ * cos lam) = C - s₀ * P := by
    rw [← hs]
    exact mul_left_cancel₀ hr.ne' (by linear_combination a)
  refine ⟨hs, by rw [hs]; linarith, mul_left_cancel₀ hrc (by rw [← mul_assoc, b]; field_simp), ?_⟩
  refine mul_left_cancel₀ hc.ne' ?_
  rw [hs, hP]
  rw [hP] at hA
  linear_combination -s₀ * hA + (C * s₀ + y * S * c₀ / r) * h0

/-- The same from an origin on the equator. -/
theorem place_eq {x y r S C : ℝ} (hr : 0 < r) (hxy : r ^ 2 = x ^ 2 + y ^ 2) (h : S ^ 2 + C ^ 2 = 1) :
    let φ := arcsin (y * S / r)
    let lam := Complex.arg ⟨C * r, x * S⟩
    sin φ = y * S / r ∧ cos φ * cos lam = C ∧ cos φ * sin lam = x * S / r := by
  have := place (s₀ := 0) (c₀ := 1) (by norm_num) one_pos hr hxy h
  simp only [mul_zero, zero_mul, sub_zero, zero_add, one_mul, mul_one] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem abs_arcsin_le (t : ℝ) : |arcsin t| ≤ π / 2 :=
  abs_le.mpr ⟨neg_pi_div_two_le_arcsin t, arcsin_le_pi_div_two t⟩

/-- `place`, with names for the two angles. -/
theorem seen {s₀ c₀ x y r S C : ℝ} (h0 : s₀ ^ 2 + c₀ ^ 2 = 1) (hc : 0 < c₀) (hr : 0 < r) (hxy : r ^ 2 = x ^ 2 + y ^ 2)
    (h : S ^ 2 + C ^ 2 = 1) :
    ∃ φ lam, arcsin (C * s₀ + y * S * c₀ / r) = φ ∧ Complex.arg ⟨(C - s₀ * sin φ) * r, x * S * c₀⟩ = lam ∧
      |φ| ≤ π / 2 ∧ |lam| ≤ π ∧ s₀ * sin φ + c₀ * cos φ * cos lam = C ∧ cos φ * sin lam = x * S / r ∧
      c₀ * sin φ - s₀ * cos φ * cos lam = y * S / r ∧ sin φ = C * s₀ + y * S * c₀ / r := by
  obtain ⟨a, b, c, d⟩ := place (x := x) (y := y) h0 hc hr hxy h
  exact ⟨_, _, rfl, rfl, abs_arcsin_le _, Complex.abs_arg_le_pi _, b, c, d, a⟩

theorem seen_eq {x y r S C : ℝ} (hr : 0 < r) (hxy : r ^ 2 = x ^ 2 + y ^ 2) (h : S ^ 2 + C ^ 2 = 1) :
    ∃ φ lam, arcsin (y * S / r) = φ ∧ Complex.arg ⟨C * r, x * S⟩ = lam ∧ |φ| ≤ π / 2 ∧ |lam| ≤ π ∧
      cos φ * cos lam = C ∧ cos φ * sin lam = x * S / r ∧ sin φ = y * S / r := by
  obtain ⟨a, b, c⟩ := place_eq (x := x) (y := y) hr hxy h
  exact ⟨_, _, rfl, rfl, abs_arcsin_le _, Complex.abs_arg_le_pi _, b, c, a⟩

/-- Polar aspects: the longitude is the azimuth. -/
theorem polar_place {x y r : ℝ} (hr : 0 ≤ r) (hxy : r ^ 2 = x ^ 2 + y ^ 2) :
    r * sin (Complex.arg ⟨y, x⟩) = x ∧ r * cos (Complex.arg ⟨y, x⟩) = y :=
  (arg_scaled r y x hr (by linarith)).symm

end ProjModel.PaAz

namespace ProjModel.Gen.projections.stere

open Real PaAz

/-- `z = 2 atan t`: the half-angle formulas. -/
theorem pa_half (t : ℝ) : 1 + cos (2 * arctan t) = 2 / (1 + t ^ 2) ∧ sin (2 * arctan t) = 2 * t / (1 + t ^ 2) := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt hp.le
  have hq : 0 < √(1 + t ^ 2) := by positivity
  constructor
  · rw [cos_two_mul, cos_arctan, div_pow, hs]; ring
  · rw [sin_two_mul, sin_arctan, cos_arctan]
    rw [show 2 * (t / √(1 + t ^ 2)) * (1 / √(1 + t ^ 2)) = 2 * t / √(1 + t ^ 2) ^ 2 by field_simp, hs]

/-- Sphere, the four aspects: farther than `EPS10` from the origin of the map and nearer than `100000 akm1` (the Earth
but a cap of 130 m around the antipode), the place the inverse answers is drawn on the point asked. -/
theorem Stere.pa_sphere_plane_round_trip (o : Stere ℝ) (hk : 0 < o.akm1)
    (h0 : o.mode = .Oblique → o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1 ∧ 0 < o.cosph0) (x y : ℝ)
    (far : EPS10 < √(x ^ 2 + y ^ 2)) (near : √(x ^ 2 + y ^ 2) < 100000 * o.akm1) :
    ∃ lam phi, Stere.inverse_sphere o x y = .ok (lam, phi) ∧ |phi| ≤ π / 2 ∧ |lam| ≤ π ∧
      Stere.forward_sphere o lam phi = .ok (x, y) := by
  have hE : (0 : ℝ) ≤ EPS10 := by show (0 : ℝ) ≤ 1.0e-10; norm_num
  have hEv : (EPS10 : ℝ) = 1 / 10 ^ 10 := by show (1.0e-10 : ℝ) = _; norm_num
  obtain ⟨hr, hsq, hfar⟩ := dist_pos hE far
  unfold Stere.inverse_sphere Stere.forward_sphere
  generalize hrd : √(x ^ 2 + y ^ 2) = r at *
  have ht0 : 0 < r / o.akm1 := by positivity
  have ht1 : r / o.akm1 < 100000 := by rwa [div_lt_iff₀ hk]
  obtain ⟨hc, hs⟩ := pa_half (r / o.akm1)
  have hSC := sin_sq_add_cos_sq (2 * arctan (r / o.akm1))
  have hbig : ¬ 1 + cos (2 * arctan (r / o.akm1)) ≤ (EPS10 : ℝ) := by
    rw [hc, hEv, not_le, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hK : o.akm1 / (1 + cos (2 * arctan (r / o.akm1))) * sin (2 * arctan (r / o.akm1)) = r := by
    rw [hc, hs]; field_simp
  have hz : 2 * arctan (r / o.akm1) < π - 1 / 10 ^ 8 := by
    by_contra hn
    have h1 : 2 * arctan (r / o.akm1) < π := by linarith [arctan_lt_pi_div_two (r / o.akm1)]
    have h2 : cos (π - 2 * arctan (r / o.akm1)) = 1 - (1 + cos (2 * arctan (r / o.akm1))) + 0 := by
      rw [cos_pi_sub]; ring
    have h3 := one_sub_sq_div_two_le_cos (x := π - 2 * arctan (r / o.akm1))
    have h4 : (π - 2 * arctan (r / o.akm1)) ^ 2 ≤ (1 / 10 ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [hEv] at hbig
    rw [h2] at h3
    norm_num at *
    linarith
  have hTOL : (TOL : ℝ) = 1 / 10 ^ 8 := by show (1.0e-8 : ℝ) = _; norm_num
  cases hm : o.mode
  · -- South
    simp only
    pa_num
    simp only [hrd, hfar, ite_false]
    have h3 : 0 < arctan (r / o.akm1) := arctan_pos.mpr ht0
    obtain ⟨a, b⟩ := polar_place hr.le hsq
    refine ⟨_, _, rfl, abs_arcsin_le _, ?_, ?_⟩
    · split
      · simpa using pi_pos.le
      · exact Complex.abs_arg_le_pi _
    · rw [ite_arg _ _ _ fun h => ⟨h.2, h.1⟩, ← cos_pi_sub, ← sin_pi_div_two_sub,
        arcsin_sin (by linarith) (by linarith), ite_eq_right, show
          π / 4 + 1 / 2 * (π / 2 - (π - 2 * arctan (r / o.akm1))) = arctan (r / o.akm1) by ring, tan_arctan,
        mul_div_cancel₀ _ hk.ne', mul_comm (sin _), a, b]
      rw [not_lt, le_abs]
      right
      rw [hTOL]
      linarith
  · -- North
    simp only
    pa_num
    simp only [hrd, hfar, ite_false]
    have h3 : 0 < arctan (r / o.akm1) := arctan_pos.mpr ht0
    obtain ⟨a, b⟩ := polar_place (x := x) (y := -y) hr.le (by rw [neg_sq]; exact hsq)
    refine ⟨_, _, rfl, abs_arcsin_le _, ?_, ?_⟩
    · split
      · simpa using pi_pos.le
      · exact Complex.abs_arg_le_pi _
    · rw [ite_arg _ _ _ fun h => ⟨h.2, h.1⟩, ← sin_pi_div_two_sub,
        arcsin_sin (by linarith) (by linarith), ite_eq_right, show
          π / 4 + 1 / 2 * -(π / 2 - 2 * arctan (r / o.akm1)) = arctan (r / o.akm1) by ring, tan_arctan,
        mul_div_cancel₀ _ hk.ne', mul_comm (sin _), a, mul_neg, b, neg_neg]
      rw [not_lt, le_abs]
      right
      rw [hTOL]
      linarith
  · -- Oblique
    obtain ⟨hsc, hc0⟩ := h0 hm
    simp only
    pa_num
    simp only [hrd, hfar, ite_false]
    have hS : 0 < sin (2 * arctan (r / o.akm1)) := by rw [hs]; positivity
    generalize sin (2 * arctan (r / o.akm1)) = S at *
    generalize cos (2 * arctan (r / o.akm1)) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d, -⟩ := seen (x := x) (y := y) hsc hc0 hr hsq hSC
    have hC : 1 + C ≠ 0 := by rintro h; rw [h] at hbig; exact hbig hE
    refine ⟨lam, φ, ?_, h1, h2, ?_⟩
    · rw [hφ, hl, ite_eq_left_iff.mpr]
      intro hn
      rw [not_or, not_not, not_not] at hn
      rw [← hl, hn.1, hn.2]
      simpa using arg_zero'.symm
    · rw [add_assoc 1, b, ite_eq_right hbig, d, mul_assoc _ (cos φ), c]
      rw [scaled x hr hK, scaled y hr hK]
  · -- Equator
    simp only
    pa_num
    simp only [hrd, hfar, ite_false]
    have hS : 0 < sin (2 * arctan (r / o.akm1)) := by rw [hs]; positivity
    generalize sin (2 * arctan (r / o.akm1)) = S at *
    generalize cos (2 * arctan (r / o.akm1)) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d⟩ := seen_eq (x := x) (y := y) hr hsq hSC
    have hC : 1 + C ≠ 0 := by rintro h; rw [h] at hbig; exact hbig hE
    refine ⟨lam, φ, ?_, h1, h2, ?_⟩
    · rw [hφ, hl, ite_eq_left_iff.mpr]
      intro hn
      rw [not_or, not_not, not_not] at hn
      rw [← hl, hn.1, hn.2]
      simpa using arg_zero'.symm
    · rw [b, ite_eq_right hbig, d, mul_assoc _ (cos φ), c]
      rw [scaled x hr hK, scaled y hr hK]

end ProjModel.Gen.projections.stere

namespace ProjModel.Gen.projections.laea

open Real PaAz

/-- `z = 2 asin (r / 2)`. -/
theorem pa_chord {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) :
    cos (2 * arcsin (r * (1 / 2))) = 1 - r ^ 2 / 2 ∧ sin (2 * arcsin (r * (1 / 2))) = r * √(1 - r ^ 2 / 4) := by
  have hs : sin (arcsin (r * (1 / 2))) = r * (1 / 2) := sin_arcsin (by linarith) (by linarith)
  constructor
  · rw [cos_two_mul, cos_sq', hs]; ring
  · rw [sin_two_mul, hs, cos_arcsin, show 1 - (r * (1 / 2)) ^ 2 = 1 - r ^ 2 / 4 by ring]; ring

/-- The inverse on the sphere refuses exactly what is farther than 2 from the origin, off the disc of the world. -/
theorem Laea.pa_sphere_refused (o : Laea ℝ) (x y : ℝ) :
    Laea.inverse_sphere o x y = .error .OutsideDomain ↔ 2 < √(x ^ 2 + y ^ 2) := by
  unfold Laea.inverse_sphere
  pa_num
  by_cases h : 1 < √(x ^ 2 + y ^ 2) * (1 / 2)
  · rw [ite_eq_left h]
    exact ⟨fun _ => by linarith, fun _ => rfl⟩
  · rw [ite_eq_right h]
    refine ⟨fun h1 => ?_, fun h1 => absurd (by linarith) h⟩
    cases hm : o.mode <;> simp [hm] at h1

/-- Sphere, the four aspects, whole disc of the map but its centre and a rim of 1e-10: the place the inverse answers is
drawn on the point asked. -/
theorem Laea.pa_sphere_plane_round_trip (o : Laea ℝ)
    (h0 : o.mode = .Oblique → o.sinb1 ^ 2 + o.cosb1 ^ 2 = 1 ∧ 0 < o.cosb1)
    (hN : o.mode = .North → o.phi0 = π / 2) (hS : o.mode = .South → o.phi0 = -(π / 2)) (x y : ℝ)
    (far : EPS10 < √(x ^ 2 + y ^ 2)) (near : √(x ^ 2 + y ^ 2) < 2 - EPS10) :
    ∃ lam phi, Laea.inverse_sphere o x y = .ok (lam, phi) ∧ |phi| ≤ π / 2 ∧ |lam| ≤ π ∧
      Laea.forward_sphere o lam phi = .ok (x, y) := by
  have hE : (0 : ℝ) ≤ EPS10 := by show (0 : ℝ) ≤ 1.0e-10; norm_num
  have hEv : (EPS10 : ℝ) = 1 / 10 ^ 10 := by show (1.0e-10 : ℝ) = _; norm_num
  obtain ⟨hr, hsq, hfar⟩ := dist_pos hE far
  unfold Laea.inverse_sphere Laea.forward_sphere
  generalize hrd : √(x ^ 2 + y ^ 2) = r at *
  have h1 : ¬ 1 < r * (1 / 2) := by linarith
  obtain ⟨hc, hs⟩ := pa_chord hr.le (by linarith : r ≤ 2)
  have hSC := sin_sq_add_cos_sq (2 * arcsin (r * (1 / 2)))
  have hq : 0 < 1 - r ^ 2 / 4 := by nlinarith
  have hbig : ¬ 1 + cos (2 * arcsin (r * (1 / 2))) ≤ (EPS10 : ℝ) := by
    rw [hc, not_le]
    rw [hEv] at near ⊢
    nlinarith
  have hS0 : 0 < sin (2 * arcsin (r * (1 / 2))) := by rw [hs]; positivity
  have hK : √(2 / (1 + cos (2 * arcsin (r * (1 / 2))))) * sin (2 * arcsin (r * (1 / 2))) = r := by
    rw [hc, hs, show 2 / (1 + (1 - r ^ 2 / 2)) = (1 - r ^ 2 / 4)⁻¹ by field_simp; ring, sqrt_inv, mul_comm r, ← mul_assoc,
      inv_mul_cancel₀ (sqrt_pos.mpr hq).ne', one_mul]
  have hz0 : 0 < arcsin (r * (1 / 2)) := arcsin_pos.mpr (by linarith)
  have hz : 2 * arcsin (r * (1 / 2)) < π - 1 / 10 ^ 10 := by
    by_contra hn
    have h1 : 2 * arcsin (r * (1 / 2)) ≤ π := by linarith [arcsin_le_pi_div_two (r * (1 / 2))]
    have h3 := one_sub_sq_div_two_le_cos (x := π - 2 * arcsin (r * (1 / 2)))
    rw [cos_pi_sub] at h3
    have h4 : (π - 2 * arcsin (r * (1 / 2))) ^ 2 ≤ (1 / 10 ^ 10) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [hEv] at hbig
    norm_num at *
    linarith
  have hhalf : sin (arcsin (r * (1 / 2))) = r * (1 / 2) := sin_arcsin (by linarith) (by linarith)
  cases hm : o.mode
  · -- North
    simp only [hN hm]
    pa_num
    simp only [hrd, h1, ite_false]
    obtain ⟨a, b⟩ := polar_place (x := x) (y := -y) hr.le (by rw [neg_sq]; exact hsq)
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [pi_pos]
    · rw [ite_arg _ _ _ fun h => ⟨h.2, h.1⟩]
      exact Complex.abs_arg_le_pi _
    · rw [ite_arg _ _ _ fun h => ⟨h.2, h.1⟩, ite_eq_right, show
          π / 4 - (π / 2 - 2 * arcsin (r * (1 / 2))) * (1 / 2) = arcsin (r * (1 / 2)) by ring, hhalf,
        show 2 * (r * (1 / 2)) = r by ring, a, mul_neg, b, neg_neg]
      rw [not_lt, le_abs]
      left
      rw [hEv]
      linarith
  · -- South
    simp only [hS hm]
    pa_num
    simp only [hrd, h1, ite_false]
    obtain ⟨a, b⟩ := polar_place (x := x) (y := y) hr.le hsq
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [pi_pos]
    · rw [ite_arg _ _ _ fun h => ⟨h.2, h.1⟩]
      exact Complex.abs_arg_le_pi _
    · rw [ite_arg _ _ _ fun h => ⟨h.2, h.1⟩, ite_eq_right, show
          π / 4 - (2 * arcsin (r * (1 / 2)) - π / 2) * (1 / 2) = π / 2 - arcsin (r * (1 / 2)) by ring,
        cos_pi_div_two_sub, hhalf, show 2 * (r * (1 / 2)) = r by ring, a, b]
      rw [not_lt, le_abs]
      right
      rw [hEv]
      linarith
  · -- Equator
    simp only
    pa_num
    simp only [hrd, h1, hfar, ite_false]
    generalize sin (2 * arcsin (r * (1 / 2))) = S at *
    generalize cos (2 * arcsin (r * (1 / 2))) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d⟩ := seen_eq (x := x) (y := y) hr hsq hSC
    refine ⟨lam, φ, ?_, h1, h2, ?_⟩
    · rw [hφ, ite_arg _ _ _ fun h => ⟨h.2, h.1⟩, hl]
    · rw [b, ite_eq_right hbig, d, mul_assoc _ (cos φ), c]
      rw [scaled x hr hK, scaled y hr hK]
  · -- Oblique
    obtain ⟨hsc, hc0⟩ := h0 hm
    simp only
    pa_num
    simp only [hrd, h1, hfar, ite_false]
    generalize sin (2 * arcsin (r * (1 / 2))) = S at *
    generalize cos (2 * arcsin (r * (1 / 2))) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d, -⟩ := seen (x := x) (y := y) hsc hc0 hr hsq hSC
    refine ⟨lam, φ, ?_, h1, h2, ?_⟩
    · rw [hφ, ite_arg _ _ _ fun h => ⟨h.2, h.1⟩, ← mul_assoc, mul_comm (sin φ), hl]
    · rw [add_assoc 1, b, ite_eq_right hbig, d, mul_assoc _ (cos φ), c]
      rw [scaled x hr hK, scaled y hr hK]

end ProjModel.Gen.projections.laea

namespace ProjModel.Gen.projections.gnom

open Real PaAz

/-- Sphere, the four aspects, every point of the plane at more than `EPS10` and less than 10⁹ radii from the origin: the
place the inverse answers is drawn on the point asked. The map covers the plane: nothing is refused. -/
theorem Gnom.pa_plane_round_trip (o : Gnom ℝ) (hg : o.geodesic = none)
    (h0 : o.mode = .Oblique → o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1 ∧ 0 < o.cosph0) (x y : ℝ)
    (far : EPS10 < √(x ^ 2 + y ^ 2)) (near : √(x ^ 2 + y ^ 2) < 10 ^ 9) :
    ∃ lam phi, Gnom.inverse o x y = .ok (lam, phi) ∧ |phi| ≤ π / 2 ∧ |lam| ≤ π ∧
      Gnom.forward o lam phi = .ok (x, y) := by
  have hE : (0 : ℝ) ≤ EPS10 := by show (0 : ℝ) ≤ 1.0e-10; norm_num
  have hEv : (EPS10 : ℝ) = 1 / 10 ^ 10 := by show (1.0e-10 : ℝ) = _; norm_num
  obtain ⟨hr, hsq, hfar⟩ := dist_pos hE far
  unfold Gnom.inverse Gnom.forward
  generalize hrd : √(x ^ 2 + y ^ 2) = r at *
  have hSC := sin_sq_add_cos_sq (arctan r)
  have hC0 : 0 < cos (arctan r) := cos_arctan_pos r
  have hw : √(1 - sin (arctan r) * sin (arctan r)) = cos (arctan r) := by
    rw [← sq, ← cos_sq', sqrt_sq hC0.le]
  have hK : 1 / cos (arctan r) * sin (arctan r) = r := by
    rw [one_div_mul_eq_div, ← tan_eq_sin_div_cos, tan_arctan]
  have hbig : ¬ cos (arctan r) ≤ (EPS10 : ℝ) := by
    rw [hEv, not_le, cos_arctan, one_div_lt_one_div (by norm_num) (by positivity), sqrt_lt' (by norm_num)]
    nlinarith
  have hz0 : 0 < arctan r := arctan_pos.mpr hr
  have hz1 := arctan_lt_pi_div_two r
  cases hm : o.mode
  · -- North
    simp only [hg]
    pa_num
    simp only [hrd, hfar, ite_false]
    obtain ⟨a, b⟩ := polar_place (x := x) (y := -y) hr.le (by rw [neg_sq]; exact hsq)
    refine ⟨_, _, rfl, by rw [abs_le]; constructor <;> linarith, Complex.abs_arg_le_pi _, ?_⟩
    rw [sin_pi_div_two_sub, cos_pi_div_two_sub, ite_eq_right hbig, hK, a, mul_neg, b, neg_neg]
  · -- South
    simp only [hg]
    pa_num
    simp only [hrd, hfar, ite_false]
    obtain ⟨a, b⟩ := polar_place (x := x) (y := y) hr.le hsq
    refine ⟨_, _, rfl, by rw [abs_le]; constructor <;> linarith, Complex.abs_arg_le_pi _, ?_⟩
    rw [sin_sub_pi_div_two, cos_sub_pi_div_two, neg_neg, ite_eq_right hbig, hK, a, b]
  · -- Equator
    simp only [hg]
    pa_num
    simp only [hrd, hfar, ite_false, hw, clamped]
    generalize sin (arctan r) = S at *
    generalize cos (arctan r) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d⟩ := seen_eq (x := x) (y := y) hr hsq hSC
    refine ⟨lam, φ, by rw [hφ, hl], h1, h2, ?_⟩
    rw [b, ite_eq_right hbig, d, mul_assoc _ (cos φ), c, scaled x hr hK, scaled y hr hK]
  · -- Oblique
    obtain ⟨hsc, hc0⟩ := h0 hm
    simp only [hg]
    pa_num
    simp only [hrd, hfar, ite_false, hw, clamped]
    generalize sin (arctan r) = S at *
    generalize cos (arctan r) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d, -⟩ := seen (x := x) (y := y) hsc hc0 hr hsq hSC
    refine ⟨lam, φ, by rw [hφ, ← mul_assoc, hl], h1, h2, ?_⟩
    rw [b, ite_eq_right hbig, d, mul_assoc _ (cos φ), c, scaled x hr hK, scaled y hr hK]

end ProjModel.Gen.projections.gnom

namespace ProjModel.Gen.projections.ortho

open Real PaAz

/-- `+alpha` and `+k_0` are undone, both ways. -/
theorem Ortho.pa_rotate (o : Ortho ℝ) (hk : o.k0 ≠ 0) (ha : o.sinalpha ^ 2 + o.cosalpha ^ 2 = 1) (x y : ℝ) :
    (let p := Ortho.rotate_inv o x y; Ortho.rotate_fwd o p.1 p.2) = (x, y) ∧
      (let p := Ortho.rotate_fwd o x y; Ortho.rotate_inv o p.1 p.2) = (x, y) ∧
      (Ortho.rotate_inv o x y).1 ^ 2 + (Ortho.rotate_inv o x y).2 ^ 2 = (x ^ 2 + y ^ 2) / o.k0 ^ 2 := by
  unfold Ortho.rotate_inv Ortho.rotate_fwd
  pa_num
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    · field_simp; linear_combination x * ha
    · field_simp; linear_combination y * ha
  · congr 1
    · field_simp; linear_combination x * ha
    · field_simp; linear_combination y * ha
  · field_simp; linear_combination (x ^ 2 + y ^ 2) * ha

/-- The unrotated spherical inverse refuses exactly what is farther than `1 + EPS10` from the origin. -/
theorem Ortho.pa_unrotated_refused (o : Ortho ℝ) (x y : ℝ) :
    Ortho.sphere_inverse_unrotated o x y = .error .OutsideDomain ↔ 1 + EPS10 < √(x ^ 2 + y ^ 2) := by
  have hE : (0 : ℝ) ≤ EPS10 := by show (0 : ℝ) ≤ 1.0e-10; norm_num
  unfold Ortho.sphere_inverse_unrotated
  pa_num
  by_cases h : 1 + EPS10 < √(x ^ 2 + y ^ 2)
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
    simp [h]
  · refine ⟨fun h1 => ?_, fun h1 => absurd h1 h⟩
    rw [ite_eq_right (by linarith : ¬ (EPS10 : ℝ) < √(x ^ 2 + y ^ 2) - 1)] at h1
    split at h1 <;> split at h1 <;> cases h1

theorem quarter (a b : ℝ) (p : Prop) [Decidable p] (h : p → a = 0) :
    (if p then if b = 0 then 0 else if b < 0 then -(π / 2) else π / 2 else Complex.arg ⟨a, b⟩) = Complex.arg ⟨a, b⟩ := by
  split
  · rename_i hp
    rw [h hp]
    rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [ite_eq_right hb.ne, ite_eq_left hb]
      exact (Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨rfl, hb⟩).symm
    · rw [ite_eq_left hb, hb, arg_zero']
    · rw [ite_eq_right hb.ne', ite_eq_right (not_lt.mpr hb.le)]
      exact (Complex.arg_eq_pi_div_two_iff.mpr ⟨rfl, hb⟩).symm
  · rfl

/-- Sphere, the four aspects, whatever `+alpha` and `+k_0`: over the whole disc of the hemisphere, rim included and centre
excluded, the place the inverse answers is drawn on the point asked. -/
theorem Ortho.pa_sphere_plane_round_trip (o : Ortho ℝ) (hk : 0 < o.k0) (ha : o.sinalpha ^ 2 + o.cosalpha ^ 2 = 1)
    (h0 : o.mode = .Oblique → o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1 ∧ 0 < o.cosph0)
    (hN : o.mode = .North → o.phi0 = π / 2) (hS : o.mode = .South → o.phi0 = -(π / 2)) (x y : ℝ)
    (far : EPS10 * o.k0 < √(x ^ 2 + y ^ 2)) (near : √(x ^ 2 + y ^ 2) ≤ o.k0) :
    ∃ lam phi, Ortho.sphere_inverse o x y = .ok (lam, phi) ∧ |phi| ≤ π / 2 ∧ |lam| ≤ π ∧
      Ortho.sphere_forward o lam phi = .ok (x, y) := by
  have hE : (0 : ℝ) ≤ EPS10 := by show (0 : ℝ) ≤ 1.0e-10; norm_num
  obtain ⟨back, -, len⟩ := o.pa_rotate hk.ne' ha x y
  unfold Ortho.sphere_inverse
  generalize hp : Ortho.rotate_inv o x y = p at *
  obtain ⟨u, v⟩ := p
  simp only at back len ⊢
  have hd : √(u ^ 2 + v ^ 2) = √(x ^ 2 + y ^ 2) / o.k0 := by
    rw [len, sqrt_div (by positivity), sqrt_sq hk.le]
  have far' : EPS10 < √(u ^ 2 + v ^ 2) := by rwa [hd, lt_div_iff₀ hk]
  have near' : √(u ^ 2 + v ^ 2) ≤ 1 := by rwa [hd, div_le_one hk]
  suffices main : ∃ lam phi, Ortho.sphere_inverse_unrotated o u v = .ok (lam, phi) ∧ |phi| ≤ π / 2 ∧ |lam| ≤ π ∧
      Ortho.sphere_forward o lam phi = .ok (Ortho.rotate_fwd o u v) by
    rwa [back] at main
  clear hp back len hd far near
  obtain ⟨hr, hsq, hfar⟩ := dist_pos hE far'
  unfold Ortho.sphere_inverse_unrotated Ortho.sphere_forward
  generalize hrd : √(u ^ 2 + v ^ 2) = r at *
  have h1 : ¬ 1 < r := not_lt.mpr near'
  have hSC : r ^ 2 + √(1 - r * r) ^ 2 = 1 := by rw [sq_sqrt (by nlinarith)]; ring
  have hC0 : 0 ≤ √(1 - r * r) := sqrt_nonneg _
  have hC : ¬ √(1 - r * r) < -(EPS10 : ℝ) := by linarith
  have hz0 := arccos_nonneg r
  have hz1 : arccos r ≤ π / 2 := arccos_le_pi_div_two.mpr hr.le
  have hcos : cos (arccos r) = r := cos_arccos (by linarith) near'
  cases hm : o.mode
  · -- North
    simp only [hN hm]
    pa_num
    simp only [hrd, h1, hfar, ite_false, and_false]
    obtain ⟨a, b⟩ := polar_place (x := u) (y := -v) hr.le (by rw [neg_sq]; exact hsq)
    refine ⟨_, _, rfl, by rw [abs_le]; constructor <;> linarith, Complex.abs_arg_le_pi _, ?_⟩
    rw [ite_eq_right, hcos, a, mul_neg, b, neg_neg]
    rw [not_lt, abs_of_nonpos (by linarith)]
    linarith
  · -- South
    simp only [hS hm]
    pa_num
    simp only [hrd, h1, hfar, ite_false, and_false]
    obtain ⟨a, b⟩ := polar_place (x := u) (y := v) hr.le hsq
    refine ⟨_, _, rfl, by rw [abs_le]; constructor <;> linarith, Complex.abs_arg_le_pi _, ?_⟩
    rw [ite_eq_right, cos_neg, hcos, a, b]
    rw [not_lt, abs_of_nonneg (by linarith)]
    linarith
  · -- Equator
    simp only
    unfold clamp_asin
    pa_num
    simp only [hrd, h1, hfar, ite_false, clamped']
    generalize √(1 - r * r) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d⟩ := seen_eq (x := u) (y := v) hr hsq hSC
    refine ⟨lam, φ, ?_, h1, h2, ?_⟩
    · rw [hφ, quarter _ _ _ fun h => h, hl]
    · rw [ite_eq_right (by rw [b]; exact hC), d, c, mul_div_cancel_right₀ _ hr.ne', mul_div_cancel_right₀ _ hr.ne']
  · -- Oblique
    obtain ⟨hsc, hc0⟩ := h0 hm
    simp only
    unfold clamp_asin
    pa_num
    simp only [hrd, h1, hfar, ite_false, clamped']
    generalize √(1 - r * r) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d, e⟩ := seen (x := u) (y := v) hsc hc0 hr hsq hSC
    refine ⟨lam, φ, ?_, h1, h2, ?_⟩
    · rw [hφ, quarter _ _ _ fun h => h, ← e, hl]
    · rw [ite_eq_right (by rw [b]; exact hC), d, c, mul_div_cancel_right₀ _ hr.ne', mul_div_cancel_right₀ _ hr.ne']

end ProjModel.Gen.projections.ortho

namespace ProjModel.Gen.projections.nsper

open Real PaAz

/-- `n` the height of the eye in radii, `r` the distance on the plane, `D` the root the inverse takes: the `sin z = S` it
computes is that of a visible point drawn at `r`. -/
theorem pa_seen_at {n r D : ℝ} (hn : 0 < n) (hr : 0 < r) (hD : 0 ≤ D) (h : D ^ 2 = 1 - r * r * ((1 + n + 1) / n)) :
    let S := (1 + n - D) / (n / r + r / n)
    let C := √(1 - S * S)
    S ^ 2 + C ^ 2 = 1 ∧ 0 ≤ C ∧ 1 / (1 + n) ≤ C ∧ n / (1 + n - C) * S = r := by
  intro S C
  have hs : 0 < n ^ 2 + r ^ 2 := by positivity
  have hS : S = (1 + n - D) * (n * r) / (n ^ 2 + r ^ 2) := by
    show (1 + n - D) / (n / r + r / n) = _
    rw [show n / r + r / n = (n ^ 2 + r ^ 2) / (n * r) by field_simp, div_div_eq_mul_div]
  have h' : n * D ^ 2 = n - r ^ 2 * (n + 2) := by rw [h]; field_simp; ring
  set C₀ := ((1 + n) * r ^ 2 + n ^ 2 * D) / (n ^ 2 + r ^ 2) with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  have hsum : S ^ 2 + C₀ ^ 2 = 1 := by
    rw [hS, hC₀, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    linear_combination n * (n ^ 2 + r ^ 2) * h'
  have hC : C = C₀ := by
    show √(1 - S * S) = _
    rw [show 1 - S * S = C₀ ^ 2 by linarith, sqrt_sq hC0]
  have hD1 : D ≤ 1 + n := by
    have : D ^ 2 ≤ 1 := by rw [h]; have : 0 ≤ r * r * ((1 + n + 1) / n) := by positivity
                           linarith
    nlinarith
  have hsub : 1 + n - C₀ = n * S / r := by
    rw [hS, hC₀]; field_simp; ring
  have hSp : 0 < S := by
    rw [hS]
    refine div_pos (mul_pos ?_ (by positivity)) hs
    have : D ^ 2 ≤ 1 := by rw [h]; have : 0 ≤ r * r * ((1 + n + 1) / n) := by positivity
                           linarith
    nlinarith
  refine ⟨by rw [hC]; exact hsum, by rw [hC]; exact hC0, ?_, ?_⟩
  · rw [hC, hC₀, div_le_div_iff₀ (by positivity) hs]
    nlinarith [mul_nonneg (mul_nonneg hn.le hD) (sub_nonneg.mpr hD1)]
  · rw [hC, hsub]
    field_simp

/-- `+proj=nsper` on the sphere (not tilted), the four aspects, the eye at the height `n` in radii: a point of the plane
inside the horizon, `r² (n + 2) / n ≤ 1`, and off the centre is answered by a place which is drawn on it. -/
theorem NsPer.pa_plane_round_trip (o : NsPer ℝ) (ht : o.tilt = false) (hn : 0 < o.pn1) (hp : o.p = 1 + o.pn1)
    (hrp : o.rp = 1 / o.p) (hf : o.pfact = (o.p + 1) / o.pn1)
    (h0 : o.mode = .Oblique → o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1 ∧ 0 < o.cosph0) (x y : ℝ)
    (far : EPS10 < √(x ^ 2 + y ^ 2)) (inside : (x ^ 2 + y ^ 2) * o.pfact ≤ 1) :
    ∃ lam phi, NsPer.inverse o x y = .ok (lam, phi) ∧ |phi| ≤ π / 2 ∧ |lam| ≤ π ∧
      NsPer.forward o lam phi = .ok (x, y) := by
  have hE : (0 : ℝ) ≤ EPS10 := by show (0 : ℝ) ≤ 1.0e-10; norm_num
  obtain ⟨hr, hsq, hfar⟩ := dist_pos hE far
  unfold NsPer.inverse NsPer.forward
  rw [← hsq] at inside
  generalize hrd : √(x ^ 2 + y ^ 2) = r at *
  have hq : ¬ 1 - r * r * o.pfact < 0 := by rw [← sq]; linarith
  have hD : √(1 - r * r * o.pfact) ^ 2 = 1 - r * r * ((1 + o.pn1 + 1) / o.pn1) := by
    rw [sq_sqrt (not_lt.mp hq), hf, hp]
  obtain ⟨hSC, hC0, hC, hK⟩ := pa_seen_at hn hr (sqrt_nonneg _) hD
  rw [← hp] at hSC hC0 hC hK
  rw [← hrp] at hC
  have hC' := not_lt.mpr hC
  cases hm : o.mode
  · -- North
    simp only [ht]
    pa_num
    simp only [hrd, hfar, hq, ite_false]
    generalize (o.p - √(1 - r * r * o.pfact)) / (o.pn1 / r + r / o.pn1) = S at *
    generalize √(1 - S * S) = C at *
    obtain ⟨a, b⟩ := polar_place (x := x) (y := -y) hr.le (by rw [neg_sq]; exact hsq)
    have hS : 0 ≤ S := by
      by_contra hn'
      have : 0 < o.p - C := by nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos (div_pos hn this).le (not_le.mp hn').le
      linarith
    have hs : sin (arcsin C) = C := sin_arcsin (by linarith) (by nlinarith)
    have hc : cos (arcsin C) = S := by rw [cos_arcsin, show 1 - C ^ 2 = S ^ 2 by linarith, sqrt_sq hS]
    refine ⟨_, _, rfl, abs_arcsin_le _, Complex.abs_arg_le_pi _, ?_⟩
    rw [hs, hc, ite_eq_right hC', hK, a, mul_neg, b, neg_neg]
  · -- South
    simp only [ht]
    pa_num
    simp only [hrd, hfar, hq, ite_false]
    generalize (o.p - √(1 - r * r * o.pfact)) / (o.pn1 / r + r / o.pn1) = S at *
    generalize √(1 - S * S) = C at *
    obtain ⟨a, b⟩ := polar_place (x := x) (y := y) hr.le hsq
    have hS : 0 ≤ S := by
      by_contra hn'
      have : 0 < o.p - C := by nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos (div_pos hn this).le (not_le.mp hn').le
      linarith
    have hs : sin (arcsin C) = C := sin_arcsin (by linarith) (by nlinarith)
    have hc : cos (arcsin C) = S := by rw [cos_arcsin, show 1 - C ^ 2 = S ^ 2 by linarith, sqrt_sq hS]
    refine ⟨_, _, rfl, by rw [abs_neg]; exact abs_arcsin_le _, Complex.abs_arg_le_pi _, ?_⟩
    rw [sin_neg, cos_neg, neg_neg, hs, hc, ite_eq_right hC', hK, a, b]
  · -- Equator
    simp only [ht]
    pa_num
    simp only [hrd, hfar, hq, ite_false]
    generalize (o.p - √(1 - r * r * o.pfact)) / (o.pn1 / r + r / o.pn1) = S at *
    generalize √(1 - S * S) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d⟩ := seen_eq (x := x) (y := y) hr hsq hSC
    refine ⟨lam, φ, by rw [hφ, hl], h1, h2, ?_⟩
    rw [ite_eq_right (by rw [b]; exact hC'), b, d, mul_assoc _ (cos φ), c, scaled x hr hK, scaled y hr hK]
  · -- Oblique
    obtain ⟨hsc, hc0⟩ := h0 hm
    simp only [ht]
    pa_num
    simp only [hrd, hfar, hq, ite_false]
    generalize (o.p - √(1 - r * r * o.pfact)) / (o.pn1 / r + r / o.pn1) = S at *
    generalize √(1 - S * S) = C at *
    obtain ⟨φ, lam, hφ, hl, h1, h2, b, c, d, -⟩ := seen (x := x) (y := y) hsc hc0 hr hsq hSC
    refine ⟨lam, φ, by rw [hφ, ← mul_assoc, hl], h1, h2, ?_⟩
    rw [ite_eq_right (by rw [b]; exact hC'), b, d, mul_assoc _ (cos φ), c, scaled x hr hK, scaled y hr hK]

end ProjModel.Gen.projections.nsper
