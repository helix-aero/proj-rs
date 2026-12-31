import ProjProofs.Core.Projmath
import ProjModel.Gen.tmerc_approx.s00

/-! # `tmerc +approx` on the sphere: conformal up to the first term its series drop -/

namespace ProjModel.X2TmercApprox

open Real LemmasB Gen.projmath

open Filter Topology Gen.tmerc_approx

/-- Near `(lam, phi)` the kernel answers; there `u`, the image of the parallel, and `v`, that of the meridian, both for one
unit of length on the ground, are such that `v` is the quarter turn of `u` up to `ε |u|`, and `|u| = k > 0`. With `ε = 0`
the map is conformal with the point scale `k`. `P` and `M` are the lengths on the ground of one radian of longitude and of
one radian of latitude, in semi-major axes. -/
def NearConformal {ε' : Type} (f : ℝ → ℝ → Except ε' (ℝ × ℝ)) (P M lam phi k ε : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      0 < k ∧ (ux / P) ^ 2 + (uy / P) ^ 2 = k ^ 2 ∧
      (vx / M + uy / P) ^ 2 + (vy / M - ux / P) ^ 2 ≤ (ε * k) ^ 2

/-! ## The two series -/

/-- The terms of the easting and of the northing, by powers of the longitude. -/
noncomputable def ex (k a3 a5 a7 l p : ℝ) : ℝ :=
  k * (l * cos p + a3 * l ^ 3 * (cos p ^ 3 - cos p * sin p ^ 2) +
    a3 * a5 * l ^ 5 * (5 * cos p ^ 5 - 18 * cos p ^ 3 * sin p ^ 2 + cos p * sin p ^ 4) +
    a3 * a5 * a7 * l ^ 7 * (61 * cos p ^ 7 - 479 * cos p ^ 5 * sin p ^ 2 + 179 * cos p ^ 3 * sin p ^ 4 - cos p * sin p ^ 6))
noncomputable def no (k m a4 a6 a8 l p : ℝ) : ℝ :=
  k * (p - m + l ^ 2 / 2 * (cos p * sin p) + a4 * l ^ 4 / 2 * (5 * cos p ^ 3 * sin p - cos p * sin p ^ 3) +
    a4 * a6 * l ^ 6 / 2 * (61 * cos p ^ 5 * sin p - 58 * cos p ^ 3 * sin p ^ 3 + cos p * sin p ^ 5) +
    a4 * a6 * a8 * l ^ 8 / 2 * (1385 * cos p ^ 7 * sin p - 3111 * cos p ^ 5 * sin p ^ 3 + 543 * cos p ^ 3 * sin p ^ 5 -
      cos p * sin p ^ 7))

theorem x2_approx_formula (o : ApproxTmerc ℝ) (he : o.es = 0) (hp : o.esp = 0)
    (hm : ∀ p, Meridian.forward o.meridian p = p) (l p : ℝ) (hl : |l| ≤ π / 2) (hc : 1.0e-10 < cos p) :
    ApproxTmerc.fwd_unit o l p = .ok (ex o.k0 FC3 FC5 FC7 l p, no o.k0 o.ml0 FC4 FC6 FC8 l p) := by
  have h := abs_le.mp hl
  have c0 : 0 < cos p := lt_trans (by norm_num) hc
  have i1 : (FC1 : ℝ) = 1 := by unfold FC1; exact lit1
  have i2 : (FC2 : ℝ) = 1 / 2 := by unfold FC2; exact lit05
  unfold ApproxTmerc.fwd_unit
  num_goal
  have L : (61.0 : ℝ) = 61 ∧ (179.0 : ℝ) = 179 ∧ (479.0 : ℝ) = 479 ∧ (5.0 : ℝ) = 5 ∧ (18.0 : ℝ) = 18 ∧ (14.0 : ℝ) = 14 ∧
      (58.0 : ℝ) = 58 ∧ (1385.0 : ℝ) = 1385 ∧ (543.0 : ℝ) = 543 ∧ (3111.0 : ℝ) = 3111 ∧ (270.0 : ℝ) = 270 ∧
      (330.0 : ℝ) = 330 ∧ (9.0 : ℝ) = 9 := by norm_num
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13⟩ := L
  simp only [L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13]
  rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; exact h), ite_eq_left (by rw [abs_of_pos c0]; exact hc), he, hp, hm, i1, i2]
  simp only [zero_mul, mul_zero, sub_zero, sqrt_one, div_one, add_zero]
  generalize (FC3 : ℝ) = a3
  generalize (FC5 : ℝ) = a5
  generalize (FC7 : ℝ) = a7
  generalize (FC4 : ℝ) = a4
  generalize (FC6 : ℝ) = a6
  generalize (FC8 : ℝ) = a8
  unfold ex no
  congr 1
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
    ring
  · simp only
    field_simp
    ring

/-- The polynomials the derivatives leave. -/
noncomputable def q2 (c s : ℝ) : ℝ := c ^ 2 - s ^ 2
noncomputable def q4 (c s : ℝ) : ℝ := 5 * c ^ 4 - 18 * c ^ 2 * s ^ 2 + s ^ 4
noncomputable def q6 (c s : ℝ) : ℝ := 61 * c ^ 6 - 479 * c ^ 4 * s ^ 2 + 179 * c ^ 2 * s ^ 4 - s ^ 6
noncomputable def q8 (c s : ℝ) : ℝ := 1385 * c ^ 8 - 19028 * c ^ 6 * s ^ 2 + 18270 * c ^ 4 * s ^ 4 - 1636 * c ^ 2 * s ^ 6 + s ^ 8
noncomputable def r4 (c s : ℝ) : ℝ := 5 * c ^ 2 * s - s ^ 3
noncomputable def r6 (c s : ℝ) : ℝ := 61 * c ^ 4 * s - 58 * c ^ 2 * s ^ 3 + s ^ 5
noncomputable def r8 (c s : ℝ) : ℝ := 1385 * c ^ 6 * s - 3111 * c ^ 4 * s ^ 3 + 543 * c ^ 2 * s ^ 5 - s ^ 7

theorem x2_approx_deriv (k m a3 a4 a5 a6 a7 a8 lam phi : ℝ) :
    HasDerivAt (fun l => ex k a3 a5 a7 l phi) (k * cos phi * (1 + 3 * a3 * lam ^ 2 * q2 (cos phi) (sin phi) +
      5 * (a3 * a5) * lam ^ 4 * q4 (cos phi) (sin phi) + 7 * (a3 * a5 * a7) * lam ^ 6 * q6 (cos phi) (sin phi))) lam ∧
    HasDerivAt (fun l => no k m a4 a6 a8 l phi) (k * cos phi * (lam * sin phi + 2 * a4 * lam ^ 3 * r4 (cos phi) (sin phi) +
      3 * (a4 * a6) * lam ^ 5 * r6 (cos phi) (sin phi) + 4 * (a4 * a6 * a8) * lam ^ 7 * r8 (cos phi) (sin phi))) lam ∧
    HasDerivAt (fun p => ex k a3 a5 a7 lam p) (-(k * (lam * sin phi + a3 * lam ^ 3 * r4 (cos phi) (sin phi) +
      a3 * a5 * lam ^ 5 * r6 (cos phi) (sin phi) + a3 * a5 * a7 * lam ^ 7 * r8 (cos phi) (sin phi)))) phi ∧
    HasDerivAt (fun p => no k m a4 a6 a8 lam p) (k * (1 + lam ^ 2 / 2 * q2 (cos phi) (sin phi) +
      a4 / 2 * lam ^ 4 * q4 (cos phi) (sin phi) + a4 * a6 / 2 * lam ^ 6 * q6 (cos phi) (sin phi) +
      a4 * a6 * a8 / 2 * lam ^ 8 * q8 (cos phi) (sin phi))) phi := by
  have pw : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * lam ^ n) lam := fun n => by
    simpa using hasDerivAt_pow (n + 1) lam
  have mm : ∀ (i j : ℕ), HasDerivAt (fun p => cos p ^ (i + 1) * sin p ^ (j + 1))
      (((j : ℝ) + 1) * cos phi ^ (i + 2) * sin phi ^ j - ((i : ℝ) + 1) * cos phi ^ i * sin phi ^ (j + 2)) phi := by
    intro i j
    refine (((hasDerivAt_cos phi).fun_pow (i + 1)).mul ((hasDerivAt_sin phi).fun_pow (j + 1))).congr_deriv ?_
    push_cast
    ring
  have nn : ∀ i : ℕ, HasDerivAt (fun p => cos p ^ (i + 1)) (-(((i : ℝ) + 1) * cos phi ^ i * sin phi)) phi := by
    intro i
    refine ((hasDerivAt_cos phi).fun_pow (i + 1)).congr_deriv ?_
    push_cast
    ring
  unfold ex no q2 q4 q6 q8 r4 r6 r8
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((((((pw 0).mul_const (k * cos phi)).add ((pw 2).mul_const (k * a3 * (cos phi ^ 3 - cos phi * sin phi ^ 2)))).add
      ((pw 4).mul_const (k * a3 * a5 * (5 * cos phi ^ 5 - 18 * cos phi ^ 3 * sin phi ^ 2 + cos phi * sin phi ^ 4)))).add
      ((pw 6).mul_const (k * a3 * a5 * a7 * (61 * cos phi ^ 7 - 479 * cos phi ^ 5 * sin phi ^ 2 +
        179 * cos phi ^ 3 * sin phi ^ 4 - cos phi * sin phi ^ 6)))).congr_of_eventuallyEq
      (Eventually.of_forall fun l => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply]; ring
    · push_cast; ring
  · refine (((((pw 1).mul_const (k / 2 * (cos phi * sin phi))).add
      ((pw 3).mul_const (k * a4 / 2 * (5 * cos phi ^ 3 * sin phi - cos phi * sin phi ^ 3)))).add
      ((pw 5).mul_const (k * a4 * a6 / 2 * (61 * cos phi ^ 5 * sin phi - 58 * cos phi ^ 3 * sin phi ^ 3 +
        cos phi * sin phi ^ 5)))).add ((pw 7).mul_const (k * a4 * a6 * a8 / 2 * (1385 * cos phi ^ 7 * sin phi -
        3111 * cos phi ^ 5 * sin phi ^ 3 + 543 * cos phi ^ 3 * sin phi ^ 5 - cos phi * sin phi ^ 7))) |>.add_const
      (k * (phi - m)) |>.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply]; ring
    · push_cast; ring
  · have d := ((((nn 0).const_mul (k * lam)).add (((nn 2).sub (mm 0 1)).const_mul (k * a3 * lam ^ 3))).add
      ((((nn 4).const_mul 5).sub ((mm 2 1).const_mul 18)).add (mm 0 3) |>.const_mul (k * a3 * a5 * lam ^ 5))).add
      (((((nn 6).const_mul 61).sub ((mm 4 1).const_mul 479)).add ((mm 2 3).const_mul 179)).sub (mm 0 5)
        |>.const_mul (k * a3 * a5 * a7 * lam ^ 7))
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply]; ring
    · push_cast; ring
  · have d := (((((hasDerivAt_id phi).sub_const m).const_mul k).add ((mm 0 0).const_mul (k * lam ^ 2 / 2))).add
      ((((mm 2 0).const_mul 5).sub (mm 0 2)).const_mul (k * a4 * lam ^ 4 / 2))).add
      ((((mm 4 0).const_mul 61).sub ((mm 2 2).const_mul 58)).add (mm 0 4) |>.const_mul (k * a4 * a6 * lam ^ 6 / 2)) |>.add
      (((((mm 6 0).const_mul 1385).sub ((mm 4 2).const_mul 3111)).add ((mm 2 4).const_mul 543)).sub (mm 0 6)
        |>.const_mul (k * a4 * a6 * a8 * lam ^ 8 / 2))
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply, id]; ring
    · push_cast
      ring

set_option maxHeartbeats 1000000 in
/-- What the cut and the decimal constants cost, against what the series keep. -/
theorem x2_approx_cut {s c l : ℝ} (h : s ^ 2 + c ^ 2 = 1) (hl : |l| ≤ 1 / 2) :
    4 / 5 ≤ 1 + 3 * FC3 * l ^ 2 * q2 c s + 5 * (FC3 * FC5) * l ^ 4 * q4 c s + 7 * (FC3 * FC5 * FC7) * l ^ 6 * q6 c s ∧
    ((1 + l ^ 2 / 2 * q2 c s + FC4 / 2 * l ^ 4 * q4 c s + FC4 * FC6 / 2 * l ^ 6 * q6 c s +
      FC4 * FC6 * FC8 / 2 * l ^ 8 * q8 c s) - (1 + 3 * FC3 * l ^ 2 * q2 c s + 5 * (FC3 * FC5) * l ^ 4 * q4 c s +
        7 * (FC3 * FC5 * FC7) * l ^ 6 * q6 c s)) ^ 2 +
    ((l * s + 2 * FC4 * l ^ 3 * r4 c s + 3 * (FC4 * FC6) * l ^ 5 * r6 c s + 4 * (FC4 * FC6 * FC8) * l ^ 7 * r8 c s) -
      (l * s + FC3 * l ^ 3 * r4 c s + FC3 * FC5 * l ^ 5 * r6 c s + FC3 * FC5 * FC7 * l ^ 7 * r8 c s)) ^ 2 ≤
      ((l ^ 8 / 7 + 1 / 10 ^ 17) * (1 + 3 * FC3 * l ^ 2 * q2 c s + 5 * (FC3 * FC5) * l ^ 4 * q4 c s +
        7 * (FC3 * FC5 * FC7) * l ^ 6 * q6 c s)) ^ 2 := by
  have hs : 0 ≤ s ^ 2 := sq_nonneg s
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  have hs1 : |s| ≤ 1 := abs_le_of_sq_le_sq (by linarith) one_pos.le
  have hc1 : c ^ 2 ≤ 1 := by linarith
  have B : ∀ (n : ℕ), (s ^ 2 + c ^ 2) ^ n = 1 := fun n => by rw [h, one_pow]
  obtain ⟨u, hu⟩ : ∃ u, u = s ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = c ^ 2 := ⟨_, rfl⟩
  have b2 : |q2 c s| ≤ 1 := by unfold q2; rw [abs_le]; constructor <;> linarith
  have b4 : |q4 c s| ≤ 9 := by
    have e : q4 c s = 5 * v ^ 2 - 18 * (v * u) + u ^ 2 := by rw [hu, hv]; unfold q4; ring
    have o := B 2
    rw [← hu, ← hv] at o; rw [← hu] at hs; rw [← hv] at hc
    have p1 := mul_nonneg hc hs
    have p2 := sq_nonneg u
    have p3 := sq_nonneg v
    have o' : u ^ 2 + 2 * (v * u) + v ^ 2 = 1 := by linear_combination o
    rw [e, abs_le]
    constructor <;> linarith
  have b6 : |q6 c s| ≤ 160 := by
    have e : q6 c s = 61 * v ^ 3 - 479 * v ^ 2 * u + 179 * v * u ^ 2 - u ^ 3 := by rw [hu, hv]; unfold q6; ring
    have o := B 3
    rw [← hu, ← hv] at o; rw [← hu] at hs; rw [← hv] at hc
    have p1 : 0 ≤ v ^ 2 * u := by positivity
    have p2 : 0 ≤ v * u ^ 2 := by positivity
    have p3 : 0 ≤ v ^ 3 := by positivity
    have p4 : 0 ≤ u ^ 3 := by positivity
    have o' : u ^ 3 + 3 * (v * u ^ 2) + 3 * (v ^ 2 * u) + v ^ 3 = 1 := by linear_combination o
    rw [e, abs_le]
    constructor <;> linarith
  have b8 : |q8 c s| ≤ 4757 := by
    have e : q8 c s = 1385 * v ^ 4 - 19028 * (v ^ 3 * u) + 18270 * (v ^ 2 * u ^ 2) - 1636 * (v * u ^ 3) + u ^ 4 := by
      rw [hu, hv]; unfold q8; ring
    have o := B 4
    rw [← hu, ← hv] at o; rw [← hu] at hs; rw [← hv] at hc
    have p1 : 0 ≤ v ^ 3 * u := by positivity
    have p2 : 0 ≤ v ^ 2 * u ^ 2 := by positivity
    have p3 : 0 ≤ v * u ^ 3 := by positivity
    have p4 : 0 ≤ v ^ 4 := by positivity
    have p5 : 0 ≤ u ^ 4 := by positivity
    have o' : u ^ 4 + 4 * (v * u ^ 3) + 6 * (v ^ 2 * u ^ 2) + 4 * (v ^ 3 * u) + v ^ 4 = 1 := by linear_combination o
    rw [e, abs_le]
    constructor <;> linarith
  have hu1 : u ≤ 1 := by rw [hu]; linarith
  have hv1 : v ≤ 1 := by rw [hv]; linarith
  have small : ∀ x K : ℝ, |x| ≤ K → |s * x| ≤ K := fun x K hx => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg s]
  have d4 : |r4 c s| ≤ 5 := by
    rw [show r4 c s = s * (5 * c ^ 2 - s ^ 2) by unfold r4; ring]
    exact small _ _ (by rw [abs_le]; constructor <;> linarith)
  have d6 : |r6 c s| ≤ 61 := by
    rw [show r6 c s = s * (61 * v ^ 2 - 58 * (v * u) + u ^ 2) by rw [hu, hv]; unfold r6; ring]
    refine small _ _ ?_
    have o := B 2
    rw [← hu, ← hv] at o; rw [← hu] at hs; rw [← hv] at hc
    have p1 := mul_nonneg hc hs
    have p2 := sq_nonneg u
    have p3 := sq_nonneg v
    have o' : u ^ 2 + 2 * (v * u) + v ^ 2 = 1 := by linear_combination o
    rw [abs_le]
    constructor <;> linarith
  have d8 : |r8 c s| ≤ 1385 := by
    rw [show r8 c s = s * (1385 * v ^ 3 - 3111 * (v ^ 2 * u) + 543 * (v * u ^ 2) - u ^ 3) by rw [hu, hv]; unfold r8; ring]
    refine small _ _ ?_
    have o := B 3
    rw [← hu, ← hv] at o; rw [← hu] at hs; rw [← hv] at hc
    have p1 : 0 ≤ v ^ 2 * u := by positivity
    have p2 : 0 ≤ v * u ^ 2 := by positivity
    have p3 : 0 ≤ v ^ 3 := by positivity
    have p4 : 0 ≤ u ^ 3 := by positivity
    have o' : u ^ 3 + 3 * (v * u ^ 2) + 3 * (v ^ 2 * u) + v ^ 3 = 1 := by linear_combination o
    rw [abs_le]
    constructor <;> linarith
  have L2 : l ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
  have L0 := sq_nonneg l
  have L4 : l ^ 4 ≤ 1 / 16 := by nlinarith
  have L6 : l ^ 6 ≤ 1 / 64 := by nlinarith [mul_nonneg L0 (by positivity : 0 ≤ l ^ 4)]
  have M : ∀ (n : ℕ) (q K : ℝ), |q| ≤ K → |l ^ n * q| ≤ K := by
    intro n q K hq
    rw [abs_mul, abs_pow]
    have : |l| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
    nlinarith [abs_nonneg q, pow_nonneg (abs_nonneg l) n]
  have T : ∀ (n : ℕ) (q K z : ℝ), |q| ≤ K → 0 ≤ l ^ n → l ^ n ≤ z → |l ^ n * q| ≤ z * K := by
    intro n q K z hq h0 h1
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h1 hq (abs_nonneg _) (h0.trans h1)
  obtain ⟨g3, g4, g5, g6, g7, g8⟩ : (FC3 : ℝ) = 0.16666666666666666666 ∧ (FC4 : ℝ) = 0.08333333333333333333 ∧
      (FC5 : ℝ) = 0.05 ∧ (FC6 : ℝ) = 0.03333333333333333333 ∧ (FC7 : ℝ) = 0.02380952380952380952 ∧
      (FC8 : ℝ) = 0.01785714285714285714 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [g3, g4, g5, g6, g7, g8]
  have t2 := abs_le.mp (T 2 _ _ _ b2 L0 L2)
  have t4 := abs_le.mp (T 4 _ _ _ b4 (by positivity) L4)
  have t6 := abs_le.mp (T 6 _ _ _ b6 (by positivity) L6)
  have t8 := abs_le.mp (T 8 _ _ _ b8 (by positivity) le_rfl)
  have w3 := abs_le.mp (M 3 _ _ d4)
  have w5 := abs_le.mp (M 5 _ _ d6)
  have w7 := abs_le.mp (M 7 _ _ d8)
  have L8 : 0 ≤ l ^ 8 := by positivity
  obtain ⟨U, hU⟩ : ∃ U, U = 1 + 3 * 0.16666666666666666666 * l ^ 2 * q2 c s +
    5 * (0.16666666666666666666 * 0.05) * l ^ 4 * q4 c s +
    7 * (0.16666666666666666666 * 0.05 * 0.02380952380952380952) * l ^ 6 * q6 c s := ⟨_, rfl⟩
  rw [← hU]
  have low : 21 / 25 ≤ U := by rw [hU]; norm_num at t2 t4 t6 ⊢; linarith [t2.1, t4.1, t6.1]
  refine ⟨by linarith, ?_⟩
  have e1 : ∀ a b K : ℝ, |a| + |b| ≤ K → a ^ 2 + b ^ 2 ≤ K ^ 2 := by
    intro a b K hK
    have := mul_nonneg (abs_nonneg a) (abs_nonneg b)
    calc a ^ 2 + b ^ 2 = |a| ^ 2 + |b| ^ 2 := by rw [sq_abs, sq_abs]
      _ ≤ (|a| + |b|) ^ 2 := by nlinarith
      _ ≤ K ^ 2 := by gcongr
  refine e1 _ _ _ ?_
  have f1 : |(1 + l ^ 2 / 2 * q2 c s + 0.08333333333333333333 / 2 * l ^ 4 * q4 c s +
      0.08333333333333333333 * 0.03333333333333333333 / 2 * l ^ 6 * q6 c s +
      0.08333333333333333333 * 0.03333333333333333333 * 0.01785714285714285714 / 2 * l ^ 8 * q8 c s) - U| ≤
      0.118 * l ^ 8 + 1 / 10 ^ 18 := by
    rw [hU]
    norm_num at t2 t4 t6 t8 ⊢
    rw [abs_le]
    constructor <;> linarith [t2.1, t2.2, t4.1, t4.2, t6.1, t6.2, t8.1, t8.2]
  have f2 : |(l * s + 2 * 0.08333333333333333333 * l ^ 3 * r4 c s +
      3 * (0.08333333333333333333 * 0.03333333333333333333) * l ^ 5 * r6 c s +
      4 * (0.08333333333333333333 * 0.03333333333333333333 * 0.01785714285714285714) * l ^ 7 * r8 c s) -
      (l * s + 0.16666666666666666666 * l ^ 3 * r4 c s + 0.16666666666666666666 * 0.05 * l ^ 5 * r6 c s +
        0.16666666666666666666 * 0.05 * 0.02380952380952380952 * l ^ 7 * r8 c s)| ≤ 1 / 10 ^ 18 := by
    norm_num at w3 w5 w7 ⊢
    rw [abs_le]
    constructor <;> linarith [w3.1, w3.2, w5.1, w5.2, w7.1, w7.2]
  refine (add_le_add f1 f2).trans ?_
  have : (l ^ 8 / 7 + 1 / 10 ^ 17) * (21 / 25) ≤ (l ^ 8 / 7 + 1 / 10 ^ 17) * U := by gcongr
  refine le_trans ?_ this
  norm_num
  linarith

/-- **The approximate transverse Mercator (`+approx`) is conformal on the sphere up to the first term its series drop**: up
to 28 degrees from the central meridian and at any latitude whose cosine passes `1e-10`, the image of the meridian
direction is the quarter turn of that of the parallel to `lam⁸ / 7 + 1e-17` of its length (`8e-12` at 3 degrees). The sphere: null eccentricities and
a meridian distance equal to the latitude. -/
theorem x2_approx_conformal (o : ApproxTmerc ℝ) (hk : 0 < o.k0) (he : o.es = 0) (hp : o.esp = 0)
    (hm : ∀ p, Meridian.forward o.meridian p = p) (lam phi : ℝ) (hl : |lam| ≤ 1 / 2) (hc : 1.0e-10 < cos phi) :
    ∃ k, 4 / 5 * o.k0 ≤ k ∧ NearConformal (ApproxTmerc.fwd_unit o) (cos phi) 1 lam phi k (lam ^ 8 / 7 + 1 / 10 ^ 17) := by
  have c0 : 0 < cos phi := lt_trans (by norm_num) hc
  obtain ⟨d1, d2, d3, d4⟩ := x2_approx_deriv o.k0 o.ml0 FC3 FC4 FC5 FC6 FC7 FC8 lam phi
  obtain ⟨n1, n2⟩ := x2_approx_cut (sin_sq_add_cos_sq phi) hl
  generalize 1 + 3 * FC3 * lam ^ 2 * q2 (cos phi) (sin phi) + 5 * (FC3 * FC5) * lam ^ 4 * q4 (cos phi) (sin phi) +
    7 * (FC3 * FC5 * FC7) * lam ^ 6 * q6 (cos phi) (sin phi) = U at d1 n1 n2
  generalize lam * sin phi + 2 * FC4 * lam ^ 3 * r4 (cos phi) (sin phi) +
      3 * (FC4 * FC6) * lam ^ 5 * r6 (cos phi) (sin phi) + 4 * (FC4 * FC6 * FC8) * lam ^ 7 * r8 (cos phi) (sin phi) = W
    at d2 n2
  generalize lam * sin phi + FC3 * lam ^ 3 * r4 (cos phi) (sin phi) + FC3 * FC5 * lam ^ 5 * r6 (cos phi) (sin phi) +
    FC3 * FC5 * FC7 * lam ^ 7 * r8 (cos phi) (sin phi) = W' at d3 n2
  generalize 1 + lam ^ 2 / 2 * q2 (cos phi) (sin phi) + FC4 / 2 * lam ^ 4 * q4 (cos phi) (sin phi) +
    FC4 * FC6 / 2 * lam ^ 6 * q6 (cos phi) (sin phi) + FC4 * FC6 * FC8 / 2 * lam ^ 8 * q8 (cos phi) (sin phi) = V at d4 n2
  have hU : 0 < U := by linarith
  have len : 0 < U ^ 2 + W ^ 2 := by positivity
  refine ⟨o.k0 * √(U ^ 2 + W ^ 2), ?_, fun l p => ex o.k0 FC3 FC5 FC7 l p, fun l p => no o.k0 o.ml0 FC4 FC6 FC8 l p, ?_, _, _,
    _, _, d1, d2, d3, d4, by positivity, ?_, ?_⟩
  · have : 4 / 5 ≤ √(U ^ 2 + W ^ 2) := by
      refine n1.trans (Real.le_sqrt_of_sq_le ?_)
      linarith [sq_nonneg W]
    nlinarith
  · have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.1| < 1 :=
      (continuous_fst.abs.tendsto (lam, phi)).eventually (gt_mem_nhds (by linarith))
    have e2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), 1.0e-10 < cos z.2 :=
      ((continuous_cos.comp continuous_snd).tendsto (lam, phi)).eventually (lt_mem_nhds hc)
    filter_upwards [e1, e2] with z z1 z2
    exact x2_approx_formula o he hp hm z.1 z.2
      (by linarith [pi_gt_three]) z2
  · rw [mul_pow, sq_sqrt len.le]
    field_simp
  · rw [mul_pow, mul_pow, sq_sqrt len.le]
    have : (-(o.k0 * W') / 1 + o.k0 * cos phi * W / cos phi) ^ 2 + (o.k0 * V / 1 - o.k0 * cos phi * U / cos phi) ^ 2 =
        o.k0 ^ 2 * ((V - U) ^ 2 + (W - W') ^ 2) := by
      field_simp
      ring
    rw [this]
    calc _ ≤ o.k0 ^ 2 * ((lam ^ 8 / 7 + 1 / 10 ^ 17) * U) ^ 2 := by gcongr
      _ = (lam ^ 8 / 7 + 1 / 10 ^ 17) ^ 2 * (o.k0 ^ 2 * U ^ 2) := by ring
      _ ≤ _ := by gcongr; linarith [sq_nonneg W]

end ProjModel.X2TmercApprox
