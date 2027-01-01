import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.labrd.s01
import ProjModel.Gen.projections.labrd.s02
import ProjModel.Gen.tmerc_approx.s00

/-! # `labrd` and the approximate `tmerc`: two cut series, conformal up to the first term they drop -/

namespace ProjModel.X2Series

open Real LemmasB Filter Topology Gen.projmath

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

/-- The unit lengths of the ellipsoid on a parallel and on a meridian, over the semi-major axis. -/
noncomputable def par (e phi : ℝ) : ℝ := cos phi / √(1 - e ^ 2 * sin phi ^ 2)
noncomputable def mer (e phi : ℝ) : ℝ := (1 - e ^ 2) / √(1 - e ^ 2 * sin phi ^ 2) ^ 3

theorem x2_par_mer {e phi : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |phi| < π / 2) :
    0 < par e phi ∧ 0 < mer e phi ∧ (1 - e ^ 2) / (cos phi * (1 - e ^ 2 * sin phi ^ 2)) = mer e phi / par e phi := by
  obtain ⟨p, q⟩ := denom_pos h0 h1 phi
  have hc := cos_pos' h
  have hw := sqrt_pos.mpr (p.trans_le q)
  have h2 := sq_sqrt (p.trans_le q).le
  unfold par mer
  refine ⟨by positivity, by positivity, ?_⟩
  generalize √(1 - e ^ 2 * sin phi ^ 2) = w at hw h2 ⊢
  rw [← h2]
  field_simp

/-! ## `labrd` -/

theorem x2_artanh_neg (x : ℝ) : artanh (-x) = -artanh x := by
  unfold artanh
  rw [show (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ by rw [inv_div]; ring, sqrt_inv, log_inv]

theorem x2_log_tan {phi : ℝ} (h : |phi| < π / 2) : log (tan (π / 4 + 1 / 2 * phi)) = artanh (sin phi) := by
  have := tan_quarter (φ := -phi) (by rwa [abs_neg])
  rw [show π / 4 + 1 / 2 * phi = π / 4 - -phi / 2 by ring, this, log_exp, sin_neg, x2_artanh_neg, neg_neg]

theorem x2_gd_sin (b : ℝ) : sin (2 * arctan (exp b) - π / 2) = tanh b ∧ cos (2 * arctan (exp b) - π / 2) = 1 / cosh b := by
  have h1 := cos_sq_arctan (exp b)
  have h2 := cos_arctan_pos (exp b)
  have h3 : sin (arctan (exp b)) = exp b * cos (arctan (exp b)) := by
    rw [← tan_mul_cos h2.ne', tan_arctan]
  have hp := exp_pos b
  constructor
  · rw [sin_sub_pi_div_two, cos_two_mul, h1, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
    field_simp
    ring
  · rw [cos_sub_pi_div_two, sin_two_mul, h3, cosh_eq, exp_neg,
      show 2 * (exp b * cos (arctan (exp b))) * cos (arctan (exp b)) = 2 * exp b * cos (arctan (exp b)) ^ 2 by ring, h1]
    field_simp
    ring

/-- The derivatives of Laborde's two series before the azimuth terms: `L = A lam`, `θ` the latitude on the conformal sphere. The first Cauchy-Riemann equation holds
exactly, the second one but for the term in `L⁵`. -/
theorem x2_labrd_series {T : ℝ → ℝ} {k a p0 lam phi q : ℝ} (hT : HasDerivAt T (cos (T phi) * a * q) phi) :
    ∃ U W : ℝ,
      HasDerivAt (fun l => k * l * (a * cos (T phi) + l * l * (a * cos (T phi) * a * a *
        (cos (T phi) * cos (T phi) - sin (T phi) * sin (T phi)) / 6 + l * l * (a * cos (T phi) * a * a * (a * a *
        (5 * (cos (T phi) * cos (T phi)) * (cos (T phi) * cos (T phi)) + sin (T phi) * sin (T phi) *
          (sin (T phi) * sin (T phi) - 18 * (cos (T phi) * cos (T phi)))) / 120))))) U lam ∧
      HasDerivAt (fun l => k * (T phi - p0 + l * l * (1 / 2 * a * (a * cos (T phi)) * sin (T phi) + l * l *
        (1 / 2 * a * (a * cos (T phi)) * sin (T phi) * a * a * (5 * (cos (T phi) * cos (T phi)) -
          sin (T phi) * sin (T phi)) / 12)))) W lam ∧
      HasDerivAt (fun p => k * lam * (a * cos (T p) + lam * lam * (a * cos (T p) * a * a *
        (cos (T p) * cos (T p) - sin (T p) * sin (T p)) / 6 + lam * lam * (a * cos (T p) * a * a * (a * a *
        (5 * (cos (T p) * cos (T p)) * (cos (T p) * cos (T p)) + sin (T p) * sin (T p) *
          (sin (T p) * sin (T p) - 18 * (cos (T p) * cos (T p)))) / 120)))))
        ((-W + -(k * a * cos (T phi) * (sin (T phi) * (a * lam) ^ 5 *
          (61 * cos (T phi) ^ 4 - 58 * sin (T phi) ^ 2 * cos (T phi) ^ 2 + sin (T phi) ^ 4) / 120))) * q) phi ∧
      HasDerivAt (fun p => k * (T p - p0 + lam * lam * (1 / 2 * a * (a * cos (T p)) * sin (T p) + lam * lam *
        (1 / 2 * a * (a * cos (T p)) * sin (T p) * a * a * (5 * (cos (T p) * cos (T p)) -
          sin (T p) * sin (T p)) / 12)))) (U * q) phi ∧
      U = k * a * cos (T phi) * (1 + (a * lam) ^ 2 * (cos (T phi) ^ 2 - sin (T phi) ^ 2) / 2 + (a * lam) ^ 4 *
        (5 * cos (T phi) ^ 4 - 18 * sin (T phi) ^ 2 * cos (T phi) ^ 2 + sin (T phi) ^ 4) / 24) := by
  have hl := hasDerivAt_id lam
  have pol : ∀ c0 c1 c2 c3 c4 c5 : ℝ, HasDerivAt (fun l : ℝ => c0 + c1 * l + c2 * l ^ 2 + c3 * l ^ 3 + c4 * l ^ 4 + c5 * l ^ 5)
      (c1 + 2 * c2 * lam + 3 * c3 * lam ^ 2 + 4 * c4 * lam ^ 3 + 5 * c5 * lam ^ 4) lam := by
    intro c0 c1 c2 c3 c4 c5
    have p : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * lam ^ n) lam := fun n => by
      simpa using hasDerivAt_pow (n + 1) lam
    refine ((((((hasDerivAt_const lam c0).add ((hasDerivAt_id lam).const_mul c1)).add ((p 1).const_mul c2)).add
      ((p 2).const_mul c3)).add ((p 3).const_mul c4)).add ((p 4).const_mul c5)).congr_deriv ?_
    push_cast
    ring
  have hs := hT.sin
  have hc := hT.cos
  have m : ∀ (i j : ℕ), HasDerivAt (fun p => cos (T p) ^ (i + 1) * sin (T p) ^ (j + 1))
      ((cos (T phi) * a * q) * (((j : ℝ) + 1) * cos (T phi) ^ (i + 2) * sin (T phi) ^ j -
        ((i : ℝ) + 1) * cos (T phi) ^ i * sin (T phi) ^ (j + 2))) phi := by
    intro i j
    refine ((hc.fun_pow (i + 1)).mul (hs.fun_pow (j + 1))).congr_deriv ?_
    push_cast
    ring
  have n : ∀ i : ℕ, HasDerivAt (fun p => cos (T p) ^ (i + 1))
      (-((cos (T phi) * a * q) * (((i : ℝ) + 1) * cos (T phi) ^ i * sin (T phi)))) phi := by
    intro i
    refine (hc.fun_pow (i + 1)).congr_deriv ?_
    push_cast
    ring
  refine ⟨_, k * (a ^ 2 * lam * cos (T phi) * sin (T phi) +
    a ^ 4 * lam ^ 3 * cos (T phi) * sin (T phi) * (5 * cos (T phi) ^ 2 - sin (T phi) ^ 2) / 6), ?_, ?_, ?_, ?_, rfl⟩
  · refine ((pol 0 (k * a * cos (T phi)) 0 (k * a ^ 3 * cos (T phi) * (cos (T phi) ^ 2 - sin (T phi) ^ 2) / 6) 0
      (k * a ^ 5 * cos (T phi) * (5 * cos (T phi) ^ 4 - 18 * sin (T phi) ^ 2 * cos (T phi) ^ 2 + sin (T phi) ^ 4) / 120)).congr_of_eventuallyEq
      (Eventually.of_forall fun l => by ring)).congr_deriv (by ring)
  · refine ((pol (k * (T phi - p0)) 0 (k * a ^ 2 * cos (T phi) * sin (T phi) / 2) 0
      (k * a ^ 4 * cos (T phi) * sin (T phi) * (5 * cos (T phi) ^ 2 - sin (T phi) ^ 2) / 24) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun l => by ring)).congr_deriv (by ring)
  · have d := ((((((n 0).const_mul (k * a * lam)).add ((n 2).const_mul (k * a ^ 3 * lam ^ 3 / 6))).sub
      ((m 0 1).const_mul (k * a ^ 3 * lam ^ 3 / 6))).add ((n 4).const_mul (5 * k * a ^ 5 * lam ^ 5 / 120))).sub
      ((m 2 1).const_mul (18 * k * a ^ 5 * lam ^ 5 / 120))).add ((m 0 3).const_mul (k * a ^ 5 * lam ^ 5 / 120))
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply]; ring
    · push_cast; ring
  · have d := (((hT.sub_const p0).const_mul k).add ((m 0 0).const_mul (k * a ^ 2 * lam ^ 2 / 2))).add
      (((m 2 0).const_mul (5 * k * a ^ 4 * lam ^ 4 / 24)).sub ((m 0 2).const_mul (k * a ^ 4 * lam ^ 4 / 24)))
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply]; ring
    · push_cast; ring

open Gen.projections.labrd

/-- Easting and northing before the azimuth terms, at the longitude `l` and the conformal latitude `θ`. -/
noncomputable def lx (k a l θ : ℝ) : ℝ := k * l * (a * cos θ + l * l * (a * cos θ * a * a *
  (cos θ * cos θ - sin θ * sin θ) / 6 + l * l * (a * cos θ * a * a * (a * a *
  (5 * (cos θ * cos θ) * (cos θ * cos θ) + sin θ * sin θ * (sin θ * sin θ - 18 * (cos θ * cos θ))) / 120))))
noncomputable def ly (k a p0 l θ : ℝ) : ℝ := k * (θ - p0 + l * l * (1 / 2 * a * (a * cos θ) * sin θ + l * l *
  (1 / 2 * a * (a * cos θ) * sin θ * a * a * (5 * (cos θ * cos θ) - sin θ * sin θ) / 12)))

/-- What the series drop, against what they keep. -/
theorem x2_labrd_cut {s c L : ℝ} (h : s ^ 2 + c ^ 2 = 1) (hL : |L| ≤ 1 / 2) :
    0 < 1 + L ^ 2 * (c ^ 2 - s ^ 2) / 2 + L ^ 4 * (5 * c ^ 4 - 18 * s ^ 2 * c ^ 2 + s ^ 4) / 24 ∧
    |s * L ^ 5 * (61 * c ^ 4 - 58 * s ^ 2 * c ^ 2 + s ^ 4) / 120| ≤ 3 / 5 * |s| * |L| ^ 5 *
      (1 + L ^ 2 * (c ^ 2 - s ^ 2) / 2 + L ^ 4 * (5 * c ^ 4 - 18 * s ^ 2 * c ^ 2 + s ^ 4) / 24) := by
  have hL2 : L ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg L]
  have hL4 : L ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg L]
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hc0 := sq_nonneg c
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have low : 17 / 20 ≤ 1 + L ^ 2 * (c ^ 2 - s ^ 2) / 2 + L ^ 4 * (5 * c ^ 4 - 18 * s ^ 2 * c ^ 2 + s ^ 4) / 24 := by
    have a : -1 ≤ c ^ 2 - s ^ 2 := by rw [hs2]; linarith
    have b : -4 ≤ 5 * c ^ 4 - 18 * s ^ 2 * c ^ 2 + s ^ 4 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, show c ^ 4 = (c ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg (c ^ 2 - 5 / 12)]
    have a' : -(1 / 4) ≤ L ^ 2 * (c ^ 2 - s ^ 2) := by nlinarith [mul_nonneg (sq_nonneg L) (by linarith : 0 ≤ c ^ 2 - s ^ 2 + 1)]
    have b' : -(1 / 4) ≤ L ^ 4 * (5 * c ^ 4 - 18 * s ^ 2 * c ^ 2 + s ^ 4) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ L ^ 4) (by linarith : 0 ≤ 5 * c ^ 4 - 18 * s ^ 2 * c ^ 2 + s ^ 4 + 4)]
    linarith
  refine ⟨by linarith, ?_⟩
  have b : |61 * c ^ 4 - 58 * s ^ 2 * c ^ 2 + s ^ 4| ≤ 61 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, show c ^ 4 = (c ^ 2) ^ 2 by ring, abs_le]
    constructor <;> nlinarith [sq_nonneg (c ^ 2 - 1 / 4)]
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120), div_le_iff₀ (by norm_num)]
  have n : 0 ≤ |s| * |L| ^ 5 := by positivity
  calc |s| * |L| ^ 5 * |61 * c ^ 4 - 58 * s ^ 2 * c ^ 2 + s ^ 4| ≤ |s| * |L| ^ 5 * 61 := by gcongr
    _ ≤ |s| * |L| ^ 5 * (3 / 5 * (17 / 20) * 120) := by gcongr; norm_num
    _ = 3 / 5 * |s| * |L| ^ 5 * (17 / 20) * 120 := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
/-- **Laborde's projection (Madagascar) is conformal on the ellipsoid up to the first term its series drop**: with `L` the
longitude on the conformal sphere and `θ` the latitude there, the image of the meridian direction is the quarter turn of
that of the parallel to `3/5 |sin θ| |L|⁵` of its length (`4e-7` at 4 degrees from the centre), whatever the azimuth. -/
theorem x2_labrd_conformal (o : Labrd ℝ) (hk : 0 < o.k_rg) (hA : 0 < o.big_a) (h0 : 0 ≤ o.e) (h1 : o.e < 1)
    (hc : o.ca ^ 2 + o.cb ^ 2 ≤ (1 / (6 * o.k_rg ^ 2)) ^ 2) (lam phi b θ : ℝ) (h : |phi| < π / 2)
    (hb : b = o.big_a * iso o.e phi + o.c_shift) (hθ : θ = 2 * (arctan (exp b) - π / 4)) (hL : |o.big_a * lam| ≤ 1 / 2)
    (near : lx o.k_rg o.big_a lam θ ^ 2 + ly o.k_rg o.big_a o.p0s lam θ ^ 2 < 2 * o.k_rg ^ 2) :
    ∃ k, NearConformal (Labrd.forward o) (par o.e phi) (mer o.e phi) lam phi k
      (3 / 5 * |sin θ| * |o.big_a * lam| ^ 5) := by
  obtain ⟨P, M, hPM⟩ := x2_par_mer h0 h1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun p => 2 * (arctan (exp (o.big_a * iso o.e p + o.c_shift)) - π / 4) := ⟨_, rfl⟩
  have e0 : ∀ b, 2 * (arctan (exp b) - π / 4) = 2 * arctan (exp b) - π / 2 := by intro b; ring
  have tT : θ = T phi := by rw [hθ, hT, hb]
  have dT : HasDerivAt T (cos (T phi) * o.big_a * (mer o.e phi / par o.e phi)) phi := by
    have d := ((hasDerivAt_iso h0 h1 h).const_mul o.big_a).add_const o.c_shift
    rw [hPM] at d
    have g := (x2_gd_sin (o.big_a * iso o.e phi + o.c_shift)).2
    rw [hT]
    refine ((d.exp.arctan.sub_const _).const_mul 2).congr_deriv ?_
    simp only
    rw [e0, g, cosh_eq, exp_neg]
    have := exp_pos (o.big_a * iso o.e phi + o.c_shift)
    field_simp
    ring
  have cT : 0 < cos (T phi) := by
    rw [hT]; simp only; rw [e0, (x2_gd_sin _).2]; have := cosh_pos (o.big_a * iso o.e phi + o.c_shift); positivity
  rw [tT] at near ⊢
  obtain ⟨U, W, d1, d2, d3, d4, d5⟩ := x2_labrd_series (k := o.k_rg) (a := o.big_a) (p0 := o.p0s) (lam := lam) dT
  change HasDerivAt (fun l => lx o.k_rg o.big_a l (T phi)) U lam at d1
  change HasDerivAt (fun l => ly o.k_rg o.big_a o.p0s l (T phi)) W lam at d2
  change HasDerivAt (fun p => lx o.k_rg o.big_a lam (T p)) _ phi at d3
  change HasDerivAt (fun p => ly o.k_rg o.big_a o.p0s lam (T p)) _ phi at d4
  obtain ⟨c1, c2⟩ := x2_labrd_cut (sin_sq_add_cos_sq (T phi)) hL
  have ka : 0 < o.k_rg * o.big_a * cos (T phi) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -(o.k_rg * o.big_a * cos (T phi) * (sin (T phi) * (o.big_a * lam) ^ 5 *
          (61 * cos (T phi) ^ 4 - 58 * sin (T phi) ^ 2 * cos (T phi) ^ 2 + sin (T phi) ^ 4) / 120)) := ⟨_, rfl⟩
  rw [← hδ] at d3
  have hU : 0 < U := by rw [d5]; positivity
  have hδU : |δ| ≤ 3 / 5 * |sin (T phi)| * |o.big_a * lam| ^ 5 * U := by
    rw [hδ, abs_neg, abs_mul, abs_of_pos ka, d5]
    calc _ ≤ o.k_rg * o.big_a * cos (T phi) * _ := mul_le_mul_of_nonneg_left c2 ka.le
      _ = _ := by ring
  clear hδ c2 d5
  have turn : ∀ {x y : ℝ → ℝ} {t u w : ℝ}, HasDerivAt x u t → HasDerivAt y w t →
      HasDerivAt (fun r => x r + (o.ca * (3 * x r * (y r * y r) - x r * (x r * x r)) +
        o.cb * (y r * (y r * y r) - 3 * (x r * x r) * y r)))
        ((1 + 3 * o.ca * (y t ^ 2 - x t ^ 2) - 6 * o.cb * x t * y t) * u +
          (6 * o.ca * x t * y t + 3 * o.cb * (y t ^ 2 - x t ^ 2)) * w) t ∧
      HasDerivAt (fun r => y r + (o.ca * (y r * (y r * y r) - 3 * (x r * x r) * y r) -
        o.cb * (3 * x r * (y r * y r) - x r * (x r * x r))))
        ((1 + 3 * o.ca * (y t ^ 2 - x t ^ 2) - 6 * o.cb * x t * y t) * w -
          (6 * o.ca * x t * y t + 3 * o.cb * (y t ^ 2 - x t ^ 2)) * u) t := by
    intro x y t u w hx hy
    have r1 := ((hx.const_mul 3).mul (hy.mul hy)).sub (hx.mul (hx.mul hx))
    have r2 := (hy.mul (hy.mul hy)).sub (((hx.mul hx).const_mul 3).mul hy)
    simp only [Pi.mul_apply, Pi.sub_apply] at r1 r2
    exact ⟨(hx.add ((r1.const_mul o.ca).add (r2.const_mul o.cb))).congr_deriv (by ring),
      (hy.add ((r2.const_mul o.ca).sub (r1.const_mul o.cb))).congr_deriv (by ring)⟩
  obtain ⟨x1, x2⟩ := turn d1 d2
  obtain ⟨x3, x4⟩ := turn d3 d4
  obtain ⟨x, hx⟩ : ∃ x, x = lx o.k_rg o.big_a lam (T phi) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ly o.k_rg o.big_a o.p0s lam (T phi) := ⟨_, rfl⟩
  simp only [← hx, ← hy] at x1 x2 x3 x4 near
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + 3 * o.ca * (y ^ 2 - x ^ 2) - 6 * o.cb * x * y := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 6 * o.ca * x * y + 3 * o.cb * (y ^ 2 - x ^ 2) := ⟨_, rfl⟩
  rw [← hD, ← hE] at x1 x2 x3 x4
  have fold : 0 < D ^ 2 + E ^ 2 := by
    by_contra n
    have n := not_lt.mp n
    have s1 := sq_nonneg D
    have s2 := sq_nonneg E
    have hD0 : D = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have hE0 : E = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have e : (1 - D) ^ 2 + E ^ 2 = 9 * (o.ca ^ 2 + o.cb ^ 2) * (x ^ 2 + y ^ 2) ^ 2 := by rw [hD, hE]; ring
    rw [hD0, hE0] at e
    have hr : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have z : (x ^ 2 + y ^ 2) ^ 2 < (2 * o.k_rg ^ 2) ^ 2 := by gcongr
    have : 9 * (o.ca ^ 2 + o.cb ^ 2) * (x ^ 2 + y ^ 2) ^ 2 ≤ 9 * (1 / (6 * o.k_rg ^ 2)) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 := by gcongr
    have w : 9 * (1 / (6 * o.k_rg ^ 2)) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 < 9 * (1 / (6 * o.k_rg ^ 2)) ^ 2 * (2 * o.k_rg ^ 2) ^ 2 := by
      gcongr
    have v : 9 * (1 / (6 * o.k_rg ^ 2)) ^ 2 * (2 * o.k_rg ^ 2) ^ 2 = 1 := by field_simp; ring
    linarith
  have len : 0 < (D ^ 2 + E ^ 2) * (U ^ 2 + W ^ 2) := by positivity
  refine ⟨√((D ^ 2 + E ^ 2) * (U ^ 2 + W ^ 2)) / par o.e phi, fun l p => (fun x y => x + (o.ca * (3 * x * (y * y) - x * (x * x)) +
      o.cb * (y * (y * y) - 3 * (x * x) * y))) (lx o.k_rg o.big_a l (T p)) (ly o.k_rg o.big_a o.p0s l (T p)),
    fun l p => (fun x y => y + (o.ca * (y * (y * y) - 3 * (x * x) * y) - o.cb * (3 * x * (y * y) - x * (x * x))))
      (lx o.k_rg o.big_a l (T p)) (ly o.k_rg o.big_a o.p0s l (T p)), ?_, _, _, _, _, x1, x2, x3, x4, ?_, ?_, ?_⟩
  · have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 :=
      (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds h)
    filter_upwards [o1] with ⟨l, p⟩ g1
    simp only at g1 ⊢
    have hE := abs_lt.mp (e_sin_lt h0 h1 p)
    have iso_eq : o.big_a * log (tan (π / 4 + 1 / 2 * p)) - 1 / 2 * o.e * o.big_a *
        log ((1 + o.e * sin p) / (1 - o.e * sin p)) = o.big_a * iso o.e p := by
      rw [x2_log_tan g1]
      unfold iso shift
      rw [artanh_eq_half_log ⟨hE.1.le, hE.2.le⟩]
      ring
    have tp : 2 * (arctan (exp (o.big_a * iso o.e p + o.c_shift)) - π / 4) = T p := by rw [hT]
    unfold Labrd.forward
    num_goal
    have lits : (5.0 : ℝ) = 5 ∧ (12.0 : ℝ) = 12 ∧ (6.0 : ℝ) = 6 ∧ (18.0 : ℝ) = 18 ∧ (120.0 : ℝ) = 120 ∧ (3.0 : ℝ) = 3 := by
      norm_num
    rw [iso_eq, tp]
    simp only [lits.1, lits.2.1, lits.2.2.1, lits.2.2.2.1, lits.2.2.2.2.1, lits.2.2.2.2.2]
    rfl
  · positivity
  · rw [div_pow √_, sq_sqrt len.le, div_pow, div_pow, ← add_div]
    congr 1
    ring
  · have e1 : ((D * ((-W + δ) * (mer o.e phi / par o.e phi)) + E * (U * (mer o.e phi / par o.e phi))) / mer o.e phi +
        (D * W - E * U) / par o.e phi) ^ 2 + ((D * (U * (mer o.e phi / par o.e phi)) - E * ((-W + δ) *
          (mer o.e phi / par o.e phi))) / mer o.e phi - (D * U + E * W) / par o.e phi) ^ 2 =
        (D ^ 2 + E ^ 2) * δ ^ 2 / par o.e phi ^ 2 := by
      field_simp
      ring
    rw [e1, mul_pow, div_pow √_, sq_sqrt len.le, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have : δ ^ 2 ≤ (3 / 5 * |sin (T phi)| * |o.big_a * lam| ^ 5) ^ 2 * U ^ 2 := by
      rw [← mul_pow, ← sq_abs δ]; gcongr
    calc (D ^ 2 + E ^ 2) * δ ^ 2 ≤ (D ^ 2 + E ^ 2) * ((3 / 5 * |sin (T phi)| * |o.big_a * lam| ^ 5) ^ 2 * U ^ 2) := by gcongr
      _ ≤ (D ^ 2 + E ^ 2) * ((3 / 5 * |sin (T phi)| * |o.big_a * lam| ^ 5) ^ 2 * (U ^ 2 + W ^ 2)) := by
        gcongr; linarith [sq_nonneg W]
      _ = _ := by ring

end ProjModel.X2Series
