import ProjProofs.Projections.Z6GeodInverseD

/-! # `geodesic`: the inverse problem, then the direct one, between two places off one meridian -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

noncomputable section

/-- The sine and the cosine of the reduced latitude of the place farther from the equator, put in the south. -/
def farS (g : Geodesic ℝ) (lat1 lat2 : ℝ) : ℝ := south lat1 lat2 * sinReduced g.f1 (far lat1 lat2)
def farC (g : Geodesic ℝ) (lat1 lat2 : ℝ) : ℝ := cosReduced g.f1 (far lat1 lat2)
/-- The same for the other place, in the frame where the first is in the south. -/
def nearS (g : Geodesic ℝ) (lat1 lat2 : ℝ) : ℝ := south lat1 lat2 * sinReduced g.f1 (near lat1 lat2)
def nearC (g : Geodesic ℝ) (lat1 lat2 : ℝ) : ℝ := cosReduced g.f1 (near lat1 lat2)

/-- The start of the solver between two latitudes whose longitudes differ by `d`, in degrees. -/
def begun (g : Geodesic ℝ) (lat1 lat2 d : ℝ) : Start ℝ × Array ℝ :=
  g.inverse_start (farS g lat1 lat2) (farC g lat1 lat2) √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) (nearS g lat1 lat2) (nearC g lat1 lat2)
    √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2)) (|d| * (π / 180)) (sin (|d| * (π / 180))) (cos (|d| * (π / 180))) #[0, 0, 0, 0, 0, 0, 0]

/-- The start found the answer by itself: the two places are so near that the solver treats the line as an arc of circle. -/
def ShortLine (g : Geodesic ℝ) (lat1 lat2 d : ℝ) : Prop := 0 ≤ (begun g lat1 lat2 d).1.sig12

/-- The rounds of the solver. -/
def solved (g : Geodesic ℝ) (lat1 lat2 d : ℝ) : Rounds :=
  rounds g (farS g lat1 lat2) (farC g lat1 lat2) √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) (nearS g lat1 lat2) (nearC g lat1 lat2)
    √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2)) (sin (|d| * (π / 180))) (cos (|d| * (π / 180))) (begun g lat1 lat2 d).1.salp1
    (begun g lat1 lat2 d).1.calp1 (begun g lat1 lat2 d).2

/-- The solver gave up on the residual: its bracket of azimuths is narrower than `2^-52`, or it made 83 rounds. -/
def GaveUp (g : Geodesic ℝ) (lat1 lat2 d : ℝ) : Prop := (solved g lat1 lat2 d).tripb = true ∨ (solved g lat1 lat2 d).numit = 83

/-- The longitude in radians that the answer of `inverse` misses: one evaluation of `lambda12` at the azimuth answered at the place farther from the
equator, which gives the longitude reached minus the longitude asked. -/
def missed (g : Geodesic ℝ) (lat1 lon1 lat2 lon2 : ℝ) : ℝ :=
  let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
  let d := (ang_diff lon1 lon2).1
  (g.lambda12 (farS g lat1 lat2) (farC g lat1 lat2) 1 (nearS g lat1 lat2) (nearC g lat1 lat2) 1
    (if |lat1| < |lat2| then |sol.salp2| else |sol.salp1|) (if |lat1| < |lat2| then -(sol.calp2 * south lat1 lat2) else sol.calp1 * south lat1 lat2)
    (sin (|d| * (π / 180))) (cos (|d| * (π / 180))) Slope.Skip #[0, 0, 0, 0, 0, 0, 0]).1.lam12

end

theorem z6_south_sign (lat1 lat2 : ℝ) : (south lat1 lat2 = 1 ∨ south lat1 lat2 = -1) ∧ far lat1 lat2 * south lat1 lat2 = -|far lat1 lat2| ∧
    |near lat1 lat2| ≤ |far lat1 lat2| := by
  unfold south
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  · unfold near far
    split_ifs with h
    · exact h.le
    · exact not_lt.mp h

theorem z6_reduced_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) (g x : ℝ) : sinReduced g (x * σ) = σ * sinReduced g x ∧ cosReduced g (x * σ) = cosReduced g x :=
    by
  rcases h with rfl | rfl
  · simp
  · unfold sinReduced cosReduced
    rw [show x * -1 * (π / 180) = -(x * (π / 180)) by ring, sin_neg, cos_neg, mul_neg, neg_sq]
    exact ⟨by ring, rfl⟩

theorem z6_reduced_norm (g : Geodesic ℝ) (x : ℝ) : norm2 (sin (x * (π / 180)) * g.f1) (cos (x * (π / 180))) =
    (sinReduced g.f1 x, cosReduced g.f1 x) := by
  simp only [norm2, id_run, id_pure, num_hypot, num_div, sinReduced, cosReduced]
  rw [show (sin (x * (π / 180)) * g.f1) ^ 2 + cos (x * (π / 180)) ^ 2 = cos (x * (π / 180)) ^ 2 + (g.f1 * sin (x * (π / 180))) ^ 2 by
      ring, mul_comm (sin _) g.f1]

theorem z6_reduced_order {g x y : ℝ} (g0 : 0 < g) (hy : |y| ≤ 90) (h : |x| ≤ |y|) (cx : 0 < cosReduced g x) (cy : 0 < cosReduced g y) :
    |sinReduced g x| ≤ |sinReduced g y| := by
  have dg : (0 : ℝ) < π / 180 := by positivity
  have s (z : ℝ) : sin (z * (π / 180)) ^ 2 = sin (|z| * (π / 180)) ^ 2 := by
    rcases abs_choice z with w | w <;> rw [w]
    rw [neg_mul, sin_neg, neg_sq]
  have o : sin (|x| * (π / 180)) ≤ sin (|y| * (π / 180)) :=
    sin_le_sin_of_le_of_le_pi_div_two (by have := abs_nonneg x; have := mul_nonneg this dg.le; linarith [pi_pos]) (by nlinarith)
        (mul_le_mul_of_nonneg_right h dg.le)
  have o0 : 0 ≤ sin (|x| * (π / 180)) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) dg.le) (by nlinarith [pi_pos])
  have sq1 : sin (x * (π / 180)) ^ 2 ≤ sin (y * (π / 180)) ^ 2 := by rw [s x, s y]; gcongr
  have D (z : ℝ) (c : 0 < cosReduced g z) : 0 < cos (z * (π / 180)) ^ 2 + (g * sin (z * (π / 180))) ^ 2 := by
    by_contra q
    have : cos (z * (π / 180)) ^ 2 + (g * sin (z * (π / 180))) ^ 2 = 0 := le_antisymm (not_lt.mp q) (by positivity)
    unfold cosReduced at c
    rw [this, sqrt_zero, div_zero] at c
    exact lt_irrefl _ c
  have e (z : ℝ) (c : 0 < cosReduced g z) : sinReduced g z ^ 2 = g ^ 2 * sin (z * (π / 180)) ^ 2 / (1 - (1 - g ^ 2) * sin (z * (π / 180)) ^ 2) := by
    unfold sinReduced
    rw [div_pow, sq_sqrt (D z c).le, mul_pow]
    congr 1
    linear_combination sin_sq_add_cos_sq (z * (π / 180))
  have D' (z : ℝ) (c : 0 < cosReduced g z) : 0 < 1 - (1 - g ^ 2) * sin (z * (π / 180)) ^ 2 := by
    have := D z c
    have t := sin_sq_add_cos_sq (z * (π / 180))
    rw [mul_pow] at this
    nlinarith
  refine sq_le_sq.mp ?_
  rw [e x cx, e y cy, div_le_div_iff₀ (D' x cx) (D' y cy)]
  nlinarith [mul_le_mul_of_nonneg_left sq1 (sq_nonneg g)]

theorem Link.unit {f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L : ℝ} (h : Link f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L) (u1 : cb1 ^ 2 + sb1 ^ 2 = 1)
    (c1 : 0 < cb1) :
    sa1 ^ 2 + ca1 ^ 2 = 1 := by
  obtain ⟨sa, ca, t1, t2, -, -, one, e1, -, e3, -, e5, -, -, -⟩ := h
  have : cb1 ^ 2 * (sa1 ^ 2 + ca1 ^ 2) = cb1 ^ 2 * 1 := by
    have q : cb1 ^ 2 = 1 - (ca * sin t1) ^ 2 := by rw [← e3]; linarith
    rw [show cb1 ^ 2 * (sa1 ^ 2 + ca1 ^ 2) = (sa1 * cb1) ^ 2 + (cb1 * ca1) ^ 2 by ring, ← e1, e5, mul_one, q, ← one]
    linear_combination ca ^ 2 * sin_sq_add_cos_sq t1
  exact mul_left_cancel₀ (pow_pos c1 2).ne' this

theorem Link.signs {f sb1 cb1 sa1 ca1 sb2 cb2 sa2 ca2 s L σ w : ℝ} (h : Link f (σ * sb1) cb1 sa1 ca1 (σ * sb2) cb2 sa2 ca2 s L)
    (hσ : σ = 1 ∨ σ = -1) (hw : w = 1 ∨ w = -1) : Link f sb1 cb1 (sa1 * w) (ca1 * σ) sb2 cb2 (sa2 * w) (ca2 * σ) s (L * w) := by
  have k : Link f sb1 cb1 sa1 (ca1 * σ) sb2 cb2 sa2 (ca2 * σ) s L := by
    rcases hσ with rfl | rfl
    · simpa using h
    · simpa using h.south
  rcases hw with rfl | rfl
  · simpa using k
  · simpa using k.west

/-- The frame of the solver: the farther place in the south, or on the equator, both off the poles. -/
theorem z6_frame (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (hf : |f| ≤ 1 / 100) (lat1 lat2 : ℝ)
    (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2)
    :
    farS g lat1 lat2 = south lat1 lat2 * sinReduced (1 - f) (far lat1 lat2) ∧ farC g lat1 lat2 = cosReduced (1 - f) (far lat1 lat2) ∧
      nearS g lat1 lat2 = south lat1 lat2 * sinReduced (1 - f) (near lat1 lat2) ∧ nearC g lat1 lat2 = cosReduced (1 - f) (near lat1 lat2) ∧
      farS g lat1 lat2 ≤ 0 ∧ 0 < farC g lat1 lat2 ∧ 0 < nearC g lat1 lat2 ∧ farC g lat1 lat2 ^ 2 + farS g lat1 lat2 ^ 2 = 1 ∧
      nearC g lat1 lat2 ^ 2 + nearS g lat1 lat2 ^ 2 = 1 ∧ |nearS g lat1 lat2| ≤ -farS g lat1 lat2 ∧ far lat1 lat2 * south lat1 lat2 ≠ -90 ∧
      norm2 (sin (far lat1 lat2 * south lat1 lat2 * (π / 180)) * g.f1) (cos (far lat1 lat2 * south lat1 lat2 * (π / 180))) =
          (farS g lat1 lat2, farC g lat1 lat2) ∧
      norm2 (sin (near lat1 lat2 * south lat1 lat2 * (π / 180)) * g.f1) (cos (near lat1 lat2 * south lat1 lat2 * (π / 180))) =
        (nearS g lat1 lat2, nearC g lat1 lat2) ∧ max (tiny : ℝ) (farC g lat1 lat2) = farC g lat1 lat2 ∧ max (tiny : ℝ) (nearC g lat1 lat2) =
            nearC g lat1 lat2 ∧
      (nearC g lat1 lat2 = farC g lat1 lat2 → (if nearS g lat1 lat2 < 0 then -|farS g lat1 lat2| else |farS g lat1 lat2|) = nearS g lat1 lat2) ∧
      (|nearS g lat1 lat2| = -farS g lat1 lat2 → farC g lat1 lat2 = nearC g lat1 lat2) ∧
      (¬ (lat1 = 0 ∧ lat2 = 0) → farS g lat1 lat2 < 0) := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have dg : (0 : ℝ) < π / 180 := by positivity
  obtain ⟨σs, fn, nf⟩ := z6_south_sign lat1 lat2
  have hff : far lat1 lat2 = lat1 ∨ far lat1 lat2 = lat2 := by unfold far; split_ifs <;> simp
  have hnn : near lat1 lat2 = lat1 ∨ near lat1 lat2 = lat2 := by unfold near; split_ifs <;> simp
  have F90 : |far lat1 lat2| ≤ 90 := by rcases hff with h | h <;> rw [h] <;> assumption
  have cF : (tiny : ℝ) ≤ cosReduced (1 - f) (far lat1 lat2) := by rcases hff with h | h <;> rw [h] <;> assumption
  have cN : (tiny : ℝ) ≤ cosReduced (1 - f) (near lat1 lat2) := by rcases hnn with h | h <;> rw [h] <;> assumption
  have f0 (hne : ¬ (lat1 = 0 ∧ lat2 = 0)) : far lat1 lat2 ≠ 0 := by
    intro z
    rw [z, abs_zero] at nf
    have nz := abs_eq_zero.mp (le_antisymm nf (abs_nonneg _))
    unfold far at z; unfold near at nz
    split_ifs at z nz
    · exact hne ⟨nz, z⟩
    · exact hne ⟨z, nz⟩
  obtain ⟨rF1, rF2⟩ := z6_reduced_sign σs (1 - f) (far lat1 lat2)
  obtain ⟨rN1, rN2⟩ := z6_reduced_sign σs (1 - f) (near lat1 lat2)
  have ordr := z6_reduced_order g0 F90 nf (lt_of_lt_of_le t0 cN) (lt_of_lt_of_le t0 cF)
  have uF := x3_d_reduced_one (lat := far lat1 lat2) g0.ne'
  have uN := x3_d_reduced_one (lat := near lat1 lat2) g0.ne'
  have hf1 := hg.axes
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = south lat1 lat2 := ⟨_, rfl⟩
  rw [← hσ] at σs fn rF1 rF2 rN1 rN2
  have σa : |σ| = 1 := by rcases σs with h | h <;> rw [h] <;> norm_num
  have σσ : σ ^ 2 = 1 := by rcases σs with h | h <;> rw [h] <;> norm_num
  have cosF : 0 < cos (far lat1 lat2 * (π / 180)) := by
    have : 0 < cosReduced (1 - f) (far lat1 lat2) := lt_of_lt_of_le t0 cF
    unfold cosReduced at this
    by_contra z
    exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp z) (sqrt_nonneg _)))
  have sF : σ * sinReduced (1 - f) (far lat1 lat2) ≤ 0 := by
    rw [← rF1, fn]
    unfold sinReduced
    have p0 := abs_nonneg (far lat1 lat2)
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos g0.le ?_) (sqrt_nonneg _)
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith [pi_pos])
  have sN (hne : ¬ (lat1 = 0 ∧ lat2 = 0)) : σ * sinReduced (1 - f) (far lat1 lat2) < 0 := by
    rw [← rF1, fn]
    unfold sinReduced
    have p1 := abs_pos.mpr (f0 hne)
    have : sin (-|far lat1 lat2| * (π / 180)) < 0 := sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [pi_pos])
    refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg g0 this) (sqrt_pos.mpr ?_)
    have := sq_pos_of_neg (mul_neg_of_pos_of_neg g0 this)
    positivity
  have S1 : farS g lat1 lat2 = σ * sinReduced (1 - f) (far lat1 lat2) := by unfold farS; rw [hf1, hσ]
  have C1 : farC g lat1 lat2 = cosReduced (1 - f) (far lat1 lat2) := by unfold farC; rw [hf1]
  have S2 : nearS g lat1 lat2 = σ * sinReduced (1 - f) (near lat1 lat2) := by unfold nearS; rw [hf1, hσ]
  have C2 : nearC g lat1 lat2 = cosReduced (1 - f) (near lat1 lat2) := by unfold nearC; rw [hf1]
  rw [← S1] at sF sN
  rw [← C1] at cF uF rF2
  rw [← C2] at cN uN rN2
  rw [← S1] at rF1
  rw [← S2] at rN1
  have u1 : farC g lat1 lat2 ^ 2 + farS g lat1 lat2 ^ 2 = 1 := by rw [S1, mul_pow, σσ, one_mul]; exact uF
  have u2 : nearC g lat1 lat2 ^ 2 + nearS g lat1 lat2 ^ 2 = 1 := by rw [S2, mul_pow, σσ, one_mul]; exact uN
  have le : |nearS g lat1 lat2| ≤ -farS g lat1 lat2 := by
    rw [← abs_of_nonpos sF, S1, S2, abs_mul, abs_mul, σa, one_mul, one_mul]; exact ordr
  have p1 := lt_of_lt_of_le t0 cF
  have p2 := lt_of_lt_of_le t0 cN
  have hp : far lat1 lat2 * south lat1 lat2 ≠ -90 := by
    rw [← hσ, fn]
    intro z
    have : |far lat1 lat2| = 90 := by linarith
    rw [← cos_abs, abs_mul, this, abs_of_pos dg, show (90 : ℝ) * (π / 180) = π / 2 by ring, cos_pi_div_two] at cosF
    exact lt_irrefl _ cosF
  rw [← hσ]
  refine ⟨S1, C1, S2, C2, sF, p1, p2, u1, u2, le, by rw [hσ]; exact hp, by rw [z6_reduced_norm, hf1, rF1, rF2], by
      rw [z6_reduced_norm, hf1, rN1, rN2],
    max_eq_right cF, max_eq_right cN, fun c => ?_, fun c => ?_, sN⟩
  · have e : |nearS g lat1 lat2| = |farS g lat1 lat2| := (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [c] at u2; linarith)
    rw [← e]; split_ifs with w
    · rw [abs_of_neg w, neg_neg]
    · rw [abs_of_nonneg (not_lt.mp w)]
  · have b : nearS g lat1 lat2 ^ 2 = farS g lat1 lat2 ^ 2 := by rw [← sq_abs, c]; ring
    exact (pow_left_inj₀ p1.le p2.le two_ne_zero).mp (by linarith)

set_option maxHeartbeats 1000000 in
/-- **What `inverse_solution` answers is an arc of geodesic**, by the series of the program: for two places off the poles, both on the equator only
if the solver does not go along it and does not end due east, whose longitudes differ by `d` degrees, `d` neither 0 nor 180, when the solver does
not take the line for a short one. Its azimuth at the first place, its length and its azimuth at the second place belong to one arc, that goes from
the first latitude exactly to the second, and whose difference of longitude is `d` plus what the answer `missed`. And `missed` is under `8 * 2^-52`
rad, unless the solver gave up. -/
theorem z6_solution_link (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 lat2 lon2 d : ℝ)
    (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2)
    (hne : lat1 = 0 ∧ lat2 = 0 → ¬ (f ≤ 0 ∨ f * 180 ≤ 180 - |d|) ∧ (solved g lat1 lat2 d).calp1 ≠ 0) (hd : (ang_diff lon1 lon2).1 = d)
    (d0 : d ≠ 0) (d1 : |d| < 180) (long : ¬ ShortLine g lat1 lat2 d) :
    let sol := g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ))
    Link f (sinReduced (1 - f) lat1) (cosReduced (1 - f) lat1) sol.salp1 sol.calp1 (sinReduced (1 - f) lat2)
        (cosReduced (1 - f) lat2) sol.salp2 sol.calp2
        (sol.s12 / (a * (1 - f))) ((|d| * (π / 180) + missed g lat1 lon1 lat2 lon2) * (if d < 0 then -1 else 1)) ∧
      0 ≤ sol.s12 ∧ (|missed g lat1 lon1 lat2 lon2| < 8 * 2 ^ (-52 : ℤ) ∨ GaveUp g lat1 lat2 d) ∧
      missed g lat1 lon1 lat2 lon2 = (solved g lat1 lat2 d).lam.lam12 := by
  intro sol
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have dg : (0 : ℝ) < π / 180 := by positivity
  have hs : 0 < sin (|d| * (π / 180)) := sin_pos_of_pos_of_lt_pi (mul_pos (abs_pos.mpr d0) dg) (by nlinarith)
  obtain ⟨S1, C1, S2, C2, sF, p1, p2, u1, u2, le, hp, n1, n2, m1, m2, a1, a2, neg⟩ := z6_frame g a f hg hf lat1 lat2 h1 h2 c1 c2
  obtain ⟨σs, -, -⟩ := z6_south_sign lat1 lat2
  have off : ¬ (farS g lat1 lat2 = 0 ∧ (g.f ≤ 0 ∨ g.f * 180 ≤ 180 - |d|)) := by
    rw [hg.flat]
    rintro ⟨z, y⟩
    exact (hne (by by_contra q; exact (neg q).ne z)).1 y
  obtain ⟨q1, q2, q3⟩ := z6_solution_rounds g lat1 lon1 lat2 lon2 d (farS g lat1 lat2) (farC g lat1 lat2) (nearS g lat1 lat2)
      (nearC g lat1 lat2) _ _ _ _
    h1 h2 hd hs.ne' hp (x3_d_sincosdx_eq _) (x3_d_sincosdx_eq _) n1 n2 m1 m2 off a1 a2 long
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = south lat1 lat2 := ⟨_, rfl⟩
  rw [← hσ] at σs S1 S2
  have σσ : σ ^ 2 = 1 := by rcases σs with h | h <;> rw [h] <;> norm_num
  have east := z6_start_east g (farS g lat1 lat2) (farC g lat1 lat2) √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) (nearS g lat1 lat2)
    (nearC g lat1 lat2) √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2)) (|d| * (π / 180)) (sin (|d| * (π / 180))) (cos (|d| * (π / 180)))
    (c := #[0, 0, 0, 0, 0, 0, 0]) rfl
  change _ = (g.lengths (solved g lat1 lat2 d).lam.eps (solved g lat1 lat2 d).lam.sig12 (solved g lat1 lat2 d).lam.p1 (solved g lat1 lat2 d).lam.p2
    (farC g lat1 lat2, nearC g lat1 lat2) 3 (solved g lat1 lat2 d).ca).1.s12b * g.b at q1
  change _ → _ = (solved g lat1 lat2 d).lam.salp2 * _ ∧ _ = -((solved g lat1 lat2 d).lam.calp2 * _) ∧ _ = (solved g lat1 lat2 d).salp1 * _ ∧
    _ = -((solved g lat1 lat2 d).calp1 * _) at q2
  change _ → _ = (solved g lat1 lat2 d).salp1 * _ ∧ _ = (solved g lat1 lat2 d).calp1 * _ ∧ _ = (solved g lat1 lat2 d).lam.salp2 * _ ∧
    _ = (solved g lat1 lat2 d).lam.calp2 * _ at q3
  change (begun g lat1 lat2 d).2.size = 7 ∧ 0 < (begun g lat1 lat2 d).1.salp1 ∧ (begun g lat1 lat2 d).1.salp1 ^ 2 +
      (begun g lat1 lat2 d).1.calp1 ^ 2 = 1 at east
  have lk := fun (sa ca : ℝ) (sl : Slope) (c : Array ℝ) (nz : farS g lat1 lat2 ≠ 0 ∨ ca ≠ 0) (s0 : 0 < sa) (o : sa ^ 2 + ca ^ 2 = 1)
      (hc : c.size = 7) =>
    z6_lambda_link g a f hg hf (farS g lat1 lat2) (farC g lat1 lat2) (nearS g lat1 lat2) (nearC g lat1 lat2)
      √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2)) sa ca
          (|d| * (π / 180)) sl c hc sF nz p1 p2 u1 u2
      le s0 o
  have fin := z6_rounds_end g (farS g lat1 lat2) (farC g lat1 lat2) √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) (nearS g lat1 lat2)
    (nearC g lat1 lat2) √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2)) (sin (|d| * (π / 180)))
        (cos (|d| * (π / 180))) _ _ east.1 east.2.1 east.2.2
    (fun sa ca sl c s0 o hc => z6_lambda_size g a f hg _ _ _ _ _ _ _ _ _ _ sl hc)
  change 0 < (solved g lat1 lat2 d).salp1 ∧ (solved g lat1 lat2 d).salp1 ^ 2 + (solved g lat1 lat2 d).calp1 ^ 2 = 1 ∧
      (solved g lat1 lat2 d).ca.size = 7 ∧
    (∃ (slope : Slope) (c' : Array ℝ), c'.size = 7 ∧ (solved g lat1 lat2 d).lam = (g.lambda12 (farS g lat1 lat2) (farC g lat1 lat2)
      √(1 + g.ep2 * (farS g lat1 lat2 * farS g lat1 lat2)) (nearS g lat1 lat2)
          (nearC g lat1 lat2) √(1 + g.ep2 * (nearS g lat1 lat2 * nearS g lat1 lat2))
      (solved g lat1 lat2 d).salp1 (solved g lat1 lat2 d).calp1 (sin (|d| * (π / 180))) (cos (|d| * (π / 180))) slope c').1) ∧
    (|(solved g lat1 lat2 d).lam.lam12| < 8 * 2 ^ (-52 : ℤ) ∨ GaveUp g lat1 lat2 d) at fin
  obtain ⟨r1, r2, r3, ⟨sl, c', r4, r5⟩, r6⟩ := fin
  have nz : farS g lat1 lat2 ≠ 0 ∨ (solved g lat1 lat2 d).calp1 ≠ 0 := by
    by_cases q : lat1 = 0 ∧ lat2 = 0
    · exact Or.inr (hne q).2
    · exact Or.inl (neg q).ne
  obtain ⟨-, v1, v2⟩ := lk _ _ sl c' nz r1 r2 r4
  rw [← r5] at v1 v2
  obtain ⟨v3, far0⟩ := v2 (farC g lat1 lat2, nearC g lat1 lat2) _ r3
  have W1 : (if d < 0 then (-1 : ℝ) else 1) = 1 ∨ (if d < 0 then (-1 : ℝ) else 1) = -1 := by split_ifs <;> simp
  have W2 : |if d < 0 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
  have b0 : g.b ≠ 0 := by rw [hg.polar]; exact (mul_pos ha g0).ne'
  have len : sol.s12 / (a * (1 - f)) = (g.lengths (solved g lat1 lat2 d).lam.eps (solved g lat1 lat2 d).lam.sig12 (solved g lat1 lat2 d).lam.p1
      (solved g lat1 lat2 d).lam.p2 (farC g lat1 lat2, nearC g lat1 lat2) 3 (solved g lat1 lat2 d).ca).1.s12b := by
    rw [← hg.polar]; simp only [sol]; rw [q1, mul_div_cancel_right₀ _ b0]
  rw [S1, S2] at v3
  have v4 := v3.signs σs W1
  rw [← len, C1, C2] at v4
  have miss : missed g lat1 lon1 lat2 lon2 = (solved g lat1 lat2 d).lam.lam12 := by
    unfold missed
    simp only [hd]
    rw [v1]
    by_cases c : |lat1| < |lat2|
    · obtain ⟨-, -, z1, z2⟩ := q2 c
      rw [if_pos c, if_pos c, z1, z2, ← hσ, abs_mul, W2, mul_one, abs_of_pos r1]
      rw [show -(-((solved g lat1 lat2 d).calp1 * σ) * σ) = (solved g lat1 lat2 d).calp1 by linear_combination (solved g lat1 lat2 d).calp1 * σσ]
    · obtain ⟨z1, z2, -, -⟩ := q3 c
      rw [if_neg c, if_neg c, z1, z2, ← hσ, abs_mul, W2, mul_one, abs_of_pos r1]
      rw [show (solved g lat1 lat2 d).calp1 * σ * σ = (solved g lat1 lat2 d).calp1 by linear_combination (solved g lat1 lat2 d).calp1 * σσ]
  rw [and_congr_right_iff.mpr fun _ => and_congr_right_iff.mpr fun _ => and_iff_left miss, miss]
  have s0 : 0 ≤ sol.s12 := by
    simp only [sol]; rw [q1]; exact mul_nonneg far0 (by rw [hg.polar]; exact (mul_pos ha g0).le)
  refine ⟨?_, s0, r6⟩
  by_cases c : |lat1| < |lat2|
  · obtain ⟨z1, z2, z3, z4⟩ := q2 c
    simp only [sol] at v4 ⊢
    rw [z1, z2, z3, z4, ← hσ]
    have fe : far lat1 lat2 = lat2 := if_pos c
    have ne : near lat1 lat2 = lat1 := if_pos c
    rw [fe, ne] at v4
    exact v4.back
  · obtain ⟨z1, z2, z3, z4⟩ := q3 c
    simp only [sol] at v4 ⊢
    rw [z1, z2, z3, z4, ← hσ]
    have fe : far lat1 lat2 = lat1 := if_neg c
    have ne : near lat1 lat2 = lat2 := if_neg c
    rw [fe, ne] at v4
    exact v4

/-- **The inverse problem, then the direct one.** On every ellipsoid with `|f| ≤ 1/100`, oblate or prolate, for two places off the poles, both on
the equator only if the solver does not go along it and does not end due east, whose longitudes differ by `d` degrees, `d` neither 0 nor 180, when
the solver does not take the line for a short one: with `(s, az)` the answer of `inverse`, `direct` from the first place answers the second latitude
within `245 |n|^7` rad and, when its cosine is `25000 |n|^7` or more, the second longitude, by whole turns, within `|missed| + 250 |n|^7 / cos` rad
(`n = f / (2 - f)`; `n^7` is `4e-20` on the Earth). `missed` is one evaluation of `lambda12` at the azimuth answered, and is under `8 * 2^-52`, that
is `1.8e-15`, unless the solver gave up. -/
theorem z6_geodesic_there_and_back (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 lat2 lon2 d : ℝ)
    (h1 : |lat1| ≤ 90) (h2 : |lat2| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (c2 : (tiny : ℝ) ≤ cosReduced (1 - f) lat2)
    (hne : lat1 = 0 ∧ lat2 = 0 → ¬ (f ≤ 0 ∨ f * 180 ≤ 180 - |d|) ∧ (solved g lat1 lat2 d).calp1 ≠ 0) (hd : (ang_diff lon1 lon2).1 = d)
    (d0 : d ≠ 0) (d1 : |d| < 180) (long : ¬ ShortLine g lat1 lat2 d)
    (s az la lo : ℝ) (there : g.inverse lat1 lon1 lat2 lon2 = (s, az)) (again : g.direct lat1 lon1 az s = (la, lo)) :
    |(la - lat2) * (π / 180)| ≤ 245 * |f / (2 - f)| ^ 7 ∧
      (25000 * |f / (2 - f)| ^ 7 ≤ cos (lat2 * (π / 180)) → ∃ k : ℤ,
        |(lo - lon2 - 360 * k) * (π / 180)| ≤ |missed g lat1 lon1 lat2 lon2| + 250 * |f / (2 - f)| ^ 7 / cos (lat2 * (π / 180))) ∧
      (|missed g lat1 lon1 lat2 lon2| < 8 * 2 ^ (-52 : ℤ) ∨ GaveUp g lat1 lat2 d) := by
  have g0 : 0 < 1 - f := by linarith [(abs_le.mp hf).2]
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  obtain ⟨lk, -, out, -⟩ := z6_solution_link g a f hg ha hf lat1 lon1 lat2 lon2 d h1 h2 c1 c2 hne hd d0 d1 long
  have u := lk.unit (x3_d_reduced_one g0.ne') (lt_of_lt_of_le t0 c1)
  obtain ⟨sol, hsol⟩ : ∃ sol, sol = g.inverse_solution lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := ℝ)) := ⟨_, rfl⟩
  have e : g.inverse lat1 lon1 lat2 lon2 = (sol.s12, atan2dx sol.salp1 sol.calp1) := by rw [hsol]; rfl
  rw [← hsol] at lk u
  rw [there, Prod.mk.injEq] at e
  have nz : sol.calp1 ≠ 0 ∨ sol.salp1 ≠ 0 := by
    by_contra q
    rw [not_or, not_not, not_not] at q
    rw [q.1, q.2] at u; norm_num at u
  obtain ⟨y1, y2⟩ := x3_d_atan sol.salp1 sol.calp1 nz
  rw [add_comm, u, sqrt_one, div_one, ← e.2] at y1 y2
  rw [← y1, ← y2, ← e.1] at lk
  have key := z6_direct_link g a f hg ha hf lat1 lon1 az lat2 _ _ _ _ h1 c1 h2 (lt_of_lt_of_le t0 c2) lk
  rw [mul_div_cancel₀ _ (mul_pos ha g0).ne', again] at key
  refine ⟨key.1, fun wide => ?_, out⟩
  obtain ⟨k, hk⟩ := key.2 wide
  obtain ⟨-, ⟨j, hj⟩, -⟩ := ang_diff_spec lon1 lon2
  rw [hd] at hj
  have dd : |d| * (if d < 0 then (-1 : ℝ) else 1) = d := by
    split_ifs with w
    · rw [abs_of_neg w]; ring
    · rw [abs_of_nonneg (not_lt.mp w)]; ring
  refine ⟨k - j, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = missed g lat1 lon1 lat2 lon2 := ⟨_, rfl⟩
  rw [← hm] at hk ⊢
  have W2 : |if d < 0 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = if d < 0 then -1 else 1 := ⟨_, rfl⟩
  rw [← hw] at hk dd W2
  have e : (lo - lon2 - 360 * ((k - j : ℤ) : ℝ)) * (π / 180) = m * w +
      (lo * (π / 180) - (lon1 * (π / 180) + (|d| * (π / 180) + m) * w + 2 * π * k)) := by
    push_cast
    linear_combination (π / 180) * dd + (π / 180) * hj
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, W2, mul_one]
  exact add_le_add le_rfl hk

end ProjModel.Z6Geod
