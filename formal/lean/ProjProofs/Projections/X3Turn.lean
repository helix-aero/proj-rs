import ProjProofs.LemmasB
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.ob_tran.s03

/-! # `ob_tran`: the sphere is turned as a solid -/

namespace ProjModel.X3Turn

noncomputable section

open Real LemmasB ProjModel.Gen.projections

abbrev V := ℝ × ℝ × ℝ

/-- The place `(lam, phi)` on the unit sphere. -/
def place (lam phi : ℝ) : V := (cos phi * cos lam, cos phi * sin lam, sin phi)

/-- The cosine of the arc between two places. -/
def dot (u v : V) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def det (u v w : V) : ℝ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) + u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

theorem x3_t_asin {v : ℝ} (h : |v| ≤ 1) : ob_tran.asin_checked v = .ok (arcsin v) := by
  have t : (1 : ℝ) < ob_tran.ONE_TOL := by show (1 : ℝ) < 1.00000000000001; norm_num
  unfold ob_tran.asin_checked
  num_goal
  by_cases h1 : 1 ≤ |v|
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (h.trans t.le))]
    by_cases h0 : v < 0
    · rw [abs_of_neg h0] at h1
      rw [ite_eq_left h0, arcsin_of_le_neg_one (by linarith)]
    · rw [abs_of_nonneg (not_lt.mp h0)] at h1
      rw [ite_eq_right h0, arcsin_of_one_le h1]
  · rw [ite_eq_right h1]

/-- Longitude and latitude taken back from a vector `(u, v, w)` of the sphere, not within `1.5e-50` of a pole. -/
theorem x3_t_back {u v w : ℝ} (one : u ^ 2 + v ^ 2 + w ^ 2 = 1) (off : 1.0e-49 ≤ cos (arcsin w)) :
    cos (arcsin w) * cos (ob_tran.atan2_small v u) = u ∧ cos (arcsin w) * sin (ob_tran.atan2_small v u) = v := by
  have hc : cos (arcsin w) = √(u ^ 2 + v ^ 2) := by rw [cos_arcsin]; congr 1; linarith
  have ha : ob_tran.atan2_small v u = Complex.arg ⟨u, v⟩ := by
    unfold ob_tran.atan2_small
    num_goal
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have s1 : v ^ 2 ≤ (1.0e-50 : ℝ) ^ 2 := sq_le_sq' (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2.le
    have s2 : u ^ 2 ≤ (1.0e-50 : ℝ) ^ 2 := sq_le_sq' (by linarith [(abs_lt.mp h2).1]) (abs_lt.mp h2).2.le
    have s3 : (1.0e-49 : ℝ) ^ 2 ≤ u ^ 2 + v ^ 2 := by
      rw [hc] at off
      rw [← sq_sqrt (by positivity : 0 ≤ u ^ 2 + v ^ 2)]
      exact pow_le_pow_left₀ (by norm_num) off 2
    norm_num at s1 s2 s3
    linarith
  have m1 := Complex.norm_mul_cos_arg ⟨u, v⟩
  have m2 := Complex.norm_mul_sin_arg ⟨u, v⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq] at m1 m2
  rw [ha, hc]
  exact ⟨m1, m2⟩

/-- The sine and the cosine of the latitude of the pole, as `rotate` uses them. -/
def tilt (o : ob_tran.ObTran ℝ) : ℝ × ℝ := if o.transverse = true then (0, 1) else (o.sin_pole, o.cos_pole)

/-- The turn: the old net to the new one (`back = false`), and back. -/
def turn (o : ob_tran.ObTran ℝ) (back : Bool) (p : V) : V :=
  let s := (tilt o).1
  let c := (tilt o).2
  if back = true then
    let u := cos o.lamp * p.1 + sin o.lamp * p.2.1
    (s * u - c * p.2.2, -sin o.lamp * p.1 + cos o.lamp * p.2.1, c * u + s * p.2.2)
  else
    let u := s * p.1 + c * p.2.2
    (cos o.lamp * u - sin o.lamp * p.2.1, sin o.lamp * u + cos o.lamp * p.2.1, s * p.2.2 - c * p.1)

theorem x3_t_tilt (o : ob_tran.ObTran ℝ) (h : o.sin_pole ^ 2 + o.cos_pole ^ 2 = 1) :
    (tilt o).1 ^ 2 + (tilt o).2 ^ 2 = 1 := by
  unfold tilt; split
  · norm_num
  · exact h

theorem x3_t_dot (o : ob_tran.ObTran ℝ) (h : o.sin_pole ^ 2 + o.cos_pole ^ 2 = 1) (back : Bool) (p q : V) :
    dot (turn o back p) (turn o back q) = dot p q := by
  have t := x3_t_tilt o h
  have l := sin_sq_add_cos_sq o.lamp
  unfold turn dot
  generalize (tilt o).1 = s at *
  generalize (tilt o).2 = c at *
  generalize sin o.lamp = sl at *
  generalize cos o.lamp = cl at *
  cases back <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · linear_combination (p.1 * q.1 + p.2.2 * q.2.2) * t +
      ((s * p.1 + c * p.2.2) * (s * q.1 + c * q.2.2) + p.2.1 * q.2.1) * l
  · linear_combination ((cl * p.1 + sl * p.2.1) * (cl * q.1 + sl * q.2.1) + p.2.2 * q.2.2) * t +
      (p.1 * q.1 + p.2.1 * q.2.1) * l

theorem x3_t_det (o : ob_tran.ObTran ℝ) (h : o.sin_pole ^ 2 + o.cos_pole ^ 2 = 1) (back : Bool) (p q r : V) :
    det (turn o back p) (turn o back q) (turn o back r) = det p q r := by
  have t := x3_t_tilt o h
  have l := sin_sq_add_cos_sq o.lamp
  have one : ((tilt o).1 ^ 2 + (tilt o).2 ^ 2) * (sin o.lamp ^ 2 + cos o.lamp ^ 2) = 1 := by rw [t, l, one_mul]
  unfold turn det
  generalize (tilt o).1 = s at *
  generalize (tilt o).2 = c at *
  generalize sin o.lamp = sl at *
  generalize cos o.lamp = cl at *
  cases back <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    linear_combination (p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) - p.2.1 * (q.1 * r.2.2 - q.2.2 * r.1) +
      p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)) * one

theorem x3_t_adjlon (x : ℝ) : cos (Gen.angle.adjlon x) = cos x ∧ sin (Gen.angle.adjlon x) = sin x := by
  obtain ⟨k, hk⟩ := Gen.angle.adjlon_congr x
  have : Gen.angle.adjlon x = x + ((-k : ℤ) : ℝ) * (2 * π) := by rw [hk]; push_cast; ring
  rw [this]
  exact ⟨cos_add_int_mul_two_pi x _, sin_add_int_mul_two_pi x _⟩

/-- `rotate` answers for every place, and what it answers is the place turned, unless this one is within `1e-49` of a pole
of the net it goes to (its longitude there means nothing). -/
theorem x3_ob_tran_turns (o : ob_tran.ObTran ℝ) (h : o.sin_pole ^ 2 + o.cos_pole ^ 2 = 1) (back : Bool) (lam phi : ℝ) :
    ∃ lam' phi', o.rotate lam phi back = .ok (lam', phi') ∧ |phi'| ≤ π / 2 ∧
      sin phi' = (turn o back (place lam phi)).2.2 ∧
      (1.0e-49 ≤ cos phi' → place lam' phi' = turn o back (place lam phi)) := by
  have unit : dot (turn o back (place lam phi)) (turn o back (place lam phi)) = 1 := by
    rw [x3_t_dot o h]; unfold dot place; simp only
    linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi
  have t := x3_t_tilt o h
  cases back
  · skip
    obtain ⟨u, hu⟩ : ∃ u, u = (tilt o).1 * (cos phi * cos lam) + (tilt o).2 * sin phi := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = (tilt o).1 * sin phi - (tilt o).2 * (cos phi * cos lam) := ⟨_, rfl⟩
    have tu : turn o false (place lam phi) = (cos o.lamp * u - sin o.lamp * (cos phi * sin lam),
        sin o.lamp * u + cos o.lamp * (cos phi * sin lam), w) := by
      rw [hu, hw]; unfold turn place; simp only [Bool.false_eq_true, ite_false]
    have one : u ^ 2 + (cos phi * sin lam) ^ 2 + w ^ 2 = 1 := by
      rw [hu, hw]
      linear_combination ((cos phi * cos lam) ^ 2 + sin phi ^ 2) * t + cos phi ^ 2 * sin_sq_add_cos_sq lam +
        sin_sq_add_cos_sq phi
    have wb : |w| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg u, sq_nonneg (cos phi * sin lam)]) zero_le_one
    have wb' := abs_le.mp wb
    refine ⟨Gen.angle.adjlon (ob_tran.atan2_small (cos phi * sin lam) u + o.lamp), arcsin w, ?_,
      abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩, by rw [tu]; exact sin_arcsin wb'.1 wb'.2,
      fun off => ?_⟩
    · unfold ob_tran.ObTran.rotate ob_tran.ObTran.rotate_transverse
      unfold tilt at hu hw
      by_cases ht : o.transverse = true
      · simp only [ht, ite_true] at hu hw
        simp only [ht, Bool.false_eq_true, ite_true, ite_false]
        num_goal
        rw [show -cos phi * cos lam = w by rw [hw]; ring, x3_t_asin wb, show sin phi = u by rw [hu]; ring]
      · simp only [ht, Bool.false_eq_true, ite_false] at hu hw
        simp only [ht, Bool.false_eq_true, ite_false]
        num_goal
        rw [show o.sin_pole * sin phi - o.cos_pole * cos phi * cos lam = w by rw [hw]; ring, x3_t_asin wb,
          show o.sin_pole * cos phi * cos lam + o.cos_pole * sin phi = u by rw [hu]; ring]
    · obtain ⟨b1, b2⟩ := x3_t_back one off
      rw [tu]
      unfold place
      rw [(x3_t_adjlon _).1, (x3_t_adjlon _).2, cos_add, sin_add, sin_arcsin wb'.1 wb'.2]
      simp only [Prod.mk.injEq, and_true]
      constructor
      · linear_combination cos o.lamp * b1 - sin o.lamp * b2
      · linear_combination sin o.lamp * b1 + cos o.lamp * b2
  · skip
    have c1 : cos phi * cos (lam - o.lamp) = cos o.lamp * (cos phi * cos lam) + sin o.lamp * (cos phi * sin lam) := by
      rw [cos_sub]; ring
    have s1 : cos phi * sin (lam - o.lamp) = -sin o.lamp * (cos phi * cos lam) + cos o.lamp * (cos phi * sin lam) := by
      rw [sin_sub]; ring
    obtain ⟨u, hu⟩ : ∃ u, u = (tilt o).1 * (cos phi * cos (lam - o.lamp)) - (tilt o).2 * sin phi := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = (tilt o).2 * (cos phi * cos (lam - o.lamp)) + (tilt o).1 * sin phi := ⟨_, rfl⟩
    have tu : turn o true (place lam phi) = (u, cos phi * sin (lam - o.lamp), w) := by
      rw [hu, hw, c1, s1]; unfold turn place; simp only [ite_true]
    have one : u ^ 2 + (cos phi * sin (lam - o.lamp)) ^ 2 + w ^ 2 = 1 := by
      rw [hu, hw]
      linear_combination ((cos phi * cos (lam - o.lamp)) ^ 2 + sin phi ^ 2) * t +
        cos phi ^ 2 * sin_sq_add_cos_sq (lam - o.lamp) + sin_sq_add_cos_sq phi
    have wb : |w| ≤ 1 :=
      abs_le_of_sq_le_sq (by linarith [sq_nonneg u, sq_nonneg (cos phi * sin (lam - o.lamp))]) zero_le_one
    have wb' := abs_le.mp wb
    refine ⟨ob_tran.atan2_small (cos phi * sin (lam - o.lamp)) u, arcsin w, ?_,
      abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩, by rw [tu]; exact sin_arcsin wb'.1 wb'.2,
      fun off => ?_⟩
    · unfold ob_tran.ObTran.rotate ob_tran.ObTran.rotate_transverse
      unfold tilt at hu hw
      by_cases ht : o.transverse = true
      · simp only [ht, ite_true] at hu hw
        simp only [ht, ite_true]
        num_goal
        rw [show cos phi * cos (lam - o.lamp) = w by rw [hw]; ring, x3_t_asin wb, show -sin phi = u by rw [hu]; ring]
      · simp only [ht, Bool.false_eq_true, ite_false] at hu hw
        simp only [ht, Bool.false_eq_true, ite_false, ite_true]
        num_goal
        rw [show o.sin_pole * sin phi + o.cos_pole * cos phi * cos (lam - o.lamp) = w by rw [hw]; ring, x3_t_asin wb,
          show o.sin_pole * cos phi * cos (lam - o.lamp) - o.cos_pole * sin phi = u by rw [hu]; ring]
    · obtain ⟨b1, b2⟩ := x3_t_back one off
      rw [tu]
      unfold place
      rw [b1, b2, sin_arcsin wb'.1 wb'.2]

/-- The north pole of the old net goes to the latitude of sine `sin_pole` (0 for `transverse`), on the meridian `lamp`: the
place `(o_lon_p, o_lat_p)`. -/
theorem x3_ob_tran_pole (o : ob_tran.ObTran ℝ) (h : o.sin_pole ^ 2 + o.cos_pole ^ 2 = 1) (hc : 1.0e-49 ≤ o.cos_pole)
    (lam : ℝ) : ∃ lam' phi', o.rotate lam (π / 2) false = .ok (lam', phi') ∧
      place lam' phi' = ((tilt o).2 * cos o.lamp, (tilt o).2 * sin o.lamp, (tilt o).1) := by
  obtain ⟨a, b, e, hb, hs, r⟩ := x3_ob_tran_turns o h false lam (π / 2)
  have tu : turn o false (place lam (π / 2)) = ((tilt o).2 * cos o.lamp, (tilt o).2 * sin o.lamp, (tilt o).1) := by
    unfold turn place
    simp only [Bool.false_eq_true, ite_false, cos_pi_div_two, sin_pi_div_two, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  refine ⟨a, b, e, ?_⟩
  rw [tu] at r hs
  refine r ?_
  have t := x3_t_tilt o h
  have c0 : 0 ≤ cos b := cos_nonneg_of_mem_Icc (abs_le.mp hb)
  have t2 : 1.0e-49 ≤ (tilt o).2 := by
    unfold tilt; split
    · norm_num
    · exact hc
  have : cos b = (tilt o).2 := by
    rw [← abs_of_nonneg c0, ← abs_of_nonneg (le_trans (by norm_num) t2 : 0 ≤ (tilt o).2), ← sq_eq_sq_iff_abs_eq_abs]
    simp only at hs
    linear_combination sin_sq_add_cos_sq b - t - (sin b + (tilt o).1) * hs
  rw [this]; exact t2

/-- `ob_tran`, in both directions: the arcs between places are kept, and so is the orientation of any three places, but
for the places that go to within `1e-49` radian of a pole. -/
theorem x3_ob_tran_rigid (o : ob_tran.ObTran ℝ) (h : o.sin_pole ^ 2 + o.cos_pole ^ 2 = 1) (back : Bool)
    (l p l' p' l'' p'' a b a' b' a'' b'' : ℝ) (h1 : o.rotate l p back = .ok (a, b))
    (h2 : o.rotate l' p' back = .ok (a', b')) (h3 : o.rotate l'' p'' back = .ok (a'', b''))
    (o1 : 1.0e-49 ≤ cos b) (o2 : 1.0e-49 ≤ cos b') (o3 : 1.0e-49 ≤ cos b'') :
    dot (place a b) (place a' b') = dot (place l p) (place l' p') ∧
      det (place a b) (place a' b') (place a'' b'') = det (place l p) (place l' p') (place l'' p'') := by
  obtain ⟨_, _, e1, -, -, r1⟩ := x3_ob_tran_turns o h back l p
  obtain ⟨_, _, e2, -, -, r2⟩ := x3_ob_tran_turns o h back l' p'
  obtain ⟨_, _, e3, -, -, r3⟩ := x3_ob_tran_turns o h back l'' p''
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  cases e1; cases e2; cases e3
  rw [r1 o1, r2 o2, r3 o3]
  exact ⟨x3_t_dot o h back _ _, x3_t_det o h back _ _ _⟩

end

end ProjModel.X3Turn
