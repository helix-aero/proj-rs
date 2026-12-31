import ProjProofs.LemmasB
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.tpeqd.s02

/-! # `tpeqd`: true distances from two places, on the true side -/

namespace ProjModel.X3Tpeqd

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-- The arc of great circle between two places of the unit sphere. -/
def arc (lam phi lam' phi' : ℝ) : ℝ := arccos (sin phi * sin phi' + cos phi * cos phi' * cos (lam' - lam))

def unitVector (lam phi : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[cos phi * cos lam, cos phi * sin lam, sin phi]

/-- The volume of the first place, the second and the third, seen as vectors: positive when the third is on the left of
one who goes from the first to the second. -/
def side (l1 p1 l2 p2 lon phi : ℝ) : ℝ :=
  (cos p1 * sin l1 * sin p2 - sin p1 * (cos p2 * sin l2)) * (cos phi * cos lon) +
    (sin p1 * (cos p2 * cos l2) - cos p1 * cos l1 * sin p2) * (cos phi * sin lon) +
    (cos p1 * cos l1 * (cos p2 * sin l2) - cos p1 * sin l1 * (cos p2 * cos l2)) * sin phi

def gap (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

theorem x3_q_angle (lam phi lam' phi' : ℝ) :
    InnerProductGeometry.angle (unitVector lam phi) (unitVector lam' phi') = arc lam phi lam' phi' := by
  have norm : ∀ l p : ℝ, ‖unitVector l p‖ = 1 := by
    intro l p
    rw [EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_three]
    simp only [unitVector, Real.norm_eq_abs, sq_abs]
    show (cos p * cos l) ^ 2 + (cos p * sin l) ^ 2 + sin p ^ 2 = 1
    linear_combination cos p ^ 2 * sin_sq_add_cos_sq l + sin_sq_add_cos_sq p
  unfold InnerProductGeometry.angle arc
  rw [norm, norm, mul_one, div_one, PiLp.inner_apply, Fin.sum_univ_three, cos_sub]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  show cos phi' * cos lam' * (cos phi * cos lam) + cos phi' * sin lam' * (cos phi * sin lam) + sin phi' * sin phi = _
  ring

theorem x3_q_triangle (l p l' p' l'' p'' : ℝ) : arc l p l'' p'' ≤ arc l p l' p' + arc l' p' l'' p'' := by
  rw [← x3_q_angle, ← x3_q_angle, ← x3_q_angle]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem x3_q_symm (l p l' p' : ℝ) : arc l p l' p' = arc l' p' l p := by
  rw [← x3_q_angle, ← x3_q_angle, InnerProductGeometry.angle_comm]

theorem x3_q_product (p1 p2 l : ℝ) : |sin p1 * sin p2 + cos p1 * cos p2 * cos l| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ zero_le_one
  linarith [sphere_sum p1 p2 l, sq_nonneg (cos p2 * sin l), sq_nonneg (cos p1 * sin p2 - sin p1 * cos p2 * cos l)]

theorem x3_q_acos {v : ℝ} (h : |v| ≤ 1) : tpeqd.acos_or v = .ok (arccos v) := by
  have t : (1 : ℝ) < Gen.projmath.ONE_TOL := by show (1 : ℝ) < 1.00000000000001; norm_num
  unfold tpeqd.acos_or Gen.projmath.aacos
  num_goal
  by_cases h1 : 1 ≤ |v|
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (h.trans t.le))]
    by_cases h0 : v < 0
    · rw [abs_of_neg h0] at h1
      rw [ite_eq_left h0, arccos_of_le_neg_one (by linarith)]; rfl
    · rw [abs_of_nonneg (not_lt.mp h0)] at h1
      rw [ite_eq_right h0, arccos_of_one_le h1]; rfl
  · rw [ite_eq_right h1]; rfl

theorem x3_q_turns (a : ℝ) (k : ℤ) : cos (a + k * (2 * π)) = cos a ∧ sin (a + k * (2 * π)) = sin a :=
  ⟨cos_add_int_mul_two_pi a k, sin_add_int_mul_two_pi a k⟩

/-- The constants of a step for the control points `(l1, p1)` and `(l2, p2)`, around the meridian `lam0`. -/
structure TpeqdStored (o : tpeqd.Tpeqd ℝ) (l1 p1 l2 p2 lam0 : ℝ) : Prop where
  trig : o.sp1 = sin p1 ∧ o.cp1 = cos p1 ∧ o.sp2 = sin p2 ∧ o.cp2 = cos p2
  cs : o.cs = cos p1 * sin p2
  sc : o.sc = sin p1 * cos p2
  ccs : o.ccs = cos p1 * cos p2 * sin (l2 - l1)
  apart : 0 < arc l1 p1 l2 p2
  r2z0 : o.r2z0 = 1 / 2 / arc l1 p1 l2 p2
  z02 : o.z02 = arc l1 p1 l2 p2 * arc l1 p1 l2 p2
  first : ∃ k : ℤ, lam0 = l1 + o.dlam2 + k * (2 * π)
  second : ∃ k : ℤ, lam0 = l2 - o.dlam2 + k * (2 * π)

theorem x3_q_forward (o : tpeqd.Tpeqd ℝ) (l1 p1 l2 p2 lam0 : ℝ) (hb : TpeqdStored o l1 p1 l2 p2 lam0) (lon phi : ℝ) :
    ∃ x y : ℝ, o.forward (lon - lam0) phi = .ok (x, y) ∧
      gap (x, y) (-(arc l1 p1 l2 p2 / 2), 0) = arc lon phi l1 p1 ∧
      gap (x, y) (arc l1 p1 l2 p2 / 2, 0) = arc lon phi l2 p2 ∧ 0 ≤ y * side l1 p1 l2 p2 lon phi := by
  obtain ⟨⟨s1, c1, s2, c2⟩, hcs, hsc, hccs, hD, hr, hz, ⟨k1, f1⟩, ⟨k2, f2⟩⟩ := hb
  have a1 : lon - lam0 + o.dlam2 = lon - l1 + ((-k1 : ℤ) : ℝ) * (2 * π) := by rw [f1]; push_cast; ring
  have a2 : lon - lam0 - o.dlam2 = lon - l2 + ((-k2 : ℤ) : ℝ) * (2 * π) := by rw [f2]; push_cast; ring
  have e1 : arc lon phi l1 p1 = arccos (sin p1 * sin phi + cos p1 * cos phi * cos (lon - l1)) := by
    rw [x3_q_symm]; rfl
  have e2 : arc lon phi l2 p2 = arccos (sin p2 * sin phi + cos p2 * cos phi * cos (lon - l2)) := by
    rw [x3_q_symm]; rfl
  have t1 := x3_q_triangle l1 p1 lon phi l2 p2
  have t2 := x3_q_triangle lon phi l1 p1 l2 p2
  have t3 := x3_q_triangle lon phi l2 p2 l1 p1
  rw [x3_q_symm l1 p1 lon phi] at t1
  rw [x3_q_symm l2 p2 l1 p1] at t3
  have n1 : 0 ≤ arc lon phi l1 p1 := arccos_nonneg _
  have n2 : 0 ≤ arc lon phi l2 p2 := arccos_nonneg _
  have hside : o.ccs * sin phi - cos phi * (o.cs * sin (lon - l1) - o.sc * sin (lon - l2)) = side l1 p1 l2 p2 lon phi := by
    rw [hccs, hcs, hsc, sin_sub, sin_sub, sin_sub, side]; ring
  unfold tpeqd.Tpeqd.forward Gen.projmath.asqrt
  num_goal
  rw [a1, a2, (x3_q_turns _ _).1, (x3_q_turns _ _).1, (x3_q_turns _ _).2, (x3_q_turns _ _).2, s1, c1, s2, c2,
    x3_q_acos (x3_q_product p1 phi _), x3_q_acos (x3_q_product p2 phi _), ← e1, ← e2, hside, hr, hz]
  clear a1 a2 e1 e2 hside hr hz hccs hcs hsc
  generalize arc lon phi l1 p1 = d1 at *
  generalize arc lon phi l2 p2 = d2 at *
  generalize arc l1 p1 l2 p2 = D at *
  generalize side l1 p1 l2 p2 lon phi = v
  have hrad : 0 ≤ 4 * (D * D) * (d2 * d2) - (D * D - (d1 * d1 - d2 * d2)) * (D * D - (d1 * d1 - d2 * d2)) := by
    have : 4 * (D * D) * (d2 * d2) - (D * D - (d1 * d1 - d2 * d2)) * (D * D - (d1 * d1 - d2 * d2)) =
        ((d1 + (D - d2)) * (d1 - (D - d2))) * ((D + d2 - d1) * (D + d2 + d1)) := by norm_num; ring
    rw [this]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (D * D) * (d2 * d2) - (D * D - (d1 * d1 - d2 * d2)) * (D * D - (d1 * d1 - d2 * d2)) :=
    ⟨_, rfl⟩
  have hroot : (if R ≤ 0 then (0 : ℝ) else √R) = √R := by
    split
    · rw [sqrt_eq_zero_of_nonpos (by assumption)]
    · rfl
  have hR0 : 0 ≤ R := hR ▸ hrad
  have dist : ∀ y : ℝ, y ^ 2 = (1 / 2 / D) ^ 2 * R →
      gap (1 / 2 / D * (d1 * d1 - d2 * d2), y) (-(D / 2), 0) = d1 ∧
        gap (1 / 2 / D * (d1 * d1 - d2 * d2), y) (D / 2, 0) = d2 := by
    intro y hy
    unfold gap
    simp only [sub_zero]
    rw [hy, hR]
    constructor
    · rw [show _ + _ = d1 ^ 2 by norm_num; field_simp; ring]; exact sqrt_sq n1
    · rw [show _ + _ = d2 ^ 2 by norm_num; field_simp; ring]; exact sqrt_sq n2
  have pos : 0 ≤ 1 / 2 / D * √R := mul_nonneg (by positivity) (sqrt_nonneg R)
  have sq : (1 / 2 / D * √R) ^ 2 = (1 / 2 / D) ^ 2 * R := by rw [mul_pow, sq_sqrt hR0]
  simp only
  rw [← hR, hroot]
  by_cases hv : v < 0
  · rw [ite_eq_left hv]
    obtain ⟨g1, g2⟩ := dist (-(1 / 2 / D * √R)) (by rw [neg_sq, sq])
    exact ⟨_, _, rfl, g1, g2, by nlinarith⟩
  · rw [ite_eq_right hv]
    obtain ⟨g1, g2⟩ := dist (1 / 2 / D * √R) sq
    exact ⟨_, _, rfl, g1, g2, mul_nonneg pos (not_lt.mp hv)⟩

/-- `+proj=tpeqd`, from its parameters: `lat_1`, `lon_1`, `lat_2`, `lon_2` as the readers give them. Every step built
draws every place of the sphere, at its true distances from the two control points, which are drawn at their true
distance from each other, and on the true side of the line that joins them. The longitudes are counted from the
central meridian that the step chooses. -/
theorem x3_tpeqd_two_distances (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (p1 l1 p2 l2 : Option ℝ) (r1 : Gen.engine.Params.radians params "lat_1" = .ok p1)
    (r2 : Gen.engine.Params.radians params "lon_1" = .ok l1) (r3 : Gen.engine.Params.radians params "lat_2" = .ok p2)
    (r4 : Gen.engine.Params.radians params "lon_2" = .ok l2)
    (hb : tpeqd.build "tpeqd" params frame = .ok (some step)) :
    ∃ (o : tpeqd.Tpeqd ℝ) (lam0 : ℝ), step = Gen.engine.classic_step { frame with lam0 := lam0 } o.toKernel ∧
      ∀ lon phi : ℝ, ∃ x y : ℝ, o.forward (lon - lam0) phi = .ok (x, y) ∧
        gap (x, y) (-(arc (l1.getD 0) (p1.getD 0) (l2.getD 0) (p2.getD 0) / 2), 0) =
          arc lon phi (l1.getD 0) (p1.getD 0) ∧
        gap (x, y) (arc (l1.getD 0) (p1.getD 0) (l2.getD 0) (p2.getD 0) / 2, 0) =
          arc lon phi (l2.getD 0) (p2.getD 0) ∧
        0 ≤ y * side (l1.getD 0) (p1.getD 0) (l2.getD 0) (p2.getD 0) lon phi := by
  unfold tpeqd.build at hb
  simp only [r1, r2, r3, r4, ne_eq, not_true_eq_false, ite_false, bind, Except.bind] at hb
  num_at hb
  generalize p1.getD 0 = p1 at *
  generalize p2.getD 0 = p2 at *
  generalize l1.getD 0 = l1 at *
  generalize l2.getD 0 = l2 at *
  split at hb
  · cases hb
  split at hb
  · cases hb
  rename_i hz
  have hz0 := (not_or.mp hz).1
  split at hb
  · cases hb
  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
  obtain ⟨k, hk⟩ := Gen.angle.adjlon_congr (l2 - l1)
  obtain ⟨j, hj⟩ := Gen.angle.adjlon_congr (l1 + 1 / 2 * Gen.angle.adjlon (l2 - l1))
  have back : Gen.angle.adjlon (l2 - l1) = l2 - l1 + ((-k : ℤ) : ℝ) * (2 * π) := by rw [hk]; push_cast; ring
  have hc : cos (Gen.angle.adjlon (l2 - l1)) = cos (l2 - l1) := by rw [back, (x3_q_turns _ _).1]
  have hs : sin (Gen.angle.adjlon (l2 - l1)) = sin (l2 - l1) := by rw [back, (x3_q_turns _ _).2]
  have harc : Complex.arg ⟨sin p1 * sin p2 + cos p1 * cos p2 * cos (l2 - l1), √((cos p2 * sin (l2 - l1)) ^ 2 +
      (cos p1 * sin p2 - sin p1 * cos p2 * cos (l2 - l1)) ^ 2)⟩ = arc l1 p1 l2 p2 := by
    have b := abs_le.mp (x3_q_product p1 p2 (l2 - l1))
    have low : 0 ≤ arc l1 p1 l2 p2 := arccos_nonneg _
    refine arg_of one_pos ?_ ?_ (by linarith [pi_pos]) (arccos_le_pi _)
    · rw [one_mul, arc, cos_arccos b.1 b.2]
    · rw [one_mul, arc, sin_arccos]; congr 1; linear_combination sphere_sum p1 p2 (l2 - l1)
  rw [hc, hs, harc] at hz0
  have far : 0 < arc l1 p1 l2 p2 := lt_of_le_of_ne (arccos_nonneg _) (Ne.symm hz0)
  refine ⟨_, _, hb.symm, x3_q_forward _ l1 p1 l2 p2 _ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, far, ?_, ?_, ⟨-j, ?_⟩,
    ⟨-j - k, ?_⟩⟩⟩
  · simp only [hs]
  · simp only [hc, hs, harc]
  · simp only [hc, hs, harc]
  · simp only [hj]; push_cast; ring
  · simp only [hj]; rw [hk]; push_cast; ring

end

end ProjModel.X3Tpeqd
