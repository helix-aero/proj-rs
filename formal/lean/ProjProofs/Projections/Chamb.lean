import ProjProofs.LemmasB
import ProjModel.Gen.projections.chamb.s01

/-! # `chamb`: Chamberlin's trimetric projection -/

namespace ProjModel.Gen.projections.chamb

open Real LemmasB

theorem one_lt_tol : (1 : ℝ) < ONE_TOL := by show (1 : ℝ) < 1.00000000000001; norm_num

/-- `aacos` answers inside `[-1, 1]` and a rounding beyond, never further; the answer is the arccosine. -/
theorem aacos_spec (v r : ℝ) (ok : aacos v = .ok r) : |v| ≤ ONE_TOL ∧ r = arccos v := by
  unfold aacos at ok
  num_at ok
  by_cases h : 1 ≤ |v|
  · rw [ite_eq_left h] at ok
    by_cases hv : ONE_TOL < |v|
    · rw [ite_eq_left hv] at ok
      cases ok
    · rw [ite_eq_right hv] at ok
      refine ⟨not_lt.mp hv, ?_⟩
      by_cases h0 : v < 0
      · rw [abs_of_neg h0] at h
        simp only [ite_eq_left h0, Except.ok.injEq] at ok
        rw [← ok, arccos_of_le_neg_one (by linarith)]
      · rw [abs_of_nonneg (not_lt.mp h0)] at h
        simp only [ite_eq_right h0, Except.ok.injEq] at ok
        rw [← ok, arccos_of_one_le h]
  · rw [ite_eq_right h] at ok
    simp only [Except.ok.injEq] at ok
    exact ⟨(not_le.mp h).le.trans one_lt_tol.le, ok.symm⟩

theorem aacos_inside {v : ℝ} (h : |v| ≤ 1) : aacos v = .ok (arccos v) := by
  unfold aacos
  num_goal
  by_cases h1 : 1 ≤ |v|
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (h.trans one_lt_tol.le))]
    by_cases h0 : v < 0
    · rw [abs_of_neg h0] at h1
      rw [ite_eq_left h0, arccos_of_le_neg_one (by linarith)]
    · rw [abs_of_nonneg (not_lt.mp h0)] at h1
      rw [ite_eq_right h0, arccos_of_one_le h1]
  · rw [ite_eq_right h1]

/-- `lc` is the law of cosines: in a triangle of sides `a`, `b` and angle `t` between them, it gives `t` back from the
third side. -/
theorem lc_law {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ t) (h1 : t ≤ π) :
    lc b c √(b ^ 2 + c ^ 2 - 2 * b * c * cos t) = .ok t := by
  have hp : 0 ≤ b ^ 2 + c ^ 2 - 2 * b * c * cos t := by
    have := mul_le_mul_of_nonneg_left (cos_le_one t) (by positivity : 0 ≤ 2 * b * c)
    nlinarith [sq_nonneg (b - c)]
  unfold lc
  num_goal
  rw [mul_self_sqrt hp, show 1 / 2 * (b * b + c * c - (b ^ 2 + c ^ 2 - 2 * b * c * cos t)) / (b * c) = cos t by
    field_simp; ring, aacos_inside (abs_cos_le_one t), arccos_cos h0 h1]

theorem aasin_inside {v : ℝ} (h : |v| ≤ 1) : aasin v = .ok (arcsin v) := by
  unfold aasin
  num_goal
  by_cases h1 : 1 ≤ |v|
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (h.trans one_lt_tol.le))]
    by_cases h0 : v < 0
    · rw [abs_of_neg h0] at h1
      rw [ite_eq_left h0, arcsin_of_le_neg_one (by linarith)]
    · rw [abs_of_nonneg (not_lt.mp h0)] at h1
      rw [ite_eq_right h0, arcsin_of_one_le h1]
  · rw [ite_eq_right h1]

/-- `vect` measures the great circle: past one radian the distance is the arc whose cosine is the product of the two unit
vectors, and closer the haversine formula gives the same arc. -/
theorem vect_distance {p1 p2 l d a : ℝ} (ok : vect (p2 - p1) (cos p1) (sin p1) (cos p2) (sin p2) l = .ok (d, a))
    (hd : TOL < d) : cos d = sin p1 * sin p2 + cos p1 * cos p2 * cos l := by
  have hv : |sin p1 * sin p2 + cos p1 * cos p2 * cos l| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    have h1 := sin_sq_add_cos_sq p1
    have h2 := sin_sq_add_cos_sq p2
    have h3 : cos l ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq l, sq_nonneg (sin l)]
    nlinarith [sq_nonneg (sin p1 * (cos p2 * cos l) - cos p1 * sin p2), mul_nonneg (sq_nonneg (cos p2)) (sub_nonneg.mpr h3)]
  have ht : (0 : ℝ) < TOL := by show (0 : ℝ) < 1.0e-9; norm_num
  unfold vect at ok
  num_at ok
  set v := sin p1 * sin p2 + cos p1 * cos p2 * cos l with hvd
  have hb := abs_le.mp hv
  by_cases hf : 1 < |p2 - p1| ∨ 1 < |l|
  · simp only [ite_eq_left hf, aacos_inside hv] at ok
    split at ok
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      rw [← ok.1, cos_arccos hb.1 hb.2]
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      rw [← ok.1] at hd
      exact absurd hd (not_lt.mpr ht.le)
  · have hh : sin (1 / 2 * (p2 - p1)) * sin (1 / 2 * (p2 - p1)) + cos p1 * cos p2 * sin (1 / 2 * l) * sin (1 / 2 * l) =
        (1 - v) / 2 := by
      have e1 := cos_two_mul (1 / 2 * (p2 - p1))
      have e2 := cos_two_mul (1 / 2 * l)
      have e3 := sin_sq_add_cos_sq (1 / 2 * (p2 - p1))
      have e4 := sin_sq_add_cos_sq (1 / 2 * l)
      rw [show 2 * (1 / 2 * (p2 - p1)) = p2 - p1 by ring, cos_sub] at e1
      rw [show 2 * (1 / 2 * l) = l by ring] at e2
      rw [hvd]
      linear_combination e3 + e1 / 2 + cos p1 * cos p2 * (e4 + e2 / 2)
    have h0 : 0 ≤ (1 - v) / 2 := by linarith
    have hs : √((1 - v) / 2) ≤ 1 := sqrt_le_one.mpr (by linarith)
    simp only [ite_eq_right hf, hh, aasin_inside (by rw [abs_of_nonneg (sqrt_nonneg _)]; exact hs)] at ok
    split at ok
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      rw [← ok.1, cos_two_mul, cos_sq', sin_arcsin (by linarith [sqrt_nonneg ((1 - v) / 2)]) hs, sq_sqrt h0]
      ring
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      rw [← ok.1] at hd
      exact absurd hd (not_lt.mpr ht.le)

/-- A station is drawn at its own place, exactly: the first station at distance zero decides. -/
theorem Chamb.station_exact (self : Chamb ℝ) (a b c : Station ℝ) (hs : self.station = #[a, b, c])
    (h1 : a.cosphi = cos a.phi) (h2 : a.sinphi = sin a.phi) : Chamb.forward self a.lam a.phi = .ok (a.x, a.y) := by
  have hv : vect (a.phi - a.phi) a.cosphi a.sinphi (cos a.phi) (sin a.phi) (a.lam - a.lam) = .ok (0, 0) := by
    have h0 : aasin (0 : ℝ) = .ok 0 := by rw [aasin_inside (by simp), arcsin_zero]
    have ht : ¬ (TOL : ℝ) < 0 := not_lt.mpr (by show (0 : ℝ) ≤ 1.0e-9; norm_num)
    unfold vect
    num_goal
    simp [h0, ht]
  unfold Chamb.forward
  num_goal
  rw [hs]
  simp only [← Array.forIn_toList]
  have hl : (Array.mapIdx (fun k x => ((k : Int), x)) #[a, b, c]).toList = [(0, a), (1, b), (2, c)] := by simp
  rw [hl, List.forIn_cons]
  simp only [hv, bind, Except.bind, pure, Except.pure, ite_true]

end ProjModel.Gen.projections.chamb
