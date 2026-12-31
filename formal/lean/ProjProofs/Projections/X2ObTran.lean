import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.ob_tran.s03

/-! # `ob_tran`: the turn of the globe is an isometry, so it keeps the angles, the areas and the scales of the map it feeds -/

namespace ProjModel.X2ObTran

open Real LemmasB Filter Topology Gen.projmath Gen.projections.ob_tran

/-! ## The rotation in the plane of longitudes and isometric latitudes -/

theorem x2_arg {C D : ℝ → ℝ} {c d t : ℝ} (hC : HasDerivAt C c t) (hD : HasDerivAt D d t) (h : 0 < C t ∨ D t ≠ 0) :
    HasDerivAt (fun s => Complex.arg ⟨C s, D s⟩) ((C t * d - D t * c) / (C t ^ 2 + D t ^ 2)) t := by
  have hf : HasDerivAt (fun s => (⟨C s, D s⟩ : ℂ)) (⟨c, d⟩ : ℂ) t := by
    have := hC.ofReal_comp.add (hD.ofReal_comp.mul_const Complex.I)
    have e : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) = (x : ℂ) + y * Complex.I := fun x y => Complex.mk_eq_add_mul_I x y
    simp only [e]
    exact this
  have hl := hf.clog_real (show (⟨C t, D t⟩ : ℂ) ∈ Complex.slitPlane from h)
  have := (Complex.imCLM.hasFDerivAt (x := Complex.log ⟨C t, D t⟩)).comp_hasDerivAt t hl
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s => (Complex.log_im _).symm)).congr_deriv ?_
  show ((⟨c, d⟩ : ℂ) / ⟨C t, D t⟩).im = _
  rw [Complex.div_im, Complex.normSq_mk]
  simp only
  rw [← sq, ← sq]
  ring

theorem x2_rows {p1 p2 p3 q1 q2 q3 m1 m2 m3 : ℝ}
    (e1 : m1 = p2 * q3 - p3 * q2) (e2 : m2 = p3 * q1 - p1 * q3) (e3 : m3 = p1 * q2 - p2 * q1)
    (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0)
    {X Y z : ℝ} (h : X ^ 2 + Y ^ 2 + z ^ 2 = 1) :
    m1 ^ 2 + m2 ^ 2 + m3 ^ 2 = 1 ∧
    (p1 * X + p2 * Y + p3 * z) ^ 2 + (q1 * X + q2 * Y + q3 * z) ^ 2 = 1 - (m1 * X + m2 * Y + m3 * z) ^ 2 := by
  have c1 : p1 ^ 2 + q1 ^ 2 + m1 ^ 2 = 1 := by
    rw [e1]
    linear_combination (p2 ^ 2 + p3 ^ 2) * hq + (1 - q1 ^ 2) * hp - (p2 * q2 + p3 * q3 - p1 * q1) * hpq
  have c2 : p2 ^ 2 + q2 ^ 2 + m2 ^ 2 = 1 := by
    rw [e2]
    linear_combination (p1 ^ 2 + p3 ^ 2) * hq + (1 - q2 ^ 2) * hp - (p1 * q1 + p3 * q3 - p2 * q2) * hpq
  have c3 : p3 ^ 2 + q3 ^ 2 + m3 ^ 2 = 1 := by
    rw [e3]
    linear_combination (p1 ^ 2 + p2 ^ 2) * hq + (1 - q3 ^ 2) * hp - (p1 * q1 + p2 * q2 - p3 * q3) * hpq
  have d1 : p1 * p2 + q1 * q2 + m1 * m2 = 0 := by
    rw [e1, e2]
    linear_combination -(p1 * p2) * hq - q1 * q2 * hp + (p1 * q2 + p2 * q1) * hpq
  have d2 : p1 * p3 + q1 * q3 + m1 * m3 = 0 := by
    rw [e1, e3]
    linear_combination -(p1 * p3) * hq - q1 * q3 * hp + (p1 * q3 + p3 * q1) * hpq
  have d3 : p2 * p3 + q2 * q3 + m2 * m3 = 0 := by
    rw [e2, e3]
    linear_combination -(p2 * p3) * hq - q2 * q3 * hp + (p2 * q3 + p3 * q2) * hpq
  constructor
  · linear_combination c1 + c2 + c3 - hp - hq
  · linear_combination X ^ 2 * c1 + Y ^ 2 * c2 + z ^ 2 * c3 + 2 * X * Y * d1 + 2 * X * z * d2 + 2 * Y * z * d3 + h

/-- A rotation of the sphere, seen by the map (longitude, isometric latitude): both coordinates of the turned point,
`arg(C + i D)` and `artanh S`, satisfy the Cauchy-Riemann equations in the longitude and in the latitude. `Z` and `R`
are the sine and the cosine of the latitude on that sphere, the rows of the rotation are `p`, `q`, `m = p × q`. -/
theorem x2_rotation {Z R : ℝ → ℝ} {lam phi α β p1 p2 p3 q1 q2 q3 m1 m2 m3 : ℝ}
    (hZ : HasDerivAt Z (R phi ^ 2 * β) phi) (hR : HasDerivAt R (-(Z phi * R phi * β)) phi)
    (hu : Z phi ^ 2 + R phi ^ 2 = 1) (e1 : m1 = p2 * q3 - p3 * q2) (e2 : m2 = p3 * q1 - p1 * q3)
    (e3 : m3 = p1 * q2 - p2 * q1) (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1)
    (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (S C D : ℝ → ℝ → ℝ)
    (hS : ∀ l p, S l p = m1 * (R p * cos (l * α)) + m2 * (R p * sin (l * α)) + m3 * Z p)
    (hC : ∀ l p, C l p = p1 * (R p * cos (l * α)) + p2 * (R p * sin (l * α)) + p3 * Z p)
    (hD : ∀ l p, D l p = q1 * (R p * cos (l * α)) + q2 * (R p * sin (l * α)) + q3 * Z p)
    (off : 0 < C lam phi ∨ D lam phi ≠ 0) :
    ∃ G H : ℝ, S lam phi ^ 2 < 1 ∧ C lam phi ^ 2 + D lam phi ^ 2 = 1 - S lam phi ^ 2 ∧
      HasDerivAt (fun l => artanh (S l phi)) (α * G) lam ∧
      HasDerivAt (fun l => Complex.arg ⟨C l phi, D l phi⟩) (α * H) lam ∧
      HasDerivAt (fun p => artanh (S lam p)) (H * β) phi ∧
      HasDerivAt (fun p => Complex.arg ⟨C lam p, D lam p⟩) (-(G * β)) phi ∧
      G ^ 2 + H ^ 2 = R phi ^ 2 / (1 - S lam phi ^ 2) := by
  have hl : HasDerivAt (fun l : ℝ => l * α) α lam := by simpa using (hasDerivAt_id lam).mul_const α
  have dl : ∀ (F : ℝ → ℝ → ℝ) (a b c : ℝ),
      (∀ l p, F l p = a * (R p * cos (l * α)) + b * (R p * sin (l * α)) + c * Z p) →
      HasDerivAt (fun l => F l phi) (α * (b * (R phi * cos (lam * α)) - a * (R phi * sin (lam * α)))) lam := by
    intro F a b c hF
    simp only [hF]
    exact ((((hl.cos.const_mul (R phi)).const_mul a).add ((hl.sin.const_mul (R phi)).const_mul b)).add_const _).congr_deriv
      (by ring)
  have dp : ∀ (F : ℝ → ℝ → ℝ) (a b c : ℝ),
      (∀ l p, F l p = a * (R p * cos (l * α)) + b * (R p * sin (l * α)) + c * Z p) →
      HasDerivAt (fun p => F lam p)
        ((c * R phi ^ 2 - Z phi * (a * (R phi * cos (lam * α)) + b * (R phi * sin (lam * α)))) * β) phi := by
    intro F a b c hF
    simp only [hF]
    exact ((((hR.mul_const (cos (lam * α))).const_mul a).add ((hR.mul_const (sin (lam * α))).const_mul b)).add
      (hZ.const_mul c)).congr_deriv (by ring)
  have S1 := dl S _ _ _ hS
  have C1 := dl C _ _ _ hC
  have D1 := dl D _ _ _ hD
  have S2 := dp S _ _ _ hS
  have C2 := dp C _ _ _ hC
  have D2 := dp D _ _ _ hD
  have hr : (R phi * cos (lam * α)) ^ 2 + (R phi * sin (lam * α)) ^ 2 = R phi ^ 2 := by
    linear_combination R phi ^ 2 * sin_sq_add_cos_sq (lam * α)
  have vS := hS lam phi
  have vC := hC lam phi
  have vD := hD lam phi
  generalize R phi * cos (lam * α) = X at S1 C1 D1 S2 C2 D2 hr vS vC vD
  generalize R phi * sin (lam * α) = Y at S1 C1 D1 S2 C2 D2 hr vS vC vD
  have hxyz : X ^ 2 + Y ^ 2 + Z phi ^ 2 = 1 := by linarith
  obtain ⟨hm, hlen⟩ := x2_rows e1 e2 e3 hp hq hpq hxyz
  rw [← vS, ← vC, ← vD] at hlen
  have hpos : 0 < C lam phi ^ 2 + D lam phi ^ 2 := by
    rcases off with h | h <;> positivity
  have hS1 : |S lam phi| < 1 := abs_lt_of_sq_lt_sq (by linarith) one_pos.le
  have hne : 1 - S lam phi ^ 2 ≠ 0 := by rw [← hlen]; exact hpos.ne'
  refine ⟨(m2 * X - m1 * Y) / (1 - S lam phi ^ 2), (m3 - Z phi * S lam phi) / (1 - S lam phi ^ 2), by linarith, hlen,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_artanh hS1).comp lam S1).congr_deriv ?_
    ring
  · refine (x2_arg C1 D1 off).congr_deriv ?_
    rw [hlen, mul_div_assoc']
    congr 1
    rw [vC, vD, vS, e1, e2, e3]
    linear_combination (α * (p1 * q2 - p2 * q1)) * hxyz
  · refine ((hasDerivAt_artanh hS1).comp phi S2).congr_deriv ?_
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div]
    congr 1
    rw [vS, ← hr]
    linear_combination (β * m3) * hxyz
  · refine (x2_arg C2 D2 off).congr_deriv ?_
    rw [hlen, div_mul_eq_mul_div, ← neg_div]
    congr 1
    rw [vC, vD, ← hr, e1, e2]
    linear_combination (-β * ((p3 * q1 - p1 * q3) * X - (p2 * q3 - p3 * q2) * Y)) * hxyz
  · have key : (m2 * X - m1 * Y) ^ 2 + (m3 - Z phi * S lam phi) ^ 2 = R phi ^ 2 * (1 - S lam phi ^ 2) := by
      rw [← hr, vS]
      linear_combination (X ^ 2 + Y ^ 2) * hm + ((m1 * X + m2 * Y + m3 * Z phi) ^ 2 - m3 ^ 2) * hxyz
    rw [div_pow, div_pow, ← add_div, key]
    field_simp


/-! ## The kernel -/

/-- Sine and cosine of the latitude of the new pole, as the step uses them. -/
noncomputable def pole (o : ObTran ℝ) : ℝ × ℝ := if o.transverse = true then (0, 1) else (o.sin_pole, o.cos_pole)

/-- The three coordinates of the turned point, before `lamp`. -/
noncomputable def tC (q : ℝ × ℝ) (l p : ℝ) : ℝ := q.1 * (cos p * cos l) + q.2 * sin p
noncomputable def tD (l p : ℝ) : ℝ := cos p * sin l
noncomputable def tS (q : ℝ × ℝ) (l p : ℝ) : ℝ := q.1 * sin p - q.2 * (cos p * cos l)

theorem x2_unit {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 = 1) (l p : ℝ) : tC q l p ^ 2 + tD l p ^ 2 = 1 - tS q l p ^ 2 := by
  unfold tC tD tS
  linear_combination (sin p ^ 2 + cos p ^ 2 * cos l ^ 2) * hq + sin_sq_add_cos_sq p + cos p ^ 2 * sin_sq_add_cos_sq l

theorem x2_asin {v : ℝ} (h : v ^ 2 ≤ 1) : asin_checked v = .ok (arcsin v) := by
  have h1 : |v| ≤ 1 := abs_le_of_sq_le_sq (by linarith) one_pos.le
  unfold asin_checked Gen.projections.ob_tran.ONE_TOL
  num_goal
  by_cases c : 1 ≤ |v|
  · rw [ite_eq_left c, ite_eq_right (not_lt.mpr (h1.trans (by norm_num)))]
    have e : |v| = 1 := le_antisymm h1 c
    rcases abs_eq one_pos.le |>.mp e with r | r
    · rw [r, ite_eq_right (by norm_num), arcsin_one]
    · rw [r, ite_eq_left (by norm_num), arcsin_neg_one]
  · rw [ite_eq_right c]

/-- The forward turn. -/
theorem x2_rotate_forward (o : ObTran ℝ) (hq : (pole o).1 ^ 2 + (pole o).2 ^ 2 = 1) (l p : ℝ) :
    ObTran.rotate o l p false = .ok (Gen.angle.adjlon (atan2_small (tD l p) (tC (pole o) l p) + o.lamp),
      arcsin (tS (pole o) l p)) := by
  have h : tS (pole o) l p ^ 2 ≤ 1 := by nlinarith [x2_unit hq l p, sq_nonneg (tC (pole o) l p), sq_nonneg (tD l p)]
  unfold ObTran.rotate ObTran.rotate_transverse
  by_cases c : o.transverse = true
  · have e : pole o = (0, 1) := by unfold pole; rw [ite_eq_left c]
    rw [e] at h ⊢
    have e1 : tS (0, 1) l p = -cos p * cos l := by unfold tS; ring
    have e2 : tC (0, 1) l p = sin p := by unfold tC; ring
    rw [e1] at h
    num_goal
    rw [ite_eq_left c, x2_asin h, e1, e2]
    rfl
  · have e : pole o = (o.sin_pole, o.cos_pole) := by unfold pole; rw [ite_eq_right c]
    rw [e] at h ⊢
    have e1 : tS (o.sin_pole, o.cos_pole) l p = o.sin_pole * sin p - o.cos_pole * cos p * cos l := by unfold tS; ring
    have e2 : tC (o.sin_pole, o.cos_pole) l p = o.sin_pole * cos p * cos l + o.cos_pole * sin p := by unfold tC; ring
    rw [e1] at h
    num_goal
    rw [ite_eq_right c, x2_asin h, e1, e2]
    rfl

/-- The turn back. -/
theorem x2_rotate_back (o : ObTran ℝ) (hq : (pole o).1 ^ 2 + (pole o).2 ^ 2 = 1) (l p : ℝ) :
    ObTran.rotate o l p true = .ok (atan2_small (tD (l - o.lamp) p) (tC ((pole o).1, -(pole o).2) (l - o.lamp) p),
      arcsin (tS ((pole o).1, -(pole o).2) (l - o.lamp) p)) := by
  have hq' : ((pole o).1, -(pole o).2).1 ^ 2 + ((pole o).1, -(pole o).2).2 ^ 2 = 1 := by simp only; linarith
  have h : tS ((pole o).1, -(pole o).2) (l - o.lamp) p ^ 2 ≤ 1 := by
    nlinarith [x2_unit hq' (l - o.lamp) p, sq_nonneg (tC ((pole o).1, -(pole o).2) (l - o.lamp) p),
      sq_nonneg (tD (l - o.lamp) p)]
  unfold ObTran.rotate ObTran.rotate_transverse
  by_cases c : o.transverse = true
  · have e : pole o = (0, 1) := by unfold pole; rw [ite_eq_left c]
    rw [e] at h ⊢
    have e1 : tS (0, -1) (l - o.lamp) p = cos p * cos (l - o.lamp) := by unfold tS; ring
    have e2 : tC (0, -1) (l - o.lamp) p = -sin p := by unfold tC; ring
    simp only at h ⊢
    rw [e1] at h
    num_goal
    rw [ite_eq_left c, x2_asin h, e1, e2]
    rfl
  · have e : pole o = (o.sin_pole, o.cos_pole) := by unfold pole; rw [ite_eq_right c]
    rw [e] at h ⊢
    have e1 : tS (o.sin_pole, -o.cos_pole) (l - o.lamp) p =
        o.sin_pole * sin p + o.cos_pole * cos p * cos (l - o.lamp) := by unfold tS; ring
    have e2 : tC (o.sin_pole, -o.cos_pole) (l - o.lamp) p =
        o.sin_pole * cos p * cos (l - o.lamp) - o.cos_pole * sin p := by unfold tC; ring
    simp only at h ⊢
    rw [e1] at h
    num_goal
    rw [ite_eq_right c, x2_asin h, e1, e2]
    rfl

/-- `atan2_small`, past its threshold, gives the direction. -/
theorem x2_atan2 {S C D : ℝ} (h : C ^ 2 + D ^ 2 = 1 - S ^ 2) (far : 2.0e-50 ≤ cos (arcsin S)) :
    atan2_small D C = Complex.arg ⟨C, D⟩ ∧ cos (arcsin S) * cos (Complex.arg ⟨C, D⟩) = C ∧
      cos (arcsin S) * sin (Complex.arg ⟨C, D⟩) = D := by
  have r : cos (arcsin S) = √(1 - S ^ 2) := cos_arcsin S
  have n : ‖(⟨C, D⟩ : ℂ)‖ = cos (arcsin S) := by rw [Complex.norm_eq_sqrt_sq_add_sq, r]; simp only; rw [h]
  refine ⟨?_, ?_, ?_⟩
  · unfold atan2_small
    num_goal
    rw [ite_eq_right]
    rintro ⟨a, b⟩
    have : ‖(⟨C, D⟩ : ℂ)‖ ≤ |C| + |D| := Complex.norm_le_abs_re_add_abs_im _
    rw [n] at this
    norm_num at far a b
    linarith
  · rw [← n]; exact Complex.norm_mul_cos_arg _
  · rw [← n]; exact Complex.norm_mul_sin_arg _

theorem x2_adjlon (x : ℝ) : ∃ k : ℤ, Gen.angle.adjlon x = x - k * (2 * π) := by
  unfold Gen.angle.adjlon
  simp only [Id.run, num_abs, num_pi, num_floor, Pure.pure, tau_real]
  split
  · exact ⟨0, by simp⟩
  · exact ⟨⌊(x + π) / (2 * π)⌋, by num_goal; ring⟩

/-- Cosine of the angular distance of two points of the sphere. -/
noncomputable def cosDist (l1 p1 l2 p2 : ℝ) : ℝ := sin p1 * sin p2 + cos p1 * cos p2 * cos (l1 - l2)

/-- **The turn of `ob_tran` is an isometry of the sphere, both ways**: the angular distance of any two points is that of
their images. Images nearer to a pole of the new globe than `2e-50` radian are left out: there the source takes the
longitude for zero. -/
theorem x2_ob_tran_isometry (o : ObTran ℝ) (hq : (pole o).1 ^ 2 + (pole o).2 ^ 2 = 1) (back : Bool)
    (l1 p1 l2 p2 l1' p1' l2' p2' : ℝ) (h1 : ObTran.rotate o l1 p1 back = .ok (l1', p1'))
    (h2 : ObTran.rotate o l2 p2 back = .ok (l2', p2')) (f1 : 2.0e-50 ≤ cos p1') (f2 : 2.0e-50 ≤ cos p2') :
    cosDist l1' p1' l2' p2' = cosDist l1 p1 l2 p2 := by
  have main : ∀ (q : ℝ × ℝ) (m1 m2 u v : ℝ), q.1 ^ 2 + q.2 ^ 2 = 1 → 2.0e-50 ≤ cos (arcsin (tS q m1 u)) →
      2.0e-50 ≤ cos (arcsin (tS q m2 v)) →
      cosDist (atan2_small (tD m1 u) (tC q m1 u)) (arcsin (tS q m1 u)) (atan2_small (tD m2 v) (tC q m2 v))
        (arcsin (tS q m2 v)) = cosDist m1 u m2 v := by
    intro q m1 m2 u v hq f1 f2
    have sq : ∀ m w, sin (arcsin (tS q m w)) = tS q m w := by
      intro m w
      have : tS q m w ^ 2 ≤ 1 := by nlinarith [x2_unit hq m w, sq_nonneg (tC q m w), sq_nonneg (tD m w)]
      have := abs_le.mp (abs_le_of_sq_le_sq (by linarith : tS q m w ^ 2 ≤ 1 ^ 2) one_pos.le)
      exact sin_arcsin this.1 this.2
    obtain ⟨a1, a2, a3⟩ := x2_atan2 (x2_unit hq m1 u) f1
    obtain ⟨b1, b2, b3⟩ := x2_atan2 (x2_unit hq m2 v) f2
    unfold cosDist
    rw [a1, b1, sq, sq, cos_sub, cos_sub]
    calc _ = tS q m1 u * tS q m2 v + (cos (arcsin (tS q m1 u)) * cos (Complex.arg ⟨tC q m1 u, tD m1 u⟩)) *
          (cos (arcsin (tS q m2 v)) * cos (Complex.arg ⟨tC q m2 v, tD m2 v⟩)) +
          (cos (arcsin (tS q m1 u)) * sin (Complex.arg ⟨tC q m1 u, tD m1 u⟩)) *
          (cos (arcsin (tS q m2 v)) * sin (Complex.arg ⟨tC q m2 v, tD m2 v⟩)) := by ring
      _ = _ := by
        rw [a2, a3, b2, b3]
        unfold tS tC tD
        linear_combination (sin u * sin v + cos u * cos m1 * (cos v * cos m2)) * hq
  cases back
  · rw [x2_rotate_forward o hq] at h1 h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨g1, rfl⟩ := h1
    obtain ⟨g2, rfl⟩ := h2
    rw [← main (pole o) l1 l2 p1 p2 hq f1 f2, ← g1, ← g2]
    obtain ⟨k1, e1⟩ := x2_adjlon (atan2_small (tD l1 p1) (tC (pole o) l1 p1) + o.lamp)
    obtain ⟨k2, e2⟩ := x2_adjlon (atan2_small (tD l2 p2) (tC (pole o) l2 p2) + o.lamp)
    unfold cosDist
    rw [e1, e2]
    congr 2
    rw [← cos_sub_int_mul_two_pi (atan2_small (tD l1 p1) (tC (pole o) l1 p1) - atan2_small (tD l2 p2) (tC (pole o) l2 p2))
      (k1 - k2)]
    push_cast
    congr 1; ring
  · rw [x2_rotate_back o hq] at h1 h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨g1, rfl⟩ := h1
    obtain ⟨g2, rfl⟩ := h2
    rw [← g1, ← g2, main _ _ _ _ _ (by simp only; linarith) f1 f2]
    unfold cosDist
    congr 2; ring_nf

/-! ## The map it feeds -/

/-- Near `(lam, phi)` the kernel answers, and it is differentiable there: `u` and `v` are the images of one radian of
longitude and of one radian of latitude. -/
def Chart {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (lam phi : ℝ) (u v : ℝ × ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (F z)) ∧
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt F L (lam, phi) ∧ L (1, 0) = u ∧ L (0, 1) = v

/-- Conformal on the sphere with point scale `k`: differentiable, perpendicular images of the meridian and of the parallel,
orientation kept, scale `k` on both. -/
def Conformal {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (lam phi k : ℝ) : Prop :=
  ∃ u v : ℝ × ℝ, Chart f lam phi u v ∧ u.1 * v.1 + u.2 * v.2 = 0 ∧ 0 < u.1 * v.2 - u.2 * v.1 ∧
    u.1 ^ 2 + u.2 ^ 2 = (k * cos phi) ^ 2 ∧ v.1 ^ 2 + v.2 ^ 2 = k ^ 2

/-- Differentiable on the sphere with area scale `k`. -/
def AreaScale {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (lam phi k : ℝ) : Prop :=
  ∃ u v : ℝ × ℝ, Chart f lam phi u v ∧ u.1 * v.2 - u.2 * v.1 = k * cos phi

theorem x2_partials {F : ℝ × ℝ → ℝ × ℝ} {lam phi a b c d : ℝ} (hF : DifferentiableAt ℝ F (lam, phi))
    (h1 : HasDerivAt (fun l => (F (l, phi)).1) a lam) (h2 : HasDerivAt (fun l => (F (l, phi)).2) c lam)
    (h3 : HasDerivAt (fun p => (F (lam, p)).1) b phi) (h4 : HasDerivAt (fun p => (F (lam, p)).2) d phi) :
    fderiv ℝ F (lam, phi) (1, 0) = (a, c) ∧ fderiv ℝ F (lam, phi) (0, 1) = (b, d) := by
  have p1 : HasDerivAt (fun l : ℝ => (l, phi)) ((1 : ℝ), (0 : ℝ)) lam := (hasDerivAt_id lam).prodMk (hasDerivAt_const _ _)
  have p2 : HasDerivAt (fun p : ℝ => (lam, p)) ((0 : ℝ), (1 : ℝ)) phi := (hasDerivAt_const _ _).prodMk (hasDerivAt_id phi)
  have q1 := hF.hasFDerivAt.comp_hasDerivAt lam p1
  have q2 := hF.hasFDerivAt.comp_hasDerivAt phi p2
  exact ⟨q1.unique (h1.prodMk h2), q2.unique (h3.prodMk h4)⟩

/-- Off the two angles where it jumps, `adjlon` is a translation. -/
theorem x2_adjlon_near {x : ℝ} (h : |Gen.angle.adjlon x| < π) (jump : |x| ≠ π + 1.0e-12) :
    ∃ c, Gen.angle.adjlon x = x - c ∧ ∀ᶠ y in 𝓝 x, Gen.angle.adjlon y = y - c := by
  have def' : ∀ y : ℝ, Gen.angle.adjlon y = if |y| < π + 1.0e-12 then y else y - ⌊(y + π) / (2 * π)⌋ * (2 * π) := by
    intro y
    unfold Gen.angle.adjlon
    simp only [Id.run, num_abs, num_pi, num_floor, Pure.pure, tau_real]
    split
    · rfl
    · num_goal; ring
  rcases lt_or_gt_of_ne jump with j | j
  · refine ⟨0, by rw [def', ite_eq_left j, sub_zero], ?_⟩
    filter_upwards [(continuous_abs.tendsto x).eventually (gt_mem_nhds j)] with y hy
    rw [def', ite_eq_left hy, sub_zero]
  · have e : Gen.angle.adjlon x = x - ⌊(x + π) / (2 * π)⌋ * (2 * π) := by rw [def', ite_eq_right (not_lt.mpr j.le)]
    refine ⟨⌊(x + π) / (2 * π)⌋ * (2 * π), e, ?_⟩
    rw [e] at h
    obtain ⟨n, hn⟩ : ∃ n, n = ⌊(x + π) / (2 * π)⌋ := ⟨_, rfl⟩
    rw [← hn] at h ⊢
    have c1 : ContinuousAt (fun y : ℝ => |y - n * (2 * π)|) x := by fun_prop
    filter_upwards [(continuous_abs.tendsto x).eventually (lt_mem_nhds j), c1.tendsto.eventually (gt_mem_nhds h)] with y h1 h2
    rw [def', ite_eq_right (not_lt.mpr h1.le)]
    have h2 := abs_lt.mp h2
    have : ⌊(y + π) / (2 * π)⌋ = n := by
      rw [Int.floor_eq_iff, le_div_iff₀ two_pi_pos, div_lt_iff₀ two_pi_pos]
      constructor <;> linarith
    rw [this]

/-- The turn is differentiable, and its differential is that of an isometry of the sphere. -/
theorem x2_turn (o : ObTran ℝ) (hq : (pole o).1 ^ 2 + (pole o).2 ^ 2 = 1) (lam phi lam' phi' : ℝ) (hp : |phi| < π / 2)
    (h : ObTran.rotate o lam phi false = .ok (lam', phi')) (far : 2.0e-50 < cos phi') (hl : |lam'| < π)
    (cut : 0 < tC (pole o) lam phi ∨ tD lam phi ≠ 0)
    (jump : |Complex.arg ⟨tC (pole o) lam phi, tD lam phi⟩ + o.lamp| ≠ π + 1.0e-12) :
    ∃ (R : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a b c d : ℝ),
      (∀ᶠ z in 𝓝 (lam, phi), ObTran.rotate o z.1 z.2 false = .ok (R z)) ∧ R (lam, phi) = (lam', phi') ∧
      HasFDerivAt R L (lam, phi) ∧ L (1, 0) = (a, c) ∧ L (0, 1) = (b, d) ∧
      a * b * cos phi' ^ 2 + c * d = 0 ∧ a ^ 2 * cos phi' ^ 2 + c ^ 2 = cos phi ^ 2 ∧
      b ^ 2 * cos phi' ^ 2 + d ^ 2 = 1 ∧ (a * d - b * c) * cos phi' = cos phi := by
  have hc := cos_pos' hp
  have hc' : 0 < cos phi' := lt_trans (by norm_num) far
  have h0 := h
  rw [x2_rotate_forward o hq] at h0
  simp only [Except.ok.injEq, Prod.mk.injEq] at h0
  obtain ⟨h1, h2⟩ := h0
  have a2 := x2_atan2 (x2_unit hq lam phi) (by rw [h2]; exact far.le)
  rw [a2.1] at h1
  obtain ⟨t, t1, t2⟩ := x2_adjlon_near (by rw [h1]; exact hl) jump
  obtain ⟨G, H, s1, -, d1, d2, d3, d4, d5⟩ := x2_rotation (Z := sin) (R := cos) (lam := lam) (phi := phi) (α := 1)
    (β := 1 / cos phi) ((hasDerivAt_sin phi).congr_deriv (by field_simp))
    ((hasDerivAt_cos phi).congr_deriv (by field_simp)) (sin_sq_add_cos_sq phi)
    (p1 := (pole o).1) (p2 := 0) (p3 := (pole o).2) (q1 := 0) (q2 := 1) (q3 := 0) (m1 := -(pole o).2) (m2 := 0)
    (m3 := (pole o).1) (by ring) (by ring) (by ring) (by linarith) (by ring) (by ring)
    (tS (pole o)) (tC (pole o)) tD (fun l p => by unfold tS; ring_nf) (fun l p => by unfold tC; ring_nf)
    (fun l p => by unfold tD; ring_nf) cut
  have w2 : cos phi' ^ 2 = 1 - tS (pole o) lam phi ^ 2 := by
    rw [← h2, cos_arcsin, sq_sqrt (by linarith)]
  rw [← w2] at d5
  have sS : ∀ l p, tS (pole o) l p ^ 2 < 1 → arcsin (tS (pole o) l p) = arcsin (tanh (artanh (tS (pole o) l p))) := by
    intro l p h
    have := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith : tS (pole o) l p ^ 2 < 1 ^ 2) one_pos.le)
    rw [tanh_artanh this]
  have contS : ContinuousAt (fun z : ℝ × ℝ => tS (pole o) z.1 z.2) (lam, phi) := by unfold tS; fun_prop
  have hne := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith : tS (pole o) lam phi ^ 2 < 1 ^ 2) one_pos.le)
  have asinD : ∀ {f : ℝ → ℝ} {x g : ℝ}, f x = tS (pole o) lam phi → HasDerivAt (fun y => artanh (f y)) g x →
      ContinuousAt f x → HasDerivAt (fun y => arcsin (f y)) (cos phi' * g) x := by
    intro f x g hx hf hcf
    have th : HasDerivAt tanh (cos phi' ^ 2) (artanh (f x)) := by
      have hch := cosh_pos (artanh (f x))
      have := (hasDerivAt_sinh (artanh (f x))).div (hasDerivAt_cosh (artanh (f x))) hch.ne'
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun p => tanh_eq_sinh_div_cosh _)).congr_deriv ?_
      have e : cosh (artanh (f x)) * cosh (artanh (f x)) - sinh (artanh (f x)) * sinh (artanh (f x)) = 1 := by
        linarith [cosh_sq (artanh (f x))]
      rw [e, hx, cosh_artanh hne, w2, one_div_pow, sq_sqrt (by linarith)]
      field_simp
    have as := (hasDerivAt_arcsin (x := f x) (by rw [hx]; exact hne.1.ne') (by rw [hx]; exact hne.2.ne))
    have key := (as.congr_deriv (g' := 1 / cos phi') (by rw [hx, ← w2, sqrt_sq hc'.le]))
    have near : (fun y => f y) =ᶠ[𝓝 x] fun y => tanh (artanh (f y)) := by
      filter_upwards [hcf.tendsto.eventually (lt_mem_nhds (by rw [hx]; exact hne.1)),
        hcf.tendsto.eventually (gt_mem_nhds (by rw [hx]; exact hne.2))] with y y1 y2
      rw [tanh_artanh ⟨y1, y2⟩]
    have hf' : HasDerivAt f (cos phi' ^ 2 * g) x := (th.comp x hf).congr_of_eventuallyEq
      (show f =ᶠ[𝓝 x] tanh ∘ fun y => artanh (f y) from near)
    refine (key.comp x hf').congr_deriv ?_
    field_simp
  obtain ⟨R, hR⟩ : ∃ R : ℝ × ℝ → ℝ × ℝ, R = fun z =>
    (Complex.arg ⟨tC (pole o) z.1 z.2, tD z.1 z.2⟩ + o.lamp - t, arcsin (tS (pole o) z.1 z.2)) := ⟨_, rfl⟩
  have contArg : DifferentiableAt ℝ (fun z : ℝ × ℝ => Complex.arg ⟨tC (pole o) z.1 z.2, tD z.1 z.2⟩) (lam, phi) := by
    have f1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => (tC (pole o) z.1 z.2 : ℂ) + (tD z.1 z.2 : ℂ) * Complex.I) (lam, phi) := by
      have g1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => tC (pole o) z.1 z.2) (lam, phi) := by unfold tC; fun_prop
      have g2 : DifferentiableAt ℝ (fun z : ℝ × ℝ => tD z.1 z.2) (lam, phi) := by unfold tD; fun_prop
      exact (Complex.ofRealCLM.differentiableAt.comp _ g1).add
        ((Complex.ofRealCLM.differentiableAt.comp _ g2).mul_const Complex.I)
    have f2 : DifferentiableAt ℝ Complex.log ((tC (pole o) lam phi : ℂ) + (tD lam phi : ℂ) * Complex.I) :=
      (Complex.differentiableAt_log (by rw [← Complex.mk_eq_add_mul_I]; exact cut)).restrictScalars ℝ
    have f3 := Complex.imCLM.differentiableAt.comp (lam, phi) (DifferentiableAt.comp (lam, phi) f2 f1)
    refine f3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, Complex.imCLM_apply, Complex.log_im, ← Complex.mk_eq_add_mul_I]
  have dR : DifferentiableAt ℝ R (lam, phi) := by
    rw [hR]
    refine DifferentiableAt.prodMk ((contArg.add_const _).sub_const _) ?_
    have g1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => tS (pole o) z.1 z.2) (lam, phi) := by unfold tS; fun_prop
    exact DifferentiableAt.comp (g := fun x : ℝ => arcsin x) (f := fun z : ℝ × ℝ => tS (pole o) z.1 z.2) (lam, phi)
      (differentiableAt_arcsin.mpr ⟨hne.1.ne', hne.2.ne⟩ : DifferentiableAt ℝ arcsin (tS (pole o) lam phi)) g1
  have cl : ContinuousAt (fun l => tS (pole o) l phi) lam := by unfold tS; fun_prop
  have cp : ContinuousAt (fun p => tS (pole o) lam p) phi := by unfold tS; fun_prop
  obtain ⟨l1, l2⟩ := x2_partials dR (by rw [hR]; exact (d2.add_const o.lamp).sub_const t)
    (by rw [hR]; exact asinD rfl d1 cl) (by rw [hR]; exact (d4.add_const o.lamp).sub_const t)
    (by rw [hR]; exact asinD rfl d3 cp)
  refine ⟨R, _, _, _, _, _, ?_, ?_, dR.hasFDerivAt, l1, l2, by ring, ?_, ?_, ?_⟩
  · have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), 2.0e-50 < cos (arcsin (tS (pole o) z.1 z.2)) := by
      have c1 : ContinuousAt (fun z : ℝ × ℝ => cos (arcsin (tS (pole o) z.1 z.2))) (lam, phi) :=
        (continuous_cos.comp continuous_arcsin).continuousAt.comp contS
      exact c1.tendsto.eventually (lt_mem_nhds (by simp only [h2]; exact far))
    have e2 := (contArg.continuousAt.add_const o.lamp).tendsto.eventually t2
    filter_upwards [e1, e2] with z z1 z2
    rw [x2_rotate_forward o hq, (x2_atan2 (x2_unit hq z.1 z.2) z1.le).1, z2, hR]
  · rw [hR]; simp only; rw [← t1, h1, h2]
  · field_simp at d5 ⊢
    linear_combination d5
  · field_simp at d5 ⊢
    linear_combination d5
  · field_simp at d5 ⊢
    linear_combination d5

/-- The kernel of `ob_tran`: the point is turned, then given to the projection `f`. -/
noncomputable def feed (o : ObTran ℝ) (f : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ)) (l p : ℝ) :
    Except Gen.engine.TransformError (ℝ × ℝ) := do
  let q ← ObTran.rotate o l p false
  f q.1 q.2

theorem x2_feed_chart (o : ObTran ℝ) (f : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ))
    (hq : (pole o).1 ^ 2 + (pole o).2 ^ 2 = 1) (lam phi lam' phi' : ℝ) (hp : |phi| < π / 2)
    (h : ObTran.rotate o lam phi false = .ok (lam', phi')) (far : 2.0e-50 < cos phi') (hl : |lam'| < π)
    (cut : 0 < tC (pole o) lam phi ∨ tD lam phi ≠ 0)
    (jump : |Complex.arg ⟨tC (pole o) lam phi, tD lam phi⟩ + o.lamp| ≠ π + 1.0e-12) (u v : ℝ × ℝ)
    (hf : Chart f lam' phi' u v) :
    ∃ a b c d : ℝ, Chart (feed o f) lam phi (a * u.1 + c * v.1, a * u.2 + c * v.2) (b * u.1 + d * v.1, b * u.2 + d * v.2) ∧
      a * b * cos phi' ^ 2 + c * d = 0 ∧ a ^ 2 * cos phi' ^ 2 + c ^ 2 = cos phi ^ 2 ∧
      b ^ 2 * cos phi' ^ 2 + d ^ 2 = 1 ∧ (a * d - b * c) * cos phi' = cos phi := by
  obtain ⟨R, L, a, b, c, d, r1, r2, r3, r4, r5, m1, m2, m3, m4⟩ := x2_turn o hq lam phi lam' phi' hp h far hl cut jump
  obtain ⟨F, f1, M, f2, f3, f4⟩ := hf
  rw [← r2] at f1 f2
  refine ⟨a, b, c, d, ⟨F ∘ R, ?_, M.comp L, f2.comp (lam, phi) r3, ?_, ?_⟩, m1, m2, m3, m4⟩
  · filter_upwards [r1, r3.continuousAt.tendsto.eventually f1] with z z1 z2
    unfold feed
    rw [z1]
    exact z2
  · have e : ((a, c) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + c • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [ContinuousLinearMap.comp_apply, r4, e, map_add, map_smul, map_smul, f3, f4]
    ext <;> simp
  · have e : ((b, d) : ℝ × ℝ) = b • ((1, 0) : ℝ × ℝ) + d • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [ContinuousLinearMap.comp_apply, r5, e, map_add, map_smul, map_smul, f3, f4]
    ext <;> simp

/-- **`ob_tran` keeps angles.** If the projection it feeds is conformal at the turned point with the point scale `k`, the
oblique map is conformal at the point, with the same scale. The point is off the poles, its image is off the poles and off
the antimeridian of the new globe. -/
theorem x2_ob_tran_conformal (o : ObTran ℝ) (f : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ))
    (hq : (pole o).1 ^ 2 + (pole o).2 ^ 2 = 1) (lam phi lam' phi' : ℝ) (hp : |phi| < π / 2)
    (h : ObTran.rotate o lam phi false = .ok (lam', phi')) (far : 2.0e-50 < cos phi') (hl : |lam'| < π)
    (cut : 0 < tC (pole o) lam phi ∨ tD lam phi ≠ 0)
    (jump : |Complex.arg ⟨tC (pole o) lam phi, tD lam phi⟩ + o.lamp| ≠ π + 1.0e-12) (k : ℝ)
    (hf : Conformal f lam' phi' k) : Conformal (feed o f) lam phi k := by
  obtain ⟨u, v, c1, c2, c3, c4, c5⟩ := hf
  obtain ⟨a, b, c, d, ch, m1, m2, m3, m4⟩ := x2_feed_chart o f hq lam phi lam' phi' hp h far hl cut jump u v c1
  refine ⟨_, _, ch, ?_, ?_, ?_, ?_⟩
  · linear_combination (a * b) * c4 + (a * d + b * c) * c2 + (c * d) * c5 + k ^ 2 * m1
  · have e : (a * u.1 + c * v.1) * (b * u.2 + d * v.2) - (a * u.2 + c * v.2) * (b * u.1 + d * v.1) =
        (a * d - b * c) * (u.1 * v.2 - u.2 * v.1) := by ring
    have hc := cos_pos' hp
    have hc' : 0 < cos phi' := lt_trans (by norm_num) far
    have : 0 < a * d - b * c := by
      by_contra n
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) hc'.le
      linarith
    simp only
    rw [e]
    positivity
  · linear_combination a ^ 2 * c4 + 2 * a * c * c2 + c ^ 2 * c5 + k ^ 2 * m2
  · linear_combination b ^ 2 * c4 + 2 * b * d * c2 + d ^ 2 * c5 + k ^ 2 * m3

/-- **`ob_tran` keeps areas**: the area scale of the oblique map at a point is that of the projection it feeds at the turned
point. An equal-area map stays equal-area. -/
theorem x2_ob_tran_area (o : ObTran ℝ) (f : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ))
    (hq : (pole o).1 ^ 2 + (pole o).2 ^ 2 = 1) (lam phi lam' phi' : ℝ) (hp : |phi| < π / 2)
    (h : ObTran.rotate o lam phi false = .ok (lam', phi')) (far : 2.0e-50 < cos phi') (hl : |lam'| < π)
    (cut : 0 < tC (pole o) lam phi ∨ tD lam phi ≠ 0)
    (jump : |Complex.arg ⟨tC (pole o) lam phi, tD lam phi⟩ + o.lamp| ≠ π + 1.0e-12) (k : ℝ)
    (hf : AreaScale f lam' phi' k) : AreaScale (feed o f) lam phi k := by
  obtain ⟨u, v, c1, c2⟩ := hf
  obtain ⟨a, b, c, d, ch, -, -, -, m4⟩ := x2_feed_chart o f hq lam phi lam' phi' hp h far hl cut jump u v c1
  exact ⟨_, _, ch, by linear_combination (a * d - b * c) * c2 + k * m4⟩

end ProjModel.X2ObTran
