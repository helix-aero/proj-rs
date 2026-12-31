import ProjProofs.Core.Projmath
import ProjProofs.LemmasA
import ProjModel.Gen.projections.ellip.s01

/-! # `somerc`: conformality on the ellipsoid -/

namespace ProjModel.X2Somerc

open Real LemmasB Filter Topology Gen.projmath

/-- Near `(lam, phi)` the kernel answers; there the images of the meridian and of the parallel are perpendicular, the
orientation is kept, and the scale is `k` along the parallel and `k (1 + d)` along the meridian (`d = 0`: exactly
conformal). `P` and `M` are the lengths on the ground of one radian of longitude and of one radian of latitude, in
semi-major axes. -/
def ConformalAt {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (P M lam phi k d : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (k * P) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (k * (1 + d) * M) ^ 2

theorem x2_of_cr {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {X Y : ℝ → ℝ → ℝ} {P M lam phi k d A B q : ℝ}
    (h : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2))
    (ux : HasDerivAt (fun l => X l phi) A lam) (uy : HasDerivAt (fun l => Y l phi) B lam)
    (vx : HasDerivAt (fun p => X lam p) (-(B * q)) phi) (vy : HasDerivAt (fun p => Y lam p) (A * q) phi)
    (hP : 0 < P) (hM : 0 < M) (hd : 0 < 1 + d) (hq : q = (1 + d) * M / P) (hk : 0 < k)
    (hn : A ^ 2 + B ^ 2 = (k * P) ^ 2) : ConformalAt f P M lam phi k d := by
  refine ⟨X, Y, h, _, _, _, _, ux, uy, vx, vy, by ring, ?_, hn, ?_⟩
  · have : A * (A * q) - B * -(B * q) = (A ^ 2 + B ^ 2) * q := by ring
    rw [this, hn, hq]
    positivity
  · have : (-(B * q)) ^ 2 + (A * q) ^ 2 = (A ^ 2 + B ^ 2) * q ^ 2 := by ring
    rw [this, hn, hq]
    field_simp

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

/-- The sine and the cosine of the latitude whose isometric latitude is `b`. -/
theorem x2_iso_sphere {b : ℝ → ℝ} {β phi : ℝ} (hb : HasDerivAt b β phi) :
    HasDerivAt (fun p => tanh (b p)) ((1 / cosh (b phi)) ^ 2 * β) phi ∧
    HasDerivAt (fun p => 1 / cosh (b p)) (-(tanh (b phi) * (1 / cosh (b phi)) * β)) phi ∧
    tanh (b phi) ^ 2 + (1 / cosh (b phi)) ^ 2 = 1 := by
  have hc := cosh_pos (b phi)
  have hs := cosh_sq (b phi)
  refine ⟨?_, ?_, ?_⟩
  · have := hb.sinh.div hb.cosh hc.ne'
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun p => tanh_eq_sinh_div_cosh _)).congr_deriv ?_
    field_simp
    linear_combination β * hs
  · refine ((hasDerivAt_const phi (1 : ℝ)).div hb.cosh hc.ne').congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · rw [tanh_eq_sinh_div_cosh]
    field_simp
    linarith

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

/-! ## `somerc` -/

open Gen.projections.ellip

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

/-- `asin_side`, all the way round. -/
theorem x2_asin_side {l c : ℝ} (h0 : -π < l) (h1 : l ≤ π) (hc : c < 0 ↔ cos l < 0) : asin_side (sin l) c = .ok l := by
  have ok : ∀ v : ℝ, |v| ≤ 1 → asin_or v = .ok (arcsin v) := by
    intro v h; unfold asin_or; rw [LotA.aasin_of_le_one h]; rfl
  unfold asin_side
  rw [ok _ (abs_sin_le_one _)]
  num_goal
  simp only [abs_of_pos pi_pos]
  by_cases h : c < 0
  · rw [ite_eq_left h]
    have hl := hc.mp h
    rcases le_total 0 l with p | p
    · have q : π / 2 < l := by
        by_contra n
        exact absurd hl (not_lt.mpr (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (not_lt.mp n)))
      have e : arcsin (sin l) = π - l := by rw [← sin_pi_sub, arcsin_sin (by linarith) (by linarith)]
      rw [e, ite_eq_right (by linarith)]; congr 1; ring
    · have q : l < -(π / 2) := by
        by_contra n
        exact absurd hl (not_lt.mpr (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos])))
      have e : arcsin (sin l) = -π - l := by
        rw [show sin l = sin (-π - l) by rw [show -π - l = -(l + π) by ring, sin_neg, sin_add_pi, neg_neg],
          arcsin_sin (by linarith) (by linarith)]
      rw [e, ite_eq_left (by linarith)]; congr 1; ring
  · rw [ite_eq_right h]
    have hl := not_lt.mp (fun n => h (hc.mpr n))
    have q : |l| ≤ π / 2 := by
      by_contra n
      have n := not_le.mp n
      have : cos l < 0 := by
        rw [← cos_abs]
        exact cos_neg_of_pi_div_two_lt_of_lt n (by linarith [abs_le.mpr ⟨h0.le, h1⟩, pi_pos])
      linarith
    rw [LotA.arcsin_sin_abs q]

/-- The two angles `somerc` takes from the turned point. -/
theorem x2_tail {S C D : ℝ} (hS : S ^ 2 < 1) (h : C ^ 2 + D ^ 2 = 1 - S ^ 2) :
    asin_or S = .ok (arcsin S) ∧ asin_side (D / cos (arcsin S)) C = .ok (Complex.arg ⟨C, D⟩) ∧
      log (tan (π / 4 + 1 / 2 * arcsin S)) = artanh S := by
  have h1 : |S| < 1 := abs_lt_of_sq_lt_sq (by linarith) one_pos.le
  have h2 := abs_lt.mp h1
  have hr : 0 < √(1 - S ^ 2) := sqrt_pos.mpr (by linarith)
  have hz : (⟨C, D⟩ : ℂ) ≠ 0 := by
    intro e
    have a := congrArg Complex.re e
    have b := congrArg Complex.im e
    simp only [Complex.zero_re, Complex.zero_im] at a b
    rw [a, b] at h
    linarith
  have hn : ‖(⟨C, D⟩ : ℂ)‖ = √(1 - S ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only; rw [h]
  refine ⟨by unfold asin_or; rw [LotA.aasin_of_le_one h1.le]; rfl, ?_, ?_⟩
  · have e : D / cos (arcsin S) = sin (Complex.arg ⟨C, D⟩) := by rw [Complex.sin_arg, hn, cos_arcsin]
    rw [e]
    refine x2_asin_side (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) ?_
    rw [Complex.cos_arg hz, hn]
    exact ⟨fun h => div_neg_of_neg_of_pos h hr, fun h => by by_contra n; exact absurd h (not_lt.mpr (div_nonneg (not_lt.mp n) hr.le))⟩
  · have : |arcsin S| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr h2.1, arcsin_lt_pi_div_two.mpr h2.2⟩
    rw [x2_log_tan this, sin_arcsin h2.1.le h2.2.le]

/-- **The Swiss oblique Mercator is conformal on the ellipsoid**, exactly: perpendicular images of the meridian and of
the parallel, one scale on both. `b` is the isometric latitude on the conformal sphere. -/
theorem x2_somerc_conformal (o : Somerc ℝ) (hc : 0 < o.c) (hkr : 0 < o.kr) (h0 : 0 ≤ o.e) (h1 : o.e < 1)
    (hh : o.hlf_e = 1 / 2 * o.e) (hp : o.sinp0 ^ 2 + o.cosp0 ^ 2 = 1) (lam phi b : ℝ) (h : |phi| < π / 2)
    (hb : b = o.c * iso o.e phi + o.k)
    (off : 0 < o.sinp0 * sinh b + o.cosp0 * cos (o.c * lam) ∨ sin (o.c * lam) ≠ 0) :
    ConformalAt (Somerc.forward o) (par o.e phi) (mer o.e phi) lam phi
      (o.kr * o.c / (par o.e phi * √(cosh b ^ 2 - (o.cosp0 * sinh b - o.sinp0 * cos (o.c * lam)) ^ 2))) 0 := by
  obtain ⟨P, M, hPM⟩ := x2_par_mer h0 h1 h
  have hbd : HasDerivAt (fun p => o.c * iso o.e p + o.k) (o.c * (mer o.e phi / par o.e phi)) phi := by
    rw [← hPM]; exact ((hasDerivAt_iso h0 h1 h).const_mul o.c).add_const _
  obtain ⟨z1, z2, z3⟩ := x2_iso_sphere hbd
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun p => o.c * iso o.e p + o.k := ⟨_, rfl⟩
  have cB : ContinuousAt B phi := by rw [hB]; exact hbd.continuousAt
  have bB : b = B phi := by rw [hb, hB]
  have zB : ∀ p, o.c * iso o.e p + o.k = B p := fun p => by rw [hB]
  simp only [zB] at z1 z2 z3
  rw [bB] at off ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ → ℝ, S = fun l p =>
    o.cosp0 * tanh (B p) - o.sinp0 * (1 / cosh (B p)) * cos (o.c * l) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ → ℝ → ℝ, C = fun l p =>
    o.sinp0 * tanh (B p) + o.cosp0 * (1 / cosh (B p)) * cos (o.c * l) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ → ℝ, D = fun l p => 1 / cosh (B p) * sin (o.c * l) := ⟨_, rfl⟩
  have cC : ∀ l p, C l p = 1 / cosh (B p) * (o.sinp0 * sinh (B p) + o.cosp0 * cos (o.c * l)) := by
    intro l p; rw [hC]; simp only [tanh_eq_sinh_div_cosh]; ring
  have off' : ∀ l p, 0 < o.sinp0 * sinh (B p) + o.cosp0 * cos (o.c * l) ∨ sin (o.c * l) ≠ 0 →
      0 < C l p ∨ D l p ≠ 0 := by
    intro l p h
    have hp := cosh_pos (B p)
    rcases h with h | h
    · left; rw [cC]; positivity
    · right; rw [hD]; positivity
  have unit : ∀ l p, C l p ^ 2 + D l p ^ 2 = 1 - S l p ^ 2 := by
    intro l p
    have hu : tanh (B p) ^ 2 + (1 / cosh (B p)) ^ 2 = 1 := by
      rw [tanh_eq_sinh_div_cosh]
      have := cosh_pos (B p)
      field_simp
      linarith [cosh_sq (B p)]
    rw [hC, hD, hS]
    simp only
    linear_combination hu + (1 / cosh (B p)) ^ 2 * sin_sq_add_cos_sq (o.c * l) +
      (tanh (B p) ^ 2 + (1 / cosh (B p)) ^ 2 * cos (o.c * l) ^ 2) * hp
  obtain ⟨G, H, s1, -, a1, a2, a3, a4, a5⟩ := x2_rotation (Z := fun p => tanh (B p)) (R := fun p => 1 / cosh (B p)) (α := o.c) (lam := lam) z1 z2 z3
    (p1 := o.cosp0) (p2 := 0) (p3 := o.sinp0) (q1 := 0) (q2 := 1) (q3 := 0) (m1 := -o.sinp0) (m2 := 0) (m3 := o.cosp0)
    (by ring) (by ring) (by ring) (by linarith) (by ring) (by ring) S C D
    (fun l p => by rw [hS, mul_comm l]; ring) (fun l p => by rw [hC, mul_comm l]; ring)
    (fun l p => by rw [hD, mul_comm l]; ring) (off' lam phi off)
  have hs : 0 < 1 - S lam phi ^ 2 := by linarith
  have hR := cosh_pos (B phi)
  have hrad : cosh (B phi) ^ 2 - (o.cosp0 * sinh (B phi) - o.sinp0 * cos (o.c * lam)) ^ 2 =
      cosh (B phi) ^ 2 * (1 - S lam phi ^ 2) := by
    rw [hS]
    simp only [tanh_eq_sinh_div_cosh]
    field_simp
  refine x2_of_cr (X := fun l p => o.kr * Complex.arg ⟨C l p, D l p⟩) (Y := fun l p => o.kr * artanh (S l p)) ?_
    (a2.const_mul o.kr) (a1.const_mul o.kr) (q := mer o.e phi / par o.e phi) ((a4.const_mul o.kr).congr_deriv (by ring))
    ((a3.const_mul o.kr).congr_deriv (by ring)) P M (by norm_num) (by ring) ?_ ?_
  · have cB' : ContinuousAt (fun z : ℝ × ℝ => B z.2) (lam, phi) :=
      ContinuousAt.comp (x := (lam, phi)) (g := B) cB continuousAt_snd
    have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 :=
      (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds h)
    have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi),
        0 < o.sinp0 * sinh (B z.2) + o.cosp0 * cos (o.c * z.1) ∨ sin (o.c * z.1) ≠ 0 := by
      rcases off with g | g
      · have c1 : ContinuousAt (fun z : ℝ × ℝ => o.sinp0 * sinh (B z.2) + o.cosp0 * cos (o.c * z.1)) (lam, phi) := by
          fun_prop
        exact (c1.tendsto.eventually (lt_mem_nhds g)).mono fun _ h => Or.inl h
      · have c1 : ContinuousAt (fun z : ℝ × ℝ => sin (o.c * z.1)) (lam, phi) := by fun_prop
        exact (c1.eventually_ne g).mono fun _ h => Or.inr h
    filter_upwards [o1, o2] with ⟨l, p⟩ g1 g2
    simp only at g1 g2 ⊢
    have u := unit l p
    have s2 : S l p ^ 2 < 1 := by
      have : 0 < C l p ^ 2 + D l p ^ 2 := by rcases off' l p g2 with h | h <;> positivity
      linarith
    obtain ⟨t1, t2, t3⟩ := x2_tail s2 u
    have hE := abs_lt.mp (e_sin_lt h0 h1 p)
    have iso_eq : log (tan (π / 4 + 1 / 2 * p)) - 1 / 2 * o.e * log ((1 + o.e * sin p) / (1 - o.e * sin p)) = iso o.e p := by
      rw [x2_log_tan g1]
      unfold iso shift
      rw [artanh_eq_half_log ⟨hE.1.le, hE.2.le⟩]
      ring
    unfold Somerc.forward
    num_goal
    rw [hh, iso_eq, zB, (x2_gd_sin (B p)).1, (x2_gd_sin (B p)).2]
    have e1 : S l p = o.cosp0 * tanh (B p) - o.sinp0 * (1 / cosh (B p)) * cos (o.c * l) := by rw [hS]
    have e2 : C l p = o.sinp0 * tanh (B p) + o.cosp0 * (1 / cosh (B p)) * cos (o.c * l) := by rw [hC]
    have e3 : D l p = 1 / cosh (B p) * sin (o.c * l) := by rw [hD]
    rw [← e1, t1]
    simp only
    rw [← e2, ← e3, t2]
    simp only [t3]
  · rw [hrad]
    positivity
  · rw [hrad, sqrt_mul (sq_nonneg _), sqrt_sq hR.le]
    have := sq_sqrt hs.le
    have hw := sqrt_pos.mpr hs
    have e : (o.kr * (o.c * H)) ^ 2 + (o.kr * (o.c * G)) ^ 2 = o.kr ^ 2 * o.c ^ 2 * (G ^ 2 + H ^ 2) := by ring
    rw [e, a5, ← this]
    simp only [sqrt_sq hw.le]
    field_simp

end ProjModel.X2Somerc
