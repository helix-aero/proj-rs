import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.omerc.s01
import ProjModel.Gen.projections.ellip.s01

/-! # `omerc` and `gstmerc`: conformality on the ellipsoid -/

namespace ProjModel.X2Transverse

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

/-! ## The isometric latitude the program computes -/

/-- Derivative of the series kept by `projmath.atanh` under `0.1`. -/
theorem x2_atanh_deriv {y : ℝ} (h : |y| < 1 / 10) :
    HasDerivAt (fun y : ℝ => Gen.projmath.atanh y) ((1 - y ^ 20) / (1 - y ^ 2)) y := by
  set P : ℝ → ℝ := fun x => x + x^3/3 + x^5/5 + x^7/7 + x^9/9 + x^11/11 + x^13/13 + x^15/15 + x^17/17 + x^19/19 with hP
  have hpoly : HasDerivAt P (1 + y^2 + y^4 + y^6 + y^8 + y^10 + y^12 + y^14 + y^16 + y^18) y := by
    have p : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (y ^ n) y := by
      intro n
      have := (hasDerivAt_pow (n + 1) y).div_const ((n : ℝ) + 1)
      refine this.congr_deriv ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    have := ((((((((((hasDerivAt_id y).add (p 2)).add (p 4)).add (p 6)).add (p 8)).add (p 10)).add (p 12)).add (p 14)).add
      (p 16)).add (p 18))
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv rfl
    simp only [hP, Pi.add_apply, id]
    norm_num
  have hev : (fun y : ℝ => Gen.projmath.atanh y) =ᶠ[𝓝 y] P := by
    have : ∀ᶠ z : ℝ in 𝓝 y, |z| < 1 / 10 := (continuous_abs.tendsto y).eventually (gt_mem_nhds h)
    filter_upwards [this] with z hz
    have hs : Gen.projmath.atanh z =
        z * (z * z) * Gen.fmath.estrin9 (z * z) (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 9) + z := by
      unfold Gen.projmath.atanh Gen.fmath.atanh_small
      rw [limit_real]
      num_goal
      rw [ite_eq_left hz, Option.getD_some]
    rw [hs, estrin_atanh]
    simp only [hP]
    ring
  refine (hpoly.congr_of_eventuallyEq hev).congr_deriv ?_
  have : 1 - y ^ 2 ≠ 0 := by
    have := abs_lt.mp h
    nlinarith
  field_simp
  ring

/-- Minus the logarithm of `tsfn`. -/
noncomputable def piso (e p : ℝ) : ℝ := artanh (sin p) - e * Gen.projmath.atanh (e * sin p)

/-- What the cut series adds to the scale along the meridian. -/
noncomputable def cut (e phi : ℝ) : ℝ := e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 / (1 - e ^ 2)

theorem x2_cut {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) (phi : ℝ) : 0 ≤ cut e phi ∧ cut e phi ≤ e ^ 22 / (1 - e ^ 2) := by
  have he : 0 < 1 - e ^ 2 := by nlinarith
  unfold cut
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ he.le⟩
  have hs : (e * sin phi) ^ 20 ≤ e ^ 20 := by
    rw [mul_pow]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← (show Even 20 by decide).pow_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  calc e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 ≤ e ^ 2 * 1 * e ^ 20 := by gcongr; exact cos_sq_le_one phi
    _ = e ^ 22 := by ring

theorem x2_tsfn {e p : ℝ} (h : |p| < π / 2) : Gen.projmath.tsfn p (sin p) e = exp (-piso e p) := by
  rw [tsfn_eq h, tan_quarter h, ← exp_add]
  unfold piso
  ring_nf

theorem x2_piso_deriv {e phi : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) (h : |phi| < π / 2) :
    HasDerivAt (piso e) ((1 + cut e phi) * mer e phi / par e phi) phi := by
  have hx : |e * sin phi| < 1 / 10 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one phi)) h1
  have hc := cos_pos' h
  have he : 0 < 1 - e ^ 2 := by nlinarith
  obtain ⟨-, q⟩ := denom_pos h0 (by linarith : e < 1) phi
  have hd := he.trans_le q
  have A := (x2_atanh_deriv hx).comp phi ((hasDerivAt_sin phi).const_mul e)
  have B := (hasDerivAt_artanh (abs_sin_lt_one h)).comp phi (hasDerivAt_sin phi)
  refine (B.sub (A.const_mul e)).congr_deriv ?_
  rw [mul_div_assoc, ← (x2_par_mer h0 (by linarith) h).2.2]
  have h2 : 1 - sin phi ^ 2 = cos phi ^ 2 := by linarith [sin_sq_add_cos_sq phi]
  unfold cut
  generalize hw : (e * sin phi) ^ 20 = w
  rw [h2, mul_pow]
  field_simp
  rw [show cos phi ^ 2 = 1 - sin phi ^ 2 by linarith]
  ring

/-! ## `omerc` -/

open Gen.projections.omerc in
/-- The kernel before the last rotation: `u` along the initial line, `v` across it. -/
theorem x2_omerc_uv (o : Omerc ℝ) (hE : 0 < o.e_coef) (l p : ℝ) (h : |p| < π / 2 - EPS) (b U : ℝ)
    (hb : b = o.b * piso o.ecc p + log o.e_coef)
    (hU : U = o.singam * tanh b - o.cosgam * (1 / cosh b * sin (l * o.b))) (hU1 : U ^ 2 < 1)
    (hc : EPS < |(|U| - 1)|) :
    Omerc.forward o l p = .ok (if o.no_rot = true then
      (o.ar_b * Complex.arg ⟨1 / cosh b * cos (l * o.b), o.singam * (1 / cosh b * sin (l * o.b)) + o.cosgam * tanh b⟩,
        -(o.ar_b * artanh U)) else
      (-(o.ar_b * artanh U) * o.cosrot + (o.ar_b * Complex.arg ⟨1 / cosh b * cos (l * o.b),
          o.singam * (1 / cosh b * sin (l * o.b)) + o.cosgam * tanh b⟩ - o.u_0) * o.sinrot,
        (o.ar_b * Complex.arg ⟨1 / cosh b * cos (l * o.b),
          o.singam * (1 / cosh b * sin (l * o.b)) + o.cosgam * tanh b⟩ - o.u_0) * o.cosrot -
          -(o.ar_b * artanh U) * o.sinrot)) := by
  have eps : (0 : ℝ) < EPS := by unfold EPS; exact (by norm_num : (0 : ℝ) < 1.0e-10)
  have h' : |p| < π / 2 := by linarith
  have near : EPS < |(|p| - π / 2)| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hw : o.e_coef / Gen.projmath.tsfn p (sin p) o.ecc ^ o.b = exp b := by
    rw [x2_tsfn h', ← exp_mul, div_eq_mul_inv, ← exp_neg]
    nth_rewrite 1 [← exp_log hE]
    rw [← exp_add, hb]
    ring_nf
  have hR := cosh_pos b
  have s : 1 / 2 * (exp b - 1 / exp b) = sinh b := by rw [one_div (exp b), ← exp_neg, sinh_eq]; ring
  have t : 1 / 2 * (exp b + 1 / exp b) = cosh b := by rw [one_div (exp b), ← exp_neg, cosh_eq]; ring
  have eU : (sinh b * o.singam - sin (o.b * l) * o.cosgam) / cosh b = U := by
    rw [hU, tanh_eq_sinh_div_cosh, mul_comm l]; field_simp
  have hU2 := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith : U ^ 2 < 1 ^ 2) one_pos.le)
  have eT : 1 / 2 * o.ar_b * log ((1 - U) / (1 + U)) = -(o.ar_b * artanh U) := by
    rw [artanh_eq_half_log ⟨hU2.1.le, hU2.2.le⟩, show (1 - U) / (1 + U) = ((1 + U) / (1 - U))⁻¹ by rw [inv_div], log_inv]
    ring
  have eA : Complex.arg ⟨cos (o.b * l), sinh b * o.cosgam + sin (o.b * l) * o.singam⟩ =
      Complex.arg ⟨1 / cosh b * cos (l * o.b), o.singam * (1 / cosh b * sin (l * o.b)) + o.cosgam * tanh b⟩ := by
    symm
    rw [← Complex.arg_real_mul _ hR]
    congr 1
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm l]
      field_simp
      try ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_comm l, tanh_eq_sinh_div_cosh]
      field_simp
      ring
  unfold Omerc.forward
  num_goal
  rw [ite_eq_left near, hw, s, t, eU, ite_eq_right (not_lt.mpr hc.le)]
  simp only [eT, eA]
  split <;> rfl

open Gen.projections.omerc in
/-- The oblique Mercator frame: `v`, `u` and their derivatives. -/
theorem x2_omerc_frame (o : Omerc ℝ) (hB : 0 < o.b) (hA : 0 < o.ar_b) (hE : 0 < o.e_coef)
    (hg : o.singam ^ 2 + o.cosgam ^ 2 = 1) (h0 : 0 ≤ o.ecc) (h1 : o.ecc < 1 / 10) (lam phi b U : ℝ)
    (h : |phi| < π / 2 - EPS) (hb : b = o.b * piso o.ecc phi + log o.e_coef)
    (hU : U = (o.singam * sinh b - o.cosgam * sin (lam * o.b)) / cosh b) (pole : EPS < 1 - |U|)
    (off : 0 < cos (lam * o.b) ∨ o.cosgam * sinh b + o.singam * sin (lam * o.b) ≠ 0) :
    ∃ V W : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), Omerc.forward o z.1 z.2 = .ok (if o.no_rot = true then
        (W z.1 z.2, V z.1 z.2) else (V z.1 z.2 * o.cosrot + (W z.1 z.2 - o.u_0) * o.sinrot,
          (W z.1 z.2 - o.u_0) * o.cosrot - V z.1 z.2 * o.sinrot))) ∧
      ∃ A B : ℝ, HasDerivAt (fun l => V l phi) A lam ∧ HasDerivAt (fun l => W l phi) B lam ∧
        HasDerivAt (fun p => V lam p) (-(B * ((1 + cut o.ecc phi) * mer o.ecc phi / par o.ecc phi))) phi ∧
        HasDerivAt (fun p => W lam p) (A * ((1 + cut o.ecc phi) * mer o.ecc phi / par o.ecc phi)) phi ∧
        A ^ 2 + B ^ 2 = (o.ar_b * o.b / (par o.ecc phi * (cosh b * √(1 - U ^ 2))) * par o.ecc phi) ^ 2 := by
  have eps : (0 : ℝ) < EPS := by unfold EPS; exact (by norm_num : (0 : ℝ) < 1.0e-10)
  have h' : |phi| < π / 2 := by linarith
  obtain ⟨P, M, -⟩ := x2_par_mer h0 (by linarith : o.ecc < 1) h'
  have hbd : HasDerivAt (fun p => o.b * piso o.ecc p + log o.e_coef)
      (o.b * ((1 + cut o.ecc phi) * mer o.ecc phi / par o.ecc phi)) phi :=
    ((x2_piso_deriv h0 h1 h').const_mul o.b).add_const _
  generalize (1 + cut o.ecc phi) * mer o.ecc phi / par o.ecc phi = Q at hbd ⊢
  obtain ⟨z1, z2, z3⟩ := x2_iso_sphere hbd
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun p => o.b * piso o.ecc p + log o.e_coef := ⟨_, rfl⟩
  have cF : ContinuousAt F phi := by rw [hF]; exact hbd.continuousAt
  have bF : b = F phi := by rw [hb, hF]
  have zF : ∀ p, o.b * piso o.ecc p + log o.e_coef = F p := fun p => by rw [hF]
  simp only [zF] at z1 z2 z3
  rw [bF] at hU off ⊢
  have hR := cosh_pos (F phi)
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ → ℝ, S = fun l p =>
    o.singam * tanh (F p) - o.cosgam * (1 / cosh (F p) * sin (l * o.b)) := ⟨_, rfl⟩
  have sS : U = S lam phi := by
    rw [hU, hS]; simp only [tanh_eq_sinh_div_cosh]; field_simp
  have off' : 0 < 1 / cosh (F phi) * cos (lam * o.b) ∨
      o.singam * (1 / cosh (F phi) * sin (lam * o.b)) + o.cosgam * tanh (F phi) ≠ 0 := by
    rcases off with h | h
    · left; positivity
    · right
      have : o.singam * (1 / cosh (F phi) * sin (lam * o.b)) + o.cosgam * tanh (F phi) =
          1 / cosh (F phi) * (o.cosgam * sinh (F phi) + o.singam * sin (lam * o.b)) := by
        rw [tanh_eq_sinh_div_cosh]; ring
      rw [this]; positivity
  obtain ⟨G, H, s1, -, a1, a2, a3, a4, a5⟩ := x2_rotation (Z := fun p => tanh (F p)) (R := fun p => 1 / cosh (F p))
    (α := o.b) (lam := lam) z1 z2 z3
    (p1 := 1) (p2 := 0) (p3 := 0) (q1 := 0) (q2 := o.singam) (q3 := o.cosgam) (m1 := 0) (m2 := -o.cosgam) (m3 := o.singam)
    (by ring) (by ring) (by ring) (by ring) (by linarith) (by ring) S
    (fun l p => 1 / cosh (F p) * cos (l * o.b))
    (fun l p => o.singam * (1 / cosh (F p) * sin (l * o.b)) + o.cosgam * tanh (F p))
    (fun l p => by rw [hS]; ring) (fun l p => by ring) (fun l p => by ring) off'
  refine ⟨fun l p => -(o.ar_b * artanh (S l p)), fun l p => o.ar_b * Complex.arg ⟨1 / cosh (F p) * cos (l * o.b),
      o.singam * (1 / cosh (F p) * sin (l * o.b)) + o.cosgam * tanh (F p)⟩, ?_, _, _, (a1.const_mul o.ar_b).fun_neg,
    a2.const_mul o.ar_b, ((a3.const_mul o.ar_b).fun_neg).congr_deriv (by ring),
    (a4.const_mul o.ar_b).congr_deriv (by ring), ?_⟩
  · have cF' : ContinuousAt (fun z : ℝ × ℝ => F z.2) (lam, phi) :=
      ContinuousAt.comp (x := (lam, phi)) (g := F) cF continuousAt_snd
    have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 - EPS :=
      (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds h)
    have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), EPS < 1 - |S z.1 z.2| := by
      have e : (fun z : ℝ × ℝ => 1 - |S z.1 z.2|) = fun z => 1 - |(o.singam * sinh (F z.2) -
          o.cosgam * sin (z.1 * o.b)) / cosh (F z.2)| := by
        funext z; rw [hS]; simp only [tanh_eq_sinh_div_cosh]; congr 2; ring
      have c1 : ContinuousAt (fun z : ℝ × ℝ => 1 - |S z.1 z.2|) (lam, phi) := by
        rw [e]
        have hne : cosh (F (lam, phi).2) ≠ 0 := (cosh_pos _).ne'
        fun_prop (disch := assumption)
      exact c1.tendsto.eventually (lt_mem_nhds (by rw [sS] at pole; exact pole))
    filter_upwards [o1, o2] with ⟨l, p⟩ g1 g2
    simp only at g1 g2 ⊢
    have n : |S l p| < 1 := by linarith
    have sq1 : S l p ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (S l p)]
    refine x2_omerc_uv o hE l p g1 (F p) (S l p) (zF p).symm (by rw [hS]) sq1 ?_
    rw [abs_sub_comm, abs_of_pos (by linarith)]; exact g2
  · rw [sS]
    have hs : 0 < 1 - S lam phi ^ 2 := by linarith
    have e : (-(o.ar_b * (o.b * G))) ^ 2 + (o.ar_b * (o.b * H)) ^ 2 = o.ar_b ^ 2 * o.b ^ 2 * (G ^ 2 + H ^ 2) := by ring
    have w2 := sq_sqrt hs.le
    have hw := sqrt_pos.mpr hs
    rw [e, a5]
    generalize √(1 - S lam phi ^ 2) = w at w2 hw ⊢
    rw [← w2]
    field_simp

open Gen.projections.omerc in
/-- **The Hotine oblique Mercator is conformal on the ellipsoid.** `b` is the isometric latitude on the conformal sphere,
`U` the sine of the angular distance to the initial line. Perpendicular images, orientation kept, and a meridian scale
equal to the parallel scale to `e^22 / (1 - e²)` (what the cut series of `atanh` leaves). -/
theorem x2_omerc_conformal (o : Omerc ℝ) (hr : o.no_rot = false) (hB : 0 < o.b) (hA : 0 < o.ar_b) (hE : 0 < o.e_coef)
    (hg : o.singam ^ 2 + o.cosgam ^ 2 = 1) (hrot : o.sinrot ^ 2 + o.cosrot ^ 2 = 1) (h0 : 0 ≤ o.ecc)
    (h1 : o.ecc < 1 / 10) (lam phi b U : ℝ)
    (h : |phi| < π / 2 - EPS) (hb : b = o.b * piso o.ecc phi + log o.e_coef)
    (hU : U = (o.singam * sinh b - o.cosgam * sin (lam * o.b)) / cosh b) (pole : EPS < 1 - |U|)
    (off : 0 < cos (lam * o.b) ∨ o.cosgam * sinh b + o.singam * sin (lam * o.b) ≠ 0) :
    ConformalAt (Omerc.forward o) (par o.ecc phi) (mer o.ecc phi) lam phi
      (o.ar_b * o.b / (par o.ecc phi * (cosh b * √(1 - U ^ 2)))) (cut o.ecc phi) := by
  have eps : (0 : ℝ) < EPS := by unfold EPS; exact (by norm_num : (0 : ℝ) < 1.0e-10)
  obtain ⟨P, M, -⟩ := x2_par_mer h0 (by linarith : o.ecc < 1) (by linarith : |phi| < π / 2)
  obtain ⟨V, W, ev, A, B, a1, a2, a3, a4, a5⟩ := x2_omerc_frame o hB hA hE hg h0 h1 lam phi b U h hb hU pole off
  simp only [hr, Bool.false_eq_true, ite_false] at ev
  have hU1 : 0 < 1 - U ^ 2 := by
    have : |U| < 1 := by linarith
    rw [← sq_abs]; nlinarith [abs_nonneg U]
  refine x2_of_cr (X := fun l p => V l p * o.cosrot + (W l p - o.u_0) * o.sinrot)
    (Y := fun l p => (W l p - o.u_0) * o.cosrot - V l p * o.sinrot) ev
    ((a1.mul_const _).add ((a2.sub_const _).mul_const _)) (((a2.sub_const _).mul_const _).sub (a1.mul_const _))
    (((a3.mul_const _).add ((a4.sub_const _).mul_const _)).congr_deriv (by ring))
    ((((a4.sub_const _).mul_const _).sub (a3.mul_const _)).congr_deriv (by ring))
    P M (by linarith [(x2_cut h0 h1 phi).1]) rfl (by have := cosh_pos b; positivity) ?_
  rw [← a5]
  linear_combination (A ^ 2 + B ^ 2) * hrot

open Gen.projections.omerc in
/-- With `+no_rot` the kernel gives `(u, v)`, along the initial line first: a conformal map once its two coordinates are
exchanged, hence a mirrored one as it is. -/
theorem x2_omerc_no_rot (o : Omerc ℝ) (hr : o.no_rot = true) (hB : 0 < o.b) (hA : 0 < o.ar_b) (hE : 0 < o.e_coef)
    (hg : o.singam ^ 2 + o.cosgam ^ 2 = 1) (h0 : 0 ≤ o.ecc) (h1 : o.ecc < 1 / 10) (lam phi b U : ℝ)
    (h : |phi| < π / 2 - EPS) (hb : b = o.b * piso o.ecc phi + log o.e_coef)
    (hU : U = (o.singam * sinh b - o.cosgam * sin (lam * o.b)) / cosh b) (pole : EPS < 1 - |U|)
    (off : 0 < cos (lam * o.b) ∨ o.cosgam * sinh b + o.singam * sin (lam * o.b) ≠ 0) :
    ConformalAt (fun l p => (Omerc.forward o l p).map Prod.swap) (par o.ecc phi) (mer o.ecc phi) lam phi
      (o.ar_b * o.b / (par o.ecc phi * (cosh b * √(1 - U ^ 2)))) (cut o.ecc phi) := by
  have eps : (0 : ℝ) < EPS := by unfold EPS; exact (by norm_num : (0 : ℝ) < 1.0e-10)
  obtain ⟨P, M, -⟩ := x2_par_mer h0 (by linarith : o.ecc < 1) (by linarith : |phi| < π / 2)
  obtain ⟨V, W, ev, A, B, a1, a2, a3, a4, a5⟩ := x2_omerc_frame o hB hA hE hg h0 h1 lam phi b U h hb hU pole off
  simp only [hr, ite_true] at ev
  have hU1 : 0 < 1 - U ^ 2 := by
    have : |U| < 1 := by linarith
    rw [← sq_abs]; nlinarith [abs_nonneg U]
  exact x2_of_cr (X := V) (Y := W) (ev.mono fun z hz => by rw [hz]; rfl) a1 a2 a3 a4 P M
    (by linarith [(x2_cut h0 h1 phi).1]) rfl (by have := cosh_pos b; positivity) a5

/-! ## `gstmerc` -/

theorem x2_artanh_neg (x : ℝ) : artanh (-x) = -artanh x := by
  unfold artanh
  rw [show (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ by rw [inv_div]; ring, sqrt_inv, log_inv]

theorem x2_arctan_arg {c d : ℝ} (hc : 0 < c) : arctan (d / c) = Complex.arg ⟨c, d⟩ := by
  have h1 : tan (Complex.arg ⟨c, d⟩) = d / c := Complex.tan_arg ⟨c, d⟩
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < (⟨c, d⟩ : ℂ).re from hc)))
  rw [← h1, arctan_tan h2.1 h2.2]

open Gen.projections.ellip in
/-- **The Gauss-Schreiber transverse Mercator (`gstmerc`, La Réunion) is conformal on the ellipsoid**, on the side of the
central meridian where the cosine of the reduced longitude is positive. `b` is the isometric latitude on the conformal
sphere; the scale grows with the distance to the central meridian as `1 / √(cosh² b - sin² (n1 lam))`. -/
theorem x2_gstmerc_conformal (o : Gstmerc ℝ) (hn1 : 0 < o.n1) (hn2 : 0 < o.n2) (h0 : 0 ≤ o.e) (h1 : o.e < 1 / 10)
    (lam phi b : ℝ) (h : |phi| < π / 2) (hb : b = o.c - o.n1 * piso o.e (-phi)) (hl : 0 < cos (lam * o.n1)) :
    ConformalAt (Gstmerc.forward o) (par o.e phi) (mer o.e phi) lam phi
      (o.n2 * o.n1 / (par o.e phi * √(cosh b ^ 2 - sin (lam * o.n1) ^ 2))) (cut o.e phi) := by
  obtain ⟨P, M, -⟩ := x2_par_mer h0 (by linarith : o.e < 1) h
  have even : (1 + cut o.e (-phi)) * mer o.e (-phi) / par o.e (-phi) = (1 + cut o.e phi) * mer o.e phi / par o.e phi := by
    unfold cut mer par
    rw [sin_neg, cos_neg, mul_neg, neg_sq, (show Even 20 by decide).neg_pow]
  have hbd : HasDerivAt (fun p => o.c - o.n1 * piso o.e (-p))
      (o.n1 * ((1 + cut o.e phi) * mer o.e phi / par o.e phi)) phi := by
    have := (x2_piso_deriv h0 h1 (show |-phi| < π / 2 by rwa [abs_neg])).comp phi (hasDerivAt_neg phi)
    rw [even] at this
    exact ((this.const_mul o.n1).const_sub o.c).congr_deriv (by ring)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 + cut o.e phi) * mer o.e phi / par o.e phi := ⟨_, rfl⟩
  rw [← hQ] at hbd
  obtain ⟨z1, z2, z3⟩ := x2_iso_sphere hbd
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun p => o.c - o.n1 * piso o.e (-p) := ⟨_, rfl⟩
  have bF : b = F phi := by rw [hb, hF]
  have zF : ∀ p, o.c - o.n1 * piso o.e (-p) = F p := fun p => by rw [hF]
  simp only [zF] at z1 z2 z3
  rw [bF]
  have hR := cosh_pos (F phi)
  obtain ⟨G, H, s1, -, a1, a2, a3, a4, a5⟩ := x2_rotation (Z := fun p => tanh (F p)) (R := fun p => 1 / cosh (F p))
    (α := o.n1) (lam := lam) z1 z2 z3
    (p1 := 1) (p2 := 0) (p3 := 0) (q1 := 0) (q2 := 0) (q3 := 1) (m1 := 0) (m2 := -1) (m3 := 0)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (fun l p => -(sin (l * o.n1) / cosh (F p)))
    (fun l p => 1 / cosh (F p) * cos (l * o.n1)) (fun l p => tanh (F p))
    (fun l p => by ring) (fun l p => by ring) (fun l p => by ring) (Or.inl (by positivity))
  simp only [x2_artanh_neg] at a1 a3
  have hrad : cosh (F phi) ^ 2 - sin (lam * o.n1) ^ 2 = cosh (F phi) ^ 2 * (1 - (-(sin (lam * o.n1) / cosh (F phi))) ^ 2) := by
    field_simp
  have hs : 0 < 1 - (-(sin (lam * o.n1) / cosh (F phi))) ^ 2 := by linarith
  refine x2_of_cr (X := fun l p => -(o.n2 * -artanh (sin (l * o.n1) / cosh (F p))))
    (Y := fun l p => o.ys + o.n2 * Complex.arg ⟨1 / cosh (F p) * cos (l * o.n1), tanh (F p)⟩) ?_
    (a1.const_mul o.n2).fun_neg ((a2.const_mul o.n2).const_add _) (q := Q)
    ((a3.const_mul o.n2).fun_neg.congr_deriv (by ring))
    (((a4.const_mul o.n2).const_add _).congr_deriv (by ring)) P M (by linarith [(x2_cut h0 h1 phi).1]) hQ ?_ ?_
  · have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 :=
      (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds h)
    have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), 0 < cos (z.1 * o.n1) :=
      ((continuous_cos.comp (continuous_fst.mul continuous_const)).tendsto (lam, phi)).eventually (lt_mem_nhds hl)
    filter_upwards [o1, o2] with ⟨l, p⟩ g1 g2
    simp only at g1 g2 ⊢
    have hc := cosh_pos (F p)
    have ls : o.c + o.n1 * log (Gen.projmath.tsfn (-p) (-sin p) o.e) = F p := by
      rw [← sin_neg, x2_tsfn (by rwa [abs_neg]), log_exp, ← zF]; ring
    obtain ⟨s, hs⟩ : ∃ s, s = sin (l * o.n1) / cosh (F p) := ⟨_, rfl⟩
    have s2 : s ^ 2 < 1 := by
      have : cosh (F p) ^ 2 ≥ 1 := one_le_pow₀ (one_le_cosh _)
      rw [hs, div_pow, div_lt_one (by positivity)]
      nlinarith [sin_sq_add_cos_sq (l * o.n1)]
    have s3 := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith : s ^ 2 < 1 ^ 2) one_pos.le)
    have ts : log (Gen.projmath.tsfn (-arcsin s) (-s) 0) = artanh s := by
      have e : -s = sin (-arcsin s) := by rw [sin_neg, sin_arcsin s3.1.le s3.2.le]
      rw [e, x2_tsfn (by
        rw [abs_neg]; exact abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr s3.1, arcsin_lt_pi_div_two.mpr s3.2⟩), log_exp]
      unfold piso
      rw [← e, x2_artanh_neg]
      ring
    have ar : arctan (sinh (F p) / cos (l * o.n1)) = Complex.arg ⟨1 / cosh (F p) * cos (l * o.n1), tanh (F p)⟩ := by
      rw [← x2_arctan_arg (by positivity), tanh_eq_sinh_div_cosh]
      congr 1
      field_simp
    unfold Gstmerc.forward
    num_goal
    rw [ls, mul_comm o.n1 l, ← hs, ts, ar, mul_neg, neg_neg]
  · rw [hrad]; positivity
  · have e : (-(o.n2 * (o.n1 * G))) ^ 2 + (o.n2 * (o.n1 * H)) ^ 2 = o.n2 ^ 2 * o.n1 ^ 2 * (G ^ 2 + H ^ 2) := by ring
    have w2 := sq_sqrt hs.le
    have hw := sqrt_pos.mpr hs
    rw [e, a5, hrad, sqrt_mul (sq_nonneg _), sqrt_sq hR.le]
    generalize √(1 - (-(sin (lam * o.n1) / cosh (F phi))) ^ 2) = w at w2 hw ⊢
    rw [← w2]
    field_simp

end ProjModel.X2Transverse
