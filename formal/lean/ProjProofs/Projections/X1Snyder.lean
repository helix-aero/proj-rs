import ProjProofs.LemmasA
import ProjModel.Gen.projections.polyhedral.s01

/-! # Snyder's polyhedral map (`isea`, `ivea`, `tsea`, `dsea`): one triangle of the sphere on one triangle of the plane -/

namespace ProjModel.X1Snyder

open Real Set Filter ProjModel.LotA Gen.projections Gen.projections.polyhedral

theorem x1_arg {C D : ℝ → ℝ} {c d t : ℝ} (hC : HasDerivAt C c t) (hD : HasDerivAt D d t) (h : 0 < C t ∨ D t ≠ 0) :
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

/-- The side `BC` seen from `A` in the direction `t`: `P` and `Q t` are the products of its plane's normal `n` with `A` and with
that direction. -/
noncomputable def Q (n1 n2 t : ℝ) : ℝ := n1 * cos t + n2 * sin t

noncomputable def rho (P n1 n2 t : ℝ) : ℝ := √(P ^ 2 + Q n1 n2 t ^ 2)

theorem x1_rho {P n1 n2 : ℝ} (hP : 0 < P) (t : ℝ) : 0 < rho P n1 n2 t ∧ rho P n1 n2 t ^ 2 = P ^ 2 + Q n1 n2 t ^ 2 ∧ |Q n1 n2 t| < rho P n1 n2 t := by
  have h : 0 < P ^ 2 + Q n1 n2 t ^ 2 := by positivity
  refine ⟨sqrt_pos.mpr h, sq_sqrt h.le, ?_⟩
  unfold rho
  rw [← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hP])

theorem x1_dQ (n1 n2 t : ℝ) : HasDerivAt (Q n1 n2) (n2 * cos t - n1 * sin t) t := by
  have d := ((hasDerivAt_cos t).const_mul n1).add ((hasDerivAt_sin t).const_mul n2)
  refine HasDerivAt.congr_deriv (f := Q n1 n2) d ?_
  ring

theorem x1_drho {P n1 n2 : ℝ} (hP : 0 < P) (t : ℝ) :
    HasDerivAt (rho P n1 n2) (Q n1 n2 t * (n2 * cos t - n1 * sin t) * (rho P n1 n2 t)⁻¹) t := by
  have h : 0 < P ^ 2 + Q n1 n2 t ^ 2 := by positivity
  have d := (((x1_dQ n1 n2 t).pow 2).const_add (P ^ 2)).sqrt h.ne'
  refine HasDerivAt.congr_deriv (f := rho P n1 n2) d ?_
  have := (x1_rho (n1 := n1) (n2 := n2) hP t).1
  unfold rho at *
  push_cast
  simp only [Pi.pow_apply]
  field_simp

/-- Half the area of the triangle `A`, `(p1, p2, p3)`, `D`, where `D` is the point of the side `BC` in the direction `t`, with the
sign `e` of its turn. -/
noncomputable def half (e P n1 n2 p1 p2 p3 t : ℝ) : ℝ :=
  Complex.arg ⟨(1 + p3) * (rho P n1 n2 t - Q n1 n2 t) + P * (p1 * cos t + p2 * sin t), e * (P * (p1 * sin t - p2 * cos t))⟩

/-- The area swept from `A` when the direction turns: `1 - cos (A D)` for each radian. -/
theorem x1_swept {e P n1 n2 p1 p2 p3 t : ℝ} (he : e ^ 2 = 1) (hP : 0 < P) (u : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) (on : P * p3 + p1 * n1 + p2 * n2 = 0)
    (h : 0 < (1 + p3) * (rho P n1 n2 t - Q n1 n2 t) + P * (p1 * cos t + p2 * sin t) ∨ e * (P * (p1 * sin t - p2 * cos t)) ≠ 0) :
    HasDerivAt (half e P n1 n2 p1 p2 p3) (e * ((1 + Q n1 n2 t * (rho P n1 n2 t)⁻¹) / 2)) t := by
  obtain ⟨r0, r2, -⟩ := x1_rho (n1 := n1) (n2 := n2) hP t
  have d1 := (((x1_drho (n1 := n1) (n2 := n2) hP t).sub (x1_dQ n1 n2 t)).const_mul (1 + p3)).add
    ((((hasDerivAt_cos t).const_mul p1).add ((hasDerivAt_sin t).const_mul p2)).const_mul P)
  have d2 := ((((hasDerivAt_sin t).const_mul p1).sub ((hasDerivAt_cos t).const_mul p2)).const_mul P).const_mul e
  have d := x1_arg d1 d2 h
  refine HasDerivAt.congr_deriv (f := half e P n1 n2 p1 p2 p3) d ?_
  have cs := sin_sq_add_cos_sq t
  have hq : Q n1 n2 t = n1 * cos t + n2 * sin t := rfl
  simp only [Pi.add_apply, Pi.sub_apply]
  have den : 0 < ((1 + p3) * (rho P n1 n2 t - Q n1 n2 t) + P * (p1 * cos t + p2 * sin t)) ^ 2 + (e * (P * (p1 * sin t - p2 * cos t))) ^ 2 := by
    rcases h with h | h
    · positivity
    · have := sq_pos_of_ne_zero h; positivity
  generalize rho P n1 n2 t = ρ at *
  generalize Q n1 n2 t = q at *
  have g1 : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ r0.ne'
  generalize ρ⁻¹ = g at *
  obtain ⟨A, hA⟩ : ∃ A, A = P * (p1 * cos t + p2 * sin t) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = P * (p1 * sin t - p2 * cos t) := ⟨_, rfl⟩
  have k1 : A ^ 2 + B ^ 2 = (1 + p3) * (ρ - q) * ((ρ + q) * (1 - p3)) := by
    rw [hA, hB]
    linear_combination (P ^ 2 * (p1 ^ 2 + p2 ^ 2)) * cs + P ^ 2 * u - (1 - p3 ^ 2) * r2
  have k2 : B * (n2 * cos t - n1 * sin t) - q * A = P ^ 2 * p3 := by
    rw [hA, hB, hq]
    linear_combination (-P * (p1 * n1 + p2 * n2)) * cs - P * on
  rw [← hA, ← hB] at den ⊢
  rw [div_eq_iff den.ne', show P * (p1 * -sin t + p2 * cos t) = -B by rw [hB]; ring, show P * (p1 * cos t - p2 * -sin t) = A by rw [hA]; ring]
  generalize n2 * cos t - n1 * sin t = q' at *
  have k3 : 2 * (A + (ρ + q) * (1 - p3) + B * q' * g) = (1 + q * g) * (2 * ρ - 2 * p3 * q + 2 * A) := by
    linear_combination (2 * g) * k2 - (2 * p3 * g) * r2 + (2 * p3 * ρ - 2 * q) * g1
  linear_combination (e * (1 + p3) * (ρ - q) / 2) * k3 + (e / 2 * (1 - q * g)) * k1 - (e / 2 * (1 + q * g) * B ^ 2) * he
    - (e * B * (1 + p3) * q') * g1

/-- The two parts of the triangle, on the two sides of the direction, make the whole. -/
theorem x1_parts {S C c1 c2 c3 t : ℝ} (hS : 0 < S) (h2 : 0 < c2) (ub : S ^ 2 + C ^ 2 = 1) (uc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1)
    (t0 : 0 < t) (t1 : t < π) (inside : 0 < c2 * cos t - c1 * sin t) :
    half 1 (S * c2) (-(C * c2)) (C * c1 - S * c3) S 0 C t + half (-1) (S * c2) (-(C * c2)) (C * c1 - S * c3) c1 c2 c3 t =
      Complex.arg ⟨1 + C + (S * c1 + C * c3) + c3, S * c2⟩ := by
  have hP : 0 < S * c2 := mul_pos hS h2
  have hC : -1 < C := by nlinarith [sq_pos_of_pos hS]
  have st := sin_pos_of_pos_of_lt_pi t0 t1
  have ins : ∀ x, 0 ≤ x → x ≤ t → 0 < c2 * cos x - c1 * sin x := fun x a b => by
    have e : (c2 * cos x - c1 * sin x) * sin t = (c2 * cos t - c1 * sin t) * sin x + c2 * sin (t - x) := by
      rw [sin_sub]; ring
    have s1 := sin_nonneg_of_nonneg_of_le_pi a (by linarith)
    have s2 := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t - x by linarith) (by linarith)
    refine pos_of_mul_pos_left (b := sin t) ?_ st.le
    rw [e]
    rcases eq_or_lt_of_le a with z | z
    · rw [← z, sub_zero, sin_zero]; nlinarith
    · have := mul_pos inside (sin_pos_of_pos_of_lt_pi z (by linarith)); nlinarith
  have d : ∀ x, 0 ≤ x → x ≤ t → HasDerivAt (fun x => half 1 (S * c2) (-(C * c2)) (C * c1 - S * c3) S 0 C x +
      half (-1) (S * c2) (-(C * c2)) (C * c1 - S * c3) c1 c2 c3 x) 0 x := fun x a b => by
    have rq := x1_rho (n1 := -(C * c2)) (n2 := C * c1 - S * c3) hP x
    have w : 0 < rho (S * c2) (-(C * c2)) (C * c1 - S * c3) x - Q (-(C * c2)) (C * c1 - S * c3) x := by
      have := (abs_lt.mp rq.2.2).2; linarith
    have d1 := x1_swept (e := 1) (P := S * c2) (n1 := -(C * c2)) (n2 := C * c1 - S * c3) (p1 := S) (p2 := 0) (p3 := C) (t := x)
      (by norm_num) hP (by linarith) (by ring) (by
        rcases eq_or_lt_of_le a with z | z
        · left
          rw [← z] at w ⊢
          rw [cos_zero, sin_zero]
          have := mul_pos (show 0 < 1 + C by linarith) w
          have := mul_pos hP hS
          linarith
        · right
          have := mul_pos hP (mul_pos hS (sin_pos_of_pos_of_lt_pi z (by linarith)))
          rw [zero_mul, sub_zero, one_mul]; exact this.ne')
    have d2 := x1_swept (e := -1) (P := S * c2) (n1 := -(C * c2)) (n2 := C * c1 - S * c3) (p1 := c1) (p2 := c2) (p3 := c3) (t := x)
      (by norm_num) hP uc (by ring) (by
        right
        have := mul_pos hP (ins x a b)
        intro z; linarith)
    exact (d1.add d2).congr_deriv (by ring)
  have c := constant_of_has_deriv_right_zero (a := 0) (b := t) (fun x hx => (d x hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => (d x hx.1 hx.2.le).hasDerivWithinAt) t ⟨t0.le, le_rfl⟩
  beta_reduce at c
  rw [c]
  have q0 : Q (-(C * c2)) (C * c1 - S * c3) 0 = -(C * c2) := by unfold Q; rw [cos_zero, sin_zero]; ring
  have r0 : rho (S * c2) (-(C * c2)) (C * c1 - S * c3) 0 = c2 := by
    unfold rho
    rw [q0, show (S * c2) ^ 2 + (-(C * c2)) ^ 2 = c2 ^ 2 by linear_combination c2 ^ 2 * ub, sqrt_sq h2.le]
  unfold half
  rw [q0, r0, cos_zero, sin_zero]
  have e1 : Complex.arg ⟨(1 + C) * (c2 - -(C * c2)) + S * c2 * (S * 1 + 0 * 0), 1 * (S * c2 * (S * 0 - 0 * 1))⟩ = 0 := by
    rw [Complex.arg_eq_zero_iff]
    refine ⟨?_, by simp⟩
    show 0 ≤ (1 + C) * (c2 - -(C * c2)) + S * c2 * (S * 1 + 0 * 0)
    have : (1 + C) * (c2 - -(C * c2)) + S * c2 * (S * 1 + 0 * 0) = c2 * ((1 + C) ^ 2 + S ^ 2) := by ring
    rw [this]; positivity
  have e2 : (⟨(1 + c3) * (c2 - -(C * c2)) + S * c2 * (c1 * 1 + c2 * 0), -1 * (S * c2 * (c1 * 0 - c2 * 1))⟩ : ℂ) =
      (c2 : ℂ) * ⟨1 + C + (S * c1 + C * c3) + c3, S * c2⟩ := by
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]; ring
    · rw [Complex.im_ofReal_mul]; ring
  rw [e1, e2, Complex.arg_real_mul _ h2, zero_add]

theorem x1_length (x y z : ℝ) : length #[x, y, z] = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  show √(√(x ^ 2 + y ^ 2) ^ 2 + z ^ 2) = _
  rw [sq_sqrt (by positivity)]

theorem x1_unit {k x y z r : ℝ} (hk : 0 < k) (hr : 0 < r) (h : x ^ 2 + y ^ 2 + z ^ 2 = r ^ 2) :
    polyhedral.normalize #[k * x, k * y, k * z] = #[x * r⁻¹, y * r⁻¹, z * r⁻¹] := by
  have l : length #[k * x, k * y, k * z] = k * r := by
    rw [x1_length, show (k * x) ^ 2 + (k * y) ^ 2 + (k * z) ^ 2 = (k * r) ^ 2 by linear_combination k ^ 2 * h, sqrt_sq (by positivity)]
  unfold polyhedral.normalize
  simp only [l, num_eq, lit0, lit1, (mul_pos hk hr).ne', ite_false]
  show #[k * x * (1 / (k * r)), k * y * (1 / (k * r)), k * z * (1 / (k * r))] = _
  have : ∀ v, k * v * (1 / (k * r)) = v * r⁻¹ := fun v => by field_simp
  rw [this, this, this]

theorem x1_apart {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : vector_difference #[0, 0, 1] #[x, y, z] = √(1 - z) * (√2)⁻¹ := by
  have z1 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have l1 : length (sub #[0, 0, 1] #[x, y, z]) = √(2 * (1 - z)) := by
    show length #[0 - x, 0 - y, 1 - z] = _
    rw [x1_length]; congr 1; linear_combination h
  have l2 : length (add #[0, 0, 1] #[x, y, z]) = √(2 * (1 + z)) := by
    show length #[0 + x, 0 + y, 1 + z] = _
    rw [x1_length]; congr 1; linear_combination h
  have z2 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
  unfold vector_difference
  simp only [l1, l2, num_hypot]
  rw [sq_sqrt (by linarith), sq_sqrt (by linarith), show 2 * (1 - z) + 2 * (1 + z) = 2 ^ 2 by ring, sqrt_sq (by norm_num),
    sqrt_mul (by norm_num)]
  have r2 : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have r0 : √(2 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  linear_combination √(1 - z) * r2

private theorem x1_i0 {α : Type} [Inhabited α] (x y z : α) : Rs.idx #[x, y, z] 0 = x ∧ Rs.idx #[x, y, z] 1 = y ∧ Rs.idx #[x, y, z] 2 = z := ⟨rfl, rfl, rfl⟩

private theorem x1_dots (a b c x y z : ℝ) : dot #[a, b, c] #[x, y, z] = a * x + b * y + c * z := rfl

/-- The part of the height of the triangle, from `A` to the side `BC`. -/
noncomputable def depth (P n1 n2 r t : ℝ) : ℝ := √(1 - cos r) * (√(1 + Q n1 n2 t * (rho P n1 n2 t)⁻¹))⁻¹

theorem x1_flip {x y : ℝ} (h : 0 < y) : Complex.arg ⟨x, -y⟩ = -Complex.arg ⟨x, y⟩ := by
  have := Complex.arg_conj (⟨x, y⟩ : ℂ)
  rwa [ite_eq_right fun e => h.ne' (Complex.arg_eq_pi_iff.mp e).2] at this

theorem x1_closed {S C c1 c2 c3 r t : ℝ} (x0 y0 x1 y1 x2 y2 : ℝ) (hS : 0 < S) (h2 : 0 < c2) (ub : S ^ 2 + C ^ 2 = 1)
    (uc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (t0 : 0 < t) (t1 : t < π) (inside : 0 < c2 * cos t - c1 * sin t) (r0 : 0 < r) (r1 : r < π)
    {h E u v : ℝ} (eh : h = depth (S * c2) (-(C * c2)) (C * c1 - S * c3) r t) (eE : E = Complex.arg ⟨1 + C + (S * c1 + C * c3) + c3, S * c2⟩)
    (eu : u = half (-1) (S * c2) (-(C * c2)) (C * c1 - S * c3) c1 c2 c3 t) (ev : v = half 1 (S * c2) (-(C * c2)) (C * c1 - S * c3) S 0 C t) :
    sph_area #[0, 0, 1] #[S, 0, C] #[c1, c2, c3] = 2 * E ∧
    snyder_fwd #[sin r * cos t, sin r * sin t, cos r] #[#[0, 0, 1], #[S, 0, C], #[c1, c2, c3]] #[#[x0, y0], #[x1, y1], #[x2, y2]] =
      #[(1 - h) * x0 + h / (2 * E) * (2 * u) * x1 + h / (2 * E) * (2 * v) * x2,
        (1 - h) * y0 + h / (2 * E) * (2 * u) * y1 + h / (2 * E) * (2 * v) * y2] ∧
    snyder_fwd #[sin r * cos t, sin r * sin t, cos r] #[#[0, 0, 1], #[c1, c2, c3], #[S, 0, C]] #[#[x0, y0], #[x2, y2], #[x1, y1]] =
      #[(1 - h) * x0 + h / (2 * E) * (2 * u) * x1 + h / (2 * E) * (2 * v) * x2,
        (1 - h) * y0 + h / (2 * E) * (2 * u) * y1 + h / (2 * E) * (2 * v) * y2] := by
  have hP : 0 < S * c2 := mul_pos hS h2
  have sr := sin_pos_of_pos_of_lt_pi r0 r1
  have st := sin_pos_of_pos_of_lt_pi t0 t1
  have cr : cos r < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl r1.le r0; rwa [cos_zero] at this
  have cs := sin_sq_add_cos_sq t
  have csr := sin_sq_add_cos_sq r
  obtain ⟨g0, g2, gq⟩ := x1_rho (n1 := -(C * c2)) (n2 := C * c1 - S * c3) hP t
  have gq := abs_lt.mp gq
  have hQ : Q (-(C * c2)) (C * c1 - S * c3) t = -(C * c2) * cos t + (C * c1 - S * c3) * sin t := rfl
  unfold depth at eh
  unfold half at eu ev
  generalize hρ : rho (S * c2) (-(C * c2)) (C * c1 - S * c3) t = ρ at *
  generalize hq : Q (-(C * c2)) (C * c1 - S * c3) t = q at *
  have l0 : 0 < √(2 * (1 - cos r)) := sqrt_pos.mpr (by linarith)
  have z1 : polyhedral.normalize (sub #[sin r * cos t, sin r * sin t, cos r] #[0, 0, 1]) =
      #[sin r * cos t * (√(2 * (1 - cos r)))⁻¹, sin r * sin t * (√(2 * (1 - cos r)))⁻¹, (cos r - 1) * (√(2 * (1 - cos r)))⁻¹] := by
    have := x1_unit (k := 1) (x := sin r * cos t) (y := sin r * sin t) (z := cos r - 1) one_pos l0 (by
      rw [sq_sqrt (by linarith)]; linear_combination sin r ^ 2 * cs + csr)
    rw [one_mul, one_mul, one_mul] at this
    rw [← this]
    show polyhedral.normalize #[sin r * cos t - 0, sin r * sin t - 0, cos r - 1] = _
    rw [sub_zero, sub_zero]
  have z2 : polyhedral.normalize (quadruple #[0, 0, 1] #[sin r * cos t * (√(2 * (1 - cos r)))⁻¹, sin r * sin t * (√(2 * (1 - cos r)))⁻¹, (cos r - 1) * (√(2 * (1 - cos r)))⁻¹]
      #[S, 0, C] #[c1, c2, c3]) = #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] := by
    rw [← x1_unit (k := sin r * (√(2 * (1 - cos r)))⁻¹) (by positivity) g0 (by rw [g2]; linear_combination (S * c2) ^ 2 * cs)]
    generalize (√(2 * (1 - cos r)))⁻¹ = m
    congr 1
    show #[sin r * cos t * m * (0 * (0 * c3 - C * c2) + 0 * (C * c1 - S * c3) + 1 * (S * c2 - 0 * c1)) -
        0 * (sin r * cos t * m * (0 * c3 - C * c2) + sin r * sin t * m * (C * c1 - S * c3) + (cos r - 1) * m * (S * c2 - 0 * c1)),
      sin r * sin t * m * (0 * (0 * c3 - C * c2) + 0 * (C * c1 - S * c3) + 1 * (S * c2 - 0 * c1)) -
        0 * (sin r * cos t * m * (0 * c3 - C * c2) + sin r * sin t * m * (C * c1 - S * c3) + (cos r - 1) * m * (S * c2 - 0 * c1)),
      (cos r - 1) * m * (0 * (0 * c3 - C * c2) + 0 * (C * c1 - S * c3) + 1 * (S * c2 - 0 * c1)) -
        1 * (sin r * cos t * m * (0 * c3 - C * c2) + sin r * sin t * m * (C * c1 - S * c3) + (cos r - 1) * m * (S * c2 - 0 * c1))] = _
    rw [hQ]
    congr 1
    refine List.cons_eq_cons.mpr ⟨by ring, List.cons_eq_cons.mpr ⟨by ring, List.cons_eq_cons.mpr ⟨by ring, rfl⟩⟩⟩
  have side : 0 < dot #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] #[S, 0, C] +
      dot #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] #[c1, c2, c3] := by
    rw [x1_dots, x1_dots]
    have g := inv_pos.mpr g0
    have w : 0 < 1 + (S * c1 + C * c3) := by nlinarith [sq_nonneg (S + c1), sq_nonneg (C + c3), sq_pos_of_pos h2]
    have k : (S * c2 * cos t * S + S * c2 * sin t * 0 + -q * C + (S * c2 * cos t * c1 + S * c2 * sin t * c2 + -q * c3)) =
        ((c2 * cos t - c1 * sin t) + S * sin t) * (1 + (S * c1 + C * c3)) := by
      rw [hQ]
      linear_combination (c2 * cos t - c1 * sin t) * ub + S * sin t * uc
    have : 0 < ((c2 * cos t - c1 * sin t) + S * sin t) * (1 + (S * c1 + C * c3)) * ρ⁻¹ := by positivity
    rw [← k] at this
    linarith
  have z3 : polyhedral.normalize (quadruple #[0, 0, 1] #[sin r * cos t * (√(2 * (1 - cos r)))⁻¹, sin r * sin t * (√(2 * (1 - cos r)))⁻¹, (cos r - 1) * (√(2 * (1 - cos r)))⁻¹]
      #[c1, c2, c3] #[S, 0, C]) = #[-(S * c2 * cos t) * ρ⁻¹, -(S * c2 * sin t) * ρ⁻¹, q * ρ⁻¹] := by
    rw [← x1_unit (k := sin r * (√(2 * (1 - cos r)))⁻¹) (by positivity) g0 (by rw [g2]; linear_combination (S * c2) ^ 2 * cs)]
    generalize (√(2 * (1 - cos r)))⁻¹ = m
    congr 1
    show #[sin r * cos t * m * (0 * (c2 * C - c3 * 0) + 0 * (c3 * S - c1 * C) + 1 * (c1 * 0 - c2 * S)) -
        0 * (sin r * cos t * m * (c2 * C - c3 * 0) + sin r * sin t * m * (c3 * S - c1 * C) + (cos r - 1) * m * (c1 * 0 - c2 * S)),
      sin r * sin t * m * (0 * (c2 * C - c3 * 0) + 0 * (c3 * S - c1 * C) + 1 * (c1 * 0 - c2 * S)) -
        0 * (sin r * cos t * m * (c2 * C - c3 * 0) + sin r * sin t * m * (c3 * S - c1 * C) + (cos r - 1) * m * (c1 * 0 - c2 * S)),
      (cos r - 1) * m * (0 * (c2 * C - c3 * 0) + 0 * (c3 * S - c1 * C) + 1 * (c1 * 0 - c2 * S)) -
        1 * (sin r * cos t * m * (c2 * C - c3 * 0) + sin r * sin t * m * (c3 * S - c1 * C) + (cos r - 1) * m * (c1 * 0 - c2 * S))] = _
    rw [hQ]
    congr 1
    refine List.cons_eq_cons.mpr ⟨by ring, List.cons_eq_cons.mpr ⟨by ring, List.cons_eq_cons.mpr ⟨by ring, rfl⟩⟩⟩
  have back : #[-(-(S * c2 * cos t) * ρ⁻¹), -(-(S * c2 * sin t) * ρ⁻¹), -(q * ρ⁻¹)] = #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] := by
    rw [neg_mul, neg_mul, neg_neg, neg_neg, neg_mul]
  have side' : dot #[-(S * c2 * cos t) * ρ⁻¹, -(S * c2 * sin t) * ρ⁻¹, q * ρ⁻¹] #[c1, c2, c3] +
      dot #[-(S * c2 * cos t) * ρ⁻¹, -(S * c2 * sin t) * ρ⁻¹, q * ρ⁻¹] #[S, 0, C] < 0 := by
    rw [x1_dots, x1_dots] at side ⊢; linarith
  have d1 : vector_difference #[0, 0, 1] #[sin r * cos t, sin r * sin t, cos r] = √(1 - cos r) * (√2)⁻¹ :=
    x1_apart (by linear_combination sin r ^ 2 * cs + csr)
  have gg : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ g0.ne'
  have d2 : vector_difference #[0, 0, 1] #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] = √(1 + q * ρ⁻¹) * (√2)⁻¹ := by
    rw [x1_apart, show 1 - -q * ρ⁻¹ = 1 + q * ρ⁻¹ by ring]
    linear_combination (S * c2 * ρ⁻¹) ^ 2 * cs - ρ⁻¹ ^ 2 * g2 + (ρ * ρ⁻¹ + 1) * gg
  have a1 : sph_area #[0, 0, 1] #[S, 0, C] #[c1, c2, c3] = 2 * E := by
    show (2.0 : ℝ) * Complex.arg ⟨1.0 + (0 * S + 0 * 0 + 1 * C) + (S * c1 + 0 * c2 + C * c3) + (c1 * 0 + c2 * 0 + c3 * 1),
      0 * (0 * c3 - C * c2) + 0 * (C * c1 - S * c3) + 1 * (S * c2 - 0 * c1)⟩ = _
    rw [eE, lit2, lit1]
    congr 3 <;> ring
  have scale : ∀ m n x y : ℝ, x = ρ⁻¹ * m → y = ρ⁻¹ * n → Complex.arg ⟨x, y⟩ = Complex.arg ⟨m, n⟩ := fun m n x y h h' => by
    rw [← Complex.arg_real_mul ⟨m, n⟩ (inv_pos.mpr g0)]
    congr 1
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]; exact h
    · rw [Complex.im_ofReal_mul]; exact h'
  have a2 : sph_area #[0, 0, 1] #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] #[c1, c2, c3] = 2 * u := by
    show (2.0 : ℝ) * Complex.arg ⟨1.0 + (0 * (S * c2 * cos t * ρ⁻¹) + 0 * (S * c2 * sin t * ρ⁻¹) + 1 * (-q * ρ⁻¹)) +
        (S * c2 * cos t * ρ⁻¹ * c1 + S * c2 * sin t * ρ⁻¹ * c2 + -q * ρ⁻¹ * c3) + (c1 * 0 + c2 * 0 + c3 * 1),
      0 * (S * c2 * sin t * ρ⁻¹ * c3 - -q * ρ⁻¹ * c2) + 0 * (-q * ρ⁻¹ * c1 - S * c2 * cos t * ρ⁻¹ * c3) +
        1 * (S * c2 * cos t * ρ⁻¹ * c2 - S * c2 * sin t * ρ⁻¹ * c1)⟩ = _
    rw [eu, lit2, lit1]
    congr 1
    refine scale _ _ _ _ ?_ ?_
    · linear_combination (-(1 + c3)) * gg
    · ring
  have a3 : sph_area #[0, 0, 1] #[S, 0, C] #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] = 2 * v := by
    show (2.0 : ℝ) * Complex.arg ⟨1.0 + (0 * S + 0 * 0 + 1 * C) +
        (S * (S * c2 * cos t * ρ⁻¹) + 0 * (S * c2 * sin t * ρ⁻¹) + C * (-q * ρ⁻¹)) + (S * c2 * cos t * ρ⁻¹ * 0 + S * c2 * sin t * ρ⁻¹ * 0 + -q * ρ⁻¹ * 1),
      0 * (0 * (-q * ρ⁻¹) - C * (S * c2 * sin t * ρ⁻¹)) + 0 * (C * (S * c2 * cos t * ρ⁻¹) - S * (-q * ρ⁻¹)) +
        1 * (S * (S * c2 * sin t * ρ⁻¹) - 0 * (S * c2 * cos t * ρ⁻¹))⟩ = _
    rw [ev, lit2, lit1]
    congr 1
    refine scale _ _ _ _ ?_ ?_
    · linear_combination (-(1 + C)) * gg
    · ring
  have turn' : ∀ {x y z x' y' z' : ℝ}, 0 < x * y' - y * x' → sph_area #[0, 0, 1] #[x', y', z'] #[x, y, z] = -sph_area #[0, 0, 1] #[x, y, z] #[x', y', z'] := fun {x y z x' y' z'} h => by
    show (2.0 : ℝ) * Complex.arg ⟨1.0 + (0 * x' + 0 * y' + 1 * z') + (x' * x + y' * y + z' * z) + (x * 0 + y * 0 + z * 1),
        0 * (y' * z - z' * y) + 0 * (z' * x - x' * z) + 1 * (x' * y - y' * x)⟩ =
      -((2.0 : ℝ) * Complex.arg ⟨1.0 + (0 * x + 0 * y + 1 * z) + (x * x' + y * y' + z * z') + (x' * 0 + y' * 0 + z' * 1),
        0 * (y * z' - z * y') + 0 * (z * x' - x * z') + 1 * (x * y' - y * x')⟩)
    rw [← mul_neg, ← x1_flip (by linarith)]
    congr 3 <;> ring
  have b1 : sph_area #[0, 0, 1] #[c1, c2, c3] #[S, 0, C] = -(2 * E) := by rw [turn' (by linarith), a1]
  have b2 : sph_area #[0, 0, 1] #[c1, c2, c3] #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] = -(2 * u) := by
    rw [turn', a2]
    have : 0 < S * c2 * ρ⁻¹ * (c2 * cos t - c1 * sin t) := by have := inv_pos.mpr g0; positivity
    linarith
  have b3 : sph_area #[0, 0, 1] #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] #[S, 0, C] = -(2 * v) := by
    rw [turn', a3]
    have : 0 < S * (S * c2 * ρ⁻¹ * sin t) := by have := inv_pos.mpr g0; positivity
    linarith
  refine ⟨a1, ?_⟩
  have hh : √(1 - cos r) * (√2)⁻¹ / (√(1 + q * ρ⁻¹) * (√2)⁻¹) = h := by
    rw [mul_div_mul_right _ _ (inv_ne_zero (sqrt_pos.mpr (by norm_num)).ne'), eh, div_eq_mul_inv]
  constructor
  · unfold snyder_fwd
    simp only [(x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2, z1, z2, lit0, not_lt.mpr side.le, ite_false, d1, d2, a1, a2, a3, hh, lit1]
    rfl
  · unfold snyder_fwd
    simp only [(x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2, z1, z3, lit0, side', ite_true, back, d1, d2, b1, b2, b3, hh, lit1]
    show #[(1 - h) * x0 + h / -(2 * E) * -(2 * v) * x2 + h / -(2 * E) * -(2 * u) * x1,
      (1 - h) * y0 + h / -(2 * E) * -(2 * v) * y2 + h / -(2 * E) * -(2 * u) * y1] = _
    rw [div_neg, neg_mul_neg, neg_mul_neg, add_right_comm, add_right_comm ((1 - h) * y0)]

private theorem x1_subs (a b c x y z : ℝ) : sub #[a, b, c] #[x, y, z] = #[a - x, b - y, c - z] := rfl

private theorem x1_adds (a b c x y z : ℝ) : add #[a, b, c] #[x, y, z] = #[a + x, b + y, c + z] := rfl

private theorem x1_scales (a b c k : ℝ) : scale #[a, b, c] k = #[a * k, b * k, c * k] := rfl

/-- The turn of the sphere whose rows are `p`, `q` and `p × q`. -/
noncomputable def turn (p1 p2 p3 q1 q2 q3 : ℝ) : Array (Array ℝ) :=
  #[#[p1, p2, p3], #[q1, q2, q3], #[p2 * q3 - p3 * q2, p3 * q1 - p1 * q3, p1 * q2 - p2 * q1]]

theorem x1_turn {p1 p2 p3 q1 q2 q3 : ℝ} (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1)
    (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) :
    let R := fun v => mat_vec (turn p1 p2 p3 q1 q2 q3) v
    (∀ x y z x' y' z', dot (R #[x, y, z]) (R #[x', y', z']) = dot #[x, y, z] #[x', y', z']) ∧
      ∀ x y z x' y' z', cross (R #[x, y, z]) (R #[x', y', z']) = R (cross #[x, y, z] #[x', y', z']) := by
  intro R
  obtain ⟨m1, e1⟩ : ∃ m, m = p2 * q3 - p3 * q2 := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ m, m = p3 * q1 - p1 * q3 := ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ m, m = p1 * q2 - p2 * q1 := ⟨_, rfl⟩
  have hR : ∀ x y z, R #[x, y, z] = #[p1 * x + p2 * y + p3 * z, q1 * x + q2 * y + q3 * z, m1 * x + m2 * y + m3 * z] := fun x y z => by
    rw [e1, e2, e3]; rfl
  have ext3 : ∀ {x y z x' y' z' : ℝ}, x = x' → y = y' → z = z' → #[x, y, z] = #[x', y', z'] := fun h h' h'' => by rw [h, h', h'']
  have c11 : p1 ^ 2 + q1 ^ 2 + m1 ^ 2 = 1 := by
    rw [e1]; linear_combination (p2 ^ 2 + p3 ^ 2) * hq + (1 - q1 ^ 2) * hp - (p2 * q2 + p3 * q3 - p1 * q1) * hpq
  have c22 : p2 ^ 2 + q2 ^ 2 + m2 ^ 2 = 1 := by
    rw [e2]; linear_combination (p3 ^ 2 + p1 ^ 2) * hq + (1 - q2 ^ 2) * hp - (p3 * q3 + p1 * q1 - p2 * q2) * hpq
  have c33 : p3 ^ 2 + q3 ^ 2 + m3 ^ 2 = 1 := by
    rw [e3]; linear_combination (p1 ^ 2 + p2 ^ 2) * hq + (1 - q3 ^ 2) * hp - (p1 * q1 + p2 * q2 - p3 * q3) * hpq
  have c12 : p1 * p2 + q1 * q2 + m1 * m2 = 0 := by
    rw [e1, e2]; linear_combination (p2 * q1 + p1 * q2) * hpq - p1 * p2 * hq - q1 * q2 * hp
  have c23 : p2 * p3 + q2 * q3 + m2 * m3 = 0 := by
    rw [e2, e3]; linear_combination (p3 * q2 + p2 * q3) * hpq - p2 * p3 * hq - q2 * q3 * hp
  have c31 : p3 * p1 + q3 * q1 + m3 * m1 = 0 := by
    rw [e3, e1]; linear_combination (p1 * q3 + p3 * q1) * hpq - p3 * p1 * hq - q3 * q1 * hp
  have hdot : ∀ x y z x' y' z', dot (R #[x, y, z]) (R #[x', y', z']) = dot #[x, y, z] #[x', y', z'] := fun x y z x' y' z' => by
    rw [hR, hR, x1_dots, x1_dots]
    linear_combination x * x' * c11 + y * y' * c22 + z * z' * c33 + (x * y' + y * x') * c12 + (y * z' + z * y') * c23 + (z * x' + x * z') * c31
  have hcross : ∀ x y z x' y' z', cross (R #[x, y, z]) (R #[x', y', z']) = R (cross #[x, y, z] #[x', y', z']) := fun x y z x' y' z' => by
    rw [show cross #[x, y, z] #[x', y', z'] = #[y * z' - z * y', z * x' - x * z', x * y' - y * x'] from rfl, hR, hR, hR]
    have k1 : q2 * m3 - q3 * m2 = p1 := by rw [e2, e3]; linear_combination p1 * hq - q1 * hpq
    have k2 : q3 * m1 - q1 * m3 = p2 := by rw [e1, e3]; linear_combination p2 * hq - q2 * hpq
    have k3 : q1 * m2 - q2 * m1 = p3 := by rw [e1, e2]; linear_combination p3 * hq - q3 * hpq
    have l1 : m2 * p3 - m3 * p2 = q1 := by rw [e2, e3]; linear_combination q1 * hp - p1 * hpq
    have l2 : m3 * p1 - m1 * p3 = q2 := by rw [e1, e3]; linear_combination q2 * hp - p2 * hpq
    have l3 : m1 * p2 - m2 * p1 = q3 := by rw [e1, e2]; linear_combination q3 * hp - p3 * hpq
    refine ext3 ?_ ?_ ?_
    · show (q1 * x + q2 * y + q3 * z) * (m1 * x' + m2 * y' + m3 * z') - (m1 * x + m2 * y + m3 * z) * (q1 * x' + q2 * y' + q3 * z') = _
      linear_combination (y * z' - z * y') * k1 + (z * x' - x * z') * k2 + (x * y' - y * x') * k3
    · show (m1 * x + m2 * y + m3 * z) * (p1 * x' + p2 * y' + p3 * z') - (p1 * x + p2 * y + p3 * z) * (m1 * x' + m2 * y' + m3 * z') = _
      linear_combination (y * z' - z * y') * l1 + (z * x' - x * z') * l2 + (x * y' - y * x') * l3
    · show (p1 * x + p2 * y + p3 * z) * (q1 * x' + q2 * y' + q3 * z') - (q1 * x + q2 * y + q3 * z) * (p1 * x' + p2 * y' + p3 * z') = _
      linear_combination (z * y' - y * z') * e1 + (x * z' - z * x') * e2 + (y * x' - x * y') * e3
  exact ⟨hdot, hcross⟩

theorem x1_turn_area {p1 p2 p3 q1 q2 q3 : ℝ} (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1)
    (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (x y z x' y' z' x'' y'' z'' : ℝ) :
    let R := fun v => mat_vec (turn p1 p2 p3 q1 q2 q3) v
    sph_area (R #[x, y, z]) (R #[x', y', z']) (R #[x'', y'', z'']) = sph_area #[x, y, z] #[x', y', z'] #[x'', y'', z''] := by
  intro R
  obtain ⟨hdot, hcross⟩ := x1_turn hp hq hpq
  unfold sph_area triple
  simp only [R, hcross, hdot, show cross #[x', y', z'] #[x'', y'', z''] = #[y' * z'' - z' * y'', z' * x'' - x' * z'', x' * y'' - y' * x''] from rfl]

theorem x1_polar {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hy : 0 < y) :
    (0 < arccos z ∧ arccos z < π) ∧ (0 < Complex.arg ⟨x, y⟩ ∧ Complex.arg ⟨x, y⟩ < π) ∧ cos (arccos z) = z ∧
      sin (arccos z) * cos (Complex.arg ⟨x, y⟩) = x ∧ sin (arccos z) * sin (Complex.arg ⟨x, y⟩) = y := by
  have z1 : z < 1 := by nlinarith [sq_nonneg x, sq_pos_of_pos hy]
  have z2 : -1 < z := by nlinarith [sq_nonneg x, sq_pos_of_pos hy]
  have ne : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => hy.ne' (congrArg Complex.im h)
  have n : ‖(⟨x, y⟩ : ℂ)‖ = sin (arccos z) := by
    rw [sin_arccos, Complex.norm_def, Complex.normSq_mk]; congr 1; linear_combination h
  have n0 : ‖(⟨x, y⟩ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr ne
  refine ⟨⟨arccos_pos.mpr z1, lt_of_le_of_ne (arccos_le_pi _) fun e => ?_⟩, ⟨?_, ?_⟩, cos_arccos z2.le z1.le, ?_, ?_⟩
  · rw [arccos_eq_pi] at e; linarith
  · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hy.le) fun h => hy.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  · exact lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hy.ne' (Complex.arg_eq_pi_iff.mp h).2
  · rw [← n, Complex.cos_arg ne]; exact mul_div_cancel₀ _ n0
  · rw [← n, Complex.sin_arg]; exact mul_div_cancel₀ _ n0

/-- **The solid may be turned.** Snyder's formula for a triangle gives the same point of the plane when a rotation of the
sphere moves the triangle and the place together, so what is said of a triangle that stands at the pole is true of every triangle. -/
theorem _root_.ProjModel.Gen.projections.polyhedral.x1_snyder_turned {p1 p2 p3 q1 q2 q3 : ℝ} (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1)
    (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (v1 v2 v3 a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) (face : Array (Array ℝ)) :
    let R := fun v => mat_vec (turn p1 p2 p3 q1 q2 q3) v
    snyder_fwd (R #[v1, v2, v3]) #[R #[a1, a2, a3], R #[b1, b2, b3], R #[c1, c2, c3]] face =
      snyder_fwd #[v1, v2, v3] #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]] face := by
  intro R
  obtain ⟨m1, e1⟩ : ∃ m, m = p2 * q3 - p3 * q2 := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ m, m = p3 * q1 - p1 * q3 := ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ m, m = p1 * q2 - p2 * q1 := ⟨_, rfl⟩
  have hR : ∀ x y z, R #[x, y, z] = #[p1 * x + p2 * y + p3 * z, q1 * x + q2 * y + q3 * z, m1 * x + m2 * y + m3 * z] := fun x y z => by
    rw [e1, e2, e3]; rfl
  have ext3 : ∀ {x y z x' y' z' : ℝ}, x = x' → y = y' → z = z' → #[x, y, z] = #[x', y', z'] := fun h h' h'' => by rw [h, h', h'']
  have hdot : ∀ x y z x' y' z' : ℝ, dot (R #[x, y, z]) (R #[x', y', z']) = dot #[x, y, z] #[x', y', z'] := (x1_turn hp hq hpq).1
  have hcross : ∀ x y z x' y' z' : ℝ, cross (R #[x, y, z]) (R #[x', y', z']) = R (cross #[x, y, z] #[x', y', z']) := (x1_turn hp hq hpq).2
  have hsub : ∀ x y z x' y' z', sub (R #[x, y, z]) (R #[x', y', z']) = R (sub #[x, y, z] #[x', y', z']) := fun x y z x' y' z' => by
    rw [x1_subs, hR, hR, hR, x1_subs]
    exact ext3 (by ring) (by ring) (by ring)
  have hadd : ∀ x y z x' y' z', add (R #[x, y, z]) (R #[x', y', z']) = R (add #[x, y, z] #[x', y', z']) := fun x y z x' y' z' => by
    rw [x1_adds, hR, hR, hR, x1_adds]
    exact ext3 (by ring) (by ring) (by ring)
  have hscale : ∀ x y z k, scale (R #[x, y, z]) k = R (scale #[x, y, z] k) := fun x y z k => by
    rw [x1_scales, hR, hR, x1_scales]
    exact ext3 (by ring) (by ring) (by ring)
  have hlen : ∀ x y z, length (R #[x, y, z]) = length #[x, y, z] := fun x y z => by
    have := hdot x y z x y z
    rw [hR, x1_dots, x1_dots] at this
    rw [hR, x1_length, x1_length]
    congr 1
    linear_combination this
  have hnorm : ∀ x y z, polyhedral.normalize (R #[x, y, z]) = R (polyhedral.normalize #[x, y, z]) := fun x y z => by
    unfold polyhedral.normalize
    simp only [hlen, x1_scales, hscale]
    split <;> rfl
  have tri : ∀ x y z : ℝ, ∃ x' y' z' : ℝ, polyhedral.normalize #[x, y, z] = #[x', y', z'] := fun x y z => by
    unfold polyhedral.normalize
    simp only
    split
    · exact ⟨x, y, z, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  have harea : ∀ x y z x' y' z' x'' y'' z'', sph_area (R #[x, y, z]) (R #[x', y', z']) (R #[x'', y'', z'']) = sph_area #[x, y, z] #[x', y', z'] #[x'', y'', z''] :=
    fun x y z x' y' z' x'' y'' z'' => by
    unfold sph_area triple
    simp only [hcross, hdot, show cross #[x', y', z'] #[x'', y'', z''] = #[y' * z'' - z' * y'', z' * x'' - x' * z'', x' * y'' - y' * x''] from rfl]
  have hvd : ∀ x y z x' y' z', vector_difference (R #[x, y, z]) (R #[x', y', z']) = vector_difference #[x, y, z] #[x', y', z'] := fun x y z x' y' z' => by
    unfold vector_difference
    simp only [hsub, hadd, x1_subs,
      x1_adds, hlen]
  have hquad : ∀ x y z, quadruple (R #[a1, a2, a3]) (R #[x, y, z]) (R #[b1, b2, b3]) (R #[c1, c2, c3]) = R (quadruple #[a1, a2, a3] #[x, y, z] #[b1, b2, b3] #[c1, c2, c3]) :=
    fun x y z => by
    unfold quadruple
    simp only [hcross, show cross #[b1, b2, b3] #[c1, c2, c3] = #[b2 * c3 - b3 * c2, b3 * c1 - b1 * c3, b1 * c2 - b2 * c1] from rfl, hdot, hscale, x1_scales]
    exact hsub _ _ _ _ _ _
  obtain ⟨z1, z2, z3, hz⟩ := tri (v1 - a1) (v2 - a2) (v3 - a3)
  have hz' : polyhedral.normalize (sub #[v1, v2, v3] #[a1, a2, a3]) = #[z1, z2, z3] := hz
  have hz'' : polyhedral.normalize (sub (R #[v1, v2, v3]) (R #[a1, a2, a3])) = R #[z1, z2, z3] := by
    rw [hsub, ← hz']; exact hnorm _ _ _
  obtain ⟨w1, w2, w3, hw⟩ := tri (Rs.idx (quadruple #[a1, a2, a3] #[z1, z2, z3] #[b1, b2, b3] #[c1, c2, c3]) 0)
    (Rs.idx (quadruple #[a1, a2, a3] #[z1, z2, z3] #[b1, b2, b3] #[c1, c2, c3]) 1) (Rs.idx (quadruple #[a1, a2, a3] #[z1, z2, z3] #[b1, b2, b3] #[c1, c2, c3]) 2)
  have hw' : polyhedral.normalize (quadruple #[a1, a2, a3] #[z1, z2, z3] #[b1, b2, b3] #[c1, c2, c3]) = #[w1, w2, w3] := hw
  have hw'' : polyhedral.normalize (quadruple (R #[a1, a2, a3]) (R #[z1, z2, z3]) (R #[b1, b2, b3]) (R #[c1, c2, c3])) = R #[w1, w2, w3] := by
    rw [hquad, ← hw']; exact hnorm _ _ _
  have hneg : #[-(Rs.idx (R #[w1, w2, w3]) 0), -(Rs.idx (R #[w1, w2, w3]) 1), -(Rs.idx (R #[w1, w2, w3]) 2)] = R #[-w1, -w2, -w3] := by
    rw [hR, hR, (x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2]
    exact ext3 (by ring) (by ring) (by ring)
  unfold snyder_fwd
  simp only [(x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2, hz', hz'', hw', hw'', hdot, hneg]
  split <;> simp only [hvd, harea]

noncomputable def lift (P n1 n2 t : ℝ) : ℝ := (√(1 + Q n1 n2 t * (rho P n1 n2 t)⁻¹))⁻¹

theorem x1_dlift {P n1 n2 : ℝ} (hP : 0 < P) (t : ℝ) : 0 < 1 + Q n1 n2 t * (rho P n1 n2 t)⁻¹ ∧
    lift P n1 n2 t ^ 2 * (1 + Q n1 n2 t * (rho P n1 n2 t)⁻¹) = 1 ∧ ∃ k, HasDerivAt (lift P n1 n2) k t := by
  obtain ⟨g0, -, gq⟩ := x1_rho (n1 := n1) (n2 := n2) hP t
  have K0 : 0 < 1 + Q n1 n2 t * (rho P n1 n2 t)⁻¹ := by
    have := mul_lt_mul_of_pos_right (abs_lt.mp gq).1 (inv_pos.mpr g0)
    rw [neg_mul, mul_inv_cancel₀ g0.ne'] at this; linarith
  refine ⟨K0, ?_, _, (((((x1_dQ n1 n2 t).mul ((x1_drho (n1 := n1) (n2 := n2) hP t).inv g0.ne')).const_add 1).sqrt K0.ne').inv (sqrt_pos.mpr K0).ne')⟩
  unfold lift
  rw [inv_pow, sq_sqrt K0.le, inv_mul_cancel₀ K0.ne']

/-- One coordinate of the map along a curve of the sphere, seen in the frame of the triangle: `w3` is the cosine of the distance to
`A`, `t` the direction. -/
theorem x1_along {k u v w t : ℝ → ℝ} {k' K E w' t' s : ℝ} (hk : HasDerivAt k k' (t s)) (hu : HasDerivAt u (-1 * (K / 2)) (t s))
    (hv : HasDerivAt v (1 * (K / 2)) (t s)) (hw : HasDerivAt w w' s) (ht : HasDerivAt t t' s) (w1 : w s < 1) (E0 : 0 < E) (a0 a1 a2 : ℝ) :
    HasDerivAt (fun s => (1 - √(1 - w s) * k (t s)) * a0 + √(1 - w s) * k (t s) / (2 * E) * (2 * u (t s)) * a1 +
        √(1 - w s) * k (t s) / (2 * E) * (2 * v (t s)) * a2)
      ((-w' / (2 * √(1 - w s)) * k (t s) + √(1 - w s) * (k' * t')) * (-a0 + u (t s) / E * a1 + v (t s) / E * a2) +
        √(1 - w s) * k (t s) * (K / 2) / E * (a2 - a1) * t') s := by
  have dh := ((hw.const_sub 1).sqrt (by linarith : (1 - w s) ≠ 0)).mul (hk.comp s ht)
  have du := hu.comp s ht
  have dv := hv.comp s ht
  have r0 : √(1 - w s) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  refine ((((dh.const_sub 1).mul_const a0).add (((dh.div_const (2 * E)).mul (du.const_mul 2)).mul_const a1)).add
      (((dh.div_const (2 * E)).mul (dv.const_mul 2)).mul_const a2)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp
  ring

theorem x1_jac {q K k k' E v tl tp wl wp c : ℝ} (x0 y0 x1 y1 x2 y2 : ℝ) (q0 : q ≠ 0) (E0 : E ≠ 0) (kk : k ^ 2 * K = 1) (hc : wp * tl - wl * tp = c) :
    ((-wl / (2 * q) * k + q * (k' * tl)) * (-x0 + (E - v) / E * x1 + v / E * x2) + q * k * (K / 2) / E * (x2 - x1) * tl) *
        ((-wp / (2 * q) * k + q * (k' * tp)) * (-y0 + (E - v) / E * y1 + v / E * y2) + q * k * (K / 2) / E * (y2 - y1) * tp) -
      ((-wp / (2 * q) * k + q * (k' * tp)) * (-x0 + (E - v) / E * x1 + v / E * x2) + q * k * (K / 2) / E * (x2 - x1) * tp) *
        ((-wl / (2 * q) * k + q * (k' * tl)) * (-y0 + (E - v) / E * y1 + v / E * y2) + q * k * (K / 2) / E * (y2 - y1) * tl) =
      ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2 / (2 * E) * c := by
  have e : (E - v) / E = 1 - v / E := by field_simp
  rw [e]
  have e3 : (-wl / (2 * q) * k + q * (k' * tl)) * tp - (-wp / (2 * q) * k + q * (k' * tp)) * tl = k * c / (2 * q) := by
    rw [← hc]; field_simp; ring
  generalize -wl / (2 * q) * k + q * (k' * tl) = Hl at *
  generalize -wp / (2 * q) * k + q * (k' * tp) = Hp at *
  generalize v / E = m
  have e4 : (Hl * tp - Hp * tl) * (q * k * (K / 2) / E) = c / (4 * E) := by
    rw [e3]; field_simp; linear_combination (4 * c) * kk
  rw [show ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2 / (2 * E) * c = c / (4 * E) * ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) by
    field_simp; ring, ← e4]
  ring

theorem x1_key {p1 p2 p3 q1 q2 q3 m1 m2 m3 l p w1 w2 : ℝ} (e1 : m1 = p2 * q3 - p3 * q2)
    (e2 : m2 = p3 * q1 - p1 * q3) (e3 : m3 = p1 * q2 - p2 * q1) (hm : m1 ^ 2 + m2 ^ 2 + m3 ^ 2 = 1)
    (hw1 : w1 = p1 * (cos p * cos l) + p2 * (cos p * sin l) + p3 * sin p) (hw2 : w2 = q1 * (cos p * cos l) + q2 * (cos p * sin l) + q3 * sin p)
    (unit : w1 ^ 2 + w2 ^ 2 + (m1 * (cos p * cos l) + m2 * (cos p * sin l) + m3 * sin p) ^ 2 = 1) :
    (m3 * cos p - sin p * (m1 * cos l + m2 * sin l)) * (w1 * (cos p * (q2 * cos l - q1 * sin l)) - w2 * (cos p * (p2 * cos l - p1 * sin l))) -
        cos p * (m2 * cos l - m1 * sin l) * (w1 * (q3 * cos p - sin p * (q1 * cos l + q2 * sin l)) - w2 * (p3 * cos p - sin p * (p1 * cos l + p2 * sin l))) =
        cos p * (w1 ^ 2 + w2 ^ 2) := by
  have sl := sin_sq_add_cos_sq l
  have sp := sin_sq_add_cos_sq p
  have j1 : w1 * (cos p * (q2 * cos l - q1 * sin l)) - w2 * (cos p * (p2 * cos l - p1 * sin l)) = cos p * (m3 * cos p - sin p * (m1 * cos l + m2 * sin l)) := by
    rw [hw1, hw2, e1, e2, e3]
    linear_combination (cos p ^ 2 * (p1 * q2 - p2 * q1)) * sl
  have j2 : w1 * (q3 * cos p - sin p * (q1 * cos l + q2 * sin l)) - w2 * (p3 * cos p - sin p * (p1 * cos l + p2 * sin l)) = -(m2 * cos l - m1 * sin l) := by
    rw [hw1, hw2, e1, e2]
    linear_combination ((p1 * q3 - p3 * q1) * cos l + (p2 * q3 - p3 * q2) * sin l) * sp
  have j3 : w1 ^ 2 + w2 ^ 2 = (m3 * cos p - sin p * (m1 * cos l + m2 * sin l)) ^ 2 + (m2 * cos l - m1 * sin l) ^ 2 := by
    linear_combination unit - ((m1 * cos l + m2 * sin l) ^ 2 + m3 ^ 2) * sp - (m1 ^ 2 + m2 ^ 2) * sl - hm
  rw [j1, j2, j3]; ring

/-- The place of longitude `l` and latitude `p`. -/
noncomputable def place (l p : ℝ) : Array ℝ := #[cos p * cos l, cos p * sin l, sin p]

theorem x1_frame {p1 p2 p3 q1 q2 q3 m1 m2 m3 b1 b2 b3 c1 c2 c3 l p : ℝ} (x0 y0 x1 y1 x2 y2 : ℝ) (e1 : m1 = p2 * q3 - p3 * q2)
    (e2 : m2 = p3 * q1 - p1 * q3) (e3 : m3 = p1 * q2 - p2 * q1) (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1)
    (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1)
    (b0 : q1 * b1 + q2 * b2 + q3 * b3 = 0) (bS : 0 < p1 * b1 + p2 * b2 + p3 * b3) (cq : 0 < q1 * c1 + q2 * c2 + q3 * c3)
    (cp : 0 < cos p) (g1 : 0 < q1 * (cos p * cos l) + q2 * (cos p * sin l) + q3 * sin p)
    (g2 : 0 < (q1 * c1 + q2 * c2 + q3 * c3) * (p1 * (cos p * cos l) + p2 * (cos p * sin l) + p3 * sin p) -
      (p1 * c1 + p2 * c2 + p3 * c3) * (q1 * (cos p * cos l) + q2 * (cos p * sin l) + q3 * sin p)) :
    ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ g : ℝ × ℝ in nhds (l, p), snyder_fwd (place g.1 g.2) #[#[m1, m2, m3], #[b1, b2, b3], #[c1, c2, c3]]
        #[#[x0, y0], #[x1, y1], #[x2, y2]] = #[X g.1 g.2, Y g.1 g.2] ∧
        snyder_fwd (place g.1 g.2) #[#[m1, m2, m3], #[c1, c2, c3], #[b1, b2, b3]] #[#[x0, y0], #[x2, y2], #[x1, y1]] = #[X g.1 g.2, Y g.1 g.2]) ∧
      0 < sph_area #[m1, m2, m3] #[b1, b2, b3] #[c1, c2, c3] ∧ ∃ xl xp yl yp, HasDerivAt (fun l => X l p) xl l ∧ HasDerivAt (fun p => X l p) xp p ∧
        HasDerivAt (fun l => Y l p) yl l ∧ HasDerivAt (fun p => Y l p) yp p ∧
        xl * yp - xp * yl = ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2 / sph_area #[m1, m2, m3] #[b1, b2, b3] #[c1, c2, c3] * cos p := by
  obtain ⟨S, hS⟩ : ∃ S, S = p1 * b1 + p2 * b2 + p3 * b3 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = m1 * b1 + m2 * b2 + m3 * b3 := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d, d = p1 * c1 + p2 * c2 + p3 * c3 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, d = q1 * c1 + q2 * c2 + q3 * c3 := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d, d = m1 * c1 + m2 * c2 + m3 * c3 := ⟨_, rfl⟩
  rw [← hd1, ← hd2] at g2
  rw [← hS] at bS
  rw [← hd2] at cq
  have hR : ∀ x y z, mat_vec (turn p1 p2 p3 q1 q2 q3) #[x, y, z] = #[p1 * x + p2 * y + p3 * z, q1 * x + q2 * y + q3 * z, m1 * x + m2 * y + m3 * z] :=
    fun x y z => by rw [e1, e2, e3]; rfl
  have norm : ∀ x y z, (p1 * x + p2 * y + p3 * z) ^ 2 + (q1 * x + q2 * y + q3 * z) ^ 2 + (m1 * x + m2 * y + m3 * z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := fun x y z => by
    have := (x1_turn hp hq hpq).1 x y z x y z
    simp only [hR, x1_dots] at this
    linear_combination this
  have ub : S ^ 2 + C ^ 2 = 1 := by
    have := norm b1 b2 b3
    rw [b0, ← hS, ← hC, hb] at this; linear_combination this
  have uc : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 = 1 := by
    have := norm c1 c2 c3
    rwa [← hd1, ← hd2, ← hd3, hc] at this
  have hm : m1 ^ 2 + m2 ^ 2 + m3 ^ 2 = 1 := by
    rw [e1, e2, e3]; linear_combination (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) * hp + hq - (p1 * q1 + p2 * q2 + p3 * q3) * hpq
  have turned : ∀ x y z, snyder_fwd #[x, y, z] #[#[m1, m2, m3], #[b1, b2, b3], #[c1, c2, c3]] #[#[x0, y0], #[x1, y1], #[x2, y2]] =
      snyder_fwd #[p1 * x + p2 * y + p3 * z, q1 * x + q2 * y + q3 * z, m1 * x + m2 * y + m3 * z] #[#[0, 0, 1], #[S, 0, C], #[d1, d2, d3]]
        #[#[x0, y0], #[x1, y1], #[x2, y2]] := fun x y z => by
    have := x1_snyder_turned hp hq hpq x y z m1 m2 m3 b1 b2 b3 c1 c2 c3 #[#[x0, y0], #[x1, y1], #[x2, y2]]
    simp only [hR] at this
    rw [← this, b0, ← hS, ← hC, ← hd1, ← hd2, ← hd3, show p1 * m1 + p2 * m2 + p3 * m3 = 0 by rw [e1, e2, e3]; ring,
      show q1 * m1 + q2 * m2 + q3 * m3 = 0 by rw [e1, e2, e3]; ring, show m1 * m1 + m2 * m2 + m3 * m3 = 1 by linear_combination hm]
  have turned' : ∀ x y z, snyder_fwd #[x, y, z] #[#[m1, m2, m3], #[c1, c2, c3], #[b1, b2, b3]] #[#[x0, y0], #[x2, y2], #[x1, y1]] =
      snyder_fwd #[p1 * x + p2 * y + p3 * z, q1 * x + q2 * y + q3 * z, m1 * x + m2 * y + m3 * z] #[#[0, 0, 1], #[d1, d2, d3], #[S, 0, C]]
        #[#[x0, y0], #[x2, y2], #[x1, y1]] := fun x y z => by
    have := x1_snyder_turned hp hq hpq x y z m1 m2 m3 c1 c2 c3 b1 b2 b3 #[#[x0, y0], #[x2, y2], #[x1, y1]]
    simp only [hR] at this
    rw [← this, b0, ← hS, ← hC, ← hd1, ← hd2, ← hd3, show p1 * m1 + p2 * m2 + p3 * m3 = 0 by rw [e1, e2, e3]; ring,
      show q1 * m1 + q2 * m2 + q3 * m3 = 0 by rw [e1, e2, e3]; ring, show m1 * m1 + m2 * m2 + m3 * m3 = 1 by linear_combination hm]
  have areas : sph_area #[m1, m2, m3] #[b1, b2, b3] #[c1, c2, c3] = sph_area #[0, 0, 1] #[S, 0, C] #[d1, d2, d3] := by
    have := x1_turn_area hp hq hpq m1 m2 m3 b1 b2 b3 c1 c2 c3
    simp only [hR] at this
    rw [← this, b0, ← hS, ← hC, ← hd1, ← hd2, ← hd3, show p1 * m1 + p2 * m2 + p3 * m3 = 0 by rw [e1, e2, e3]; ring,
      show q1 * m1 + q2 * m2 + q3 * m3 = 0 by rw [e1, e2, e3]; ring, show m1 * m1 + m2 * m2 + m3 * m3 = 1 by linear_combination hm]
  have hP : 0 < S * d2 := mul_pos bS cq
  obtain ⟨E, eE⟩ : ∃ E, E = Complex.arg ⟨1 + C + (S * d1 + C * d3) + d3, S * d2⟩ := ⟨_, rfl⟩
  have E0 : 0 < E := by
    rw [eE]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hP.le) fun h => hP.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  set w1 : ℝ → ℝ → ℝ := fun l p => p1 * (cos p * cos l) + p2 * (cos p * sin l) + p3 * sin p with hw1
  set w2 : ℝ → ℝ → ℝ := fun l p => q1 * (cos p * cos l) + q2 * (cos p * sin l) + q3 * sin p with hw2
  set w3 : ℝ → ℝ → ℝ := fun l p => m1 * (cos p * cos l) + m2 * (cos p * sin l) + m3 * sin p with hw3
  set t : ℝ → ℝ → ℝ := fun l p => Complex.arg ⟨w1 l p, w2 l p⟩ with ht
  have unit : ∀ l p, w1 l p ^ 2 + w2 l p ^ 2 + w3 l p ^ 2 = 1 := fun l p => by
    simp only [hw1, hw2, hw3]
    rw [norm]; linear_combination cos p ^ 2 * sin_sq_add_cos_sq l + sin_sq_add_cos_sq p
  set k := lift (S * d2) (-(C * d2)) (C * d1 - S * d3) with hk
  set u := half (-1) (S * d2) (-(C * d2)) (C * d1 - S * d3) d1 d2 d3 with hu
  set v := half 1 (S * d2) (-(C * d2)) (C * d1 - S * d3) S 0 C with hv
  have ins : ∀ l p, 0 < w2 l p → 0 < d2 * w1 l p - d1 * w2 l p → 0 < d2 * cos (t l p) - d1 * sin (t l p) := fun l p h h' => by
    obtain ⟨a, -, -, e, e'⟩ := x1_polar (unit l p) h
    have s0 := sin_pos_of_pos_of_lt_pi a.1 a.2
    have e : sin (arccos (w3 l p)) * cos (t l p) = w1 l p := e
    have e' : sin (arccos (w3 l p)) * sin (t l p) = w2 l p := e'
    refine pos_of_mul_pos_left (b := sin (arccos (w3 l p))) ?_ s0.le
    rw [show (d2 * cos (t l p) - d1 * sin (t l p)) * sin (arccos (w3 l p)) = d2 * w1 l p - d1 * w2 l p by linear_combination d2 * e - d1 * e']
    exact h'
  have closed := fun l p (h : 0 < w2 l p) (h' : 0 < d2 * w1 l p - d1 * w2 l p) =>
    x1_closed (r := arccos (w3 l p)) (t := t l p) (h := √(1 - w3 l p) * k (t l p)) x0 y0 x1 y1 x2 y2 bS cq ub uc (x1_polar (unit l p) h).2.1.1
      (x1_polar (unit l p) h).2.1.2 (ins l p h h') (x1_polar (unit l p) h).1.1 (x1_polar (unit l p) h).1.2
      (by unfold depth; rw [(x1_polar (unit l p) h).2.2.1]; rfl) eE rfl rfl
  have g1' : 0 < w2 l p := g1
  have g2' : 0 < d2 * w1 l p - d1 * w2 l p := g2
  have area : sph_area #[m1, m2, m3] #[b1, b2, b3] #[c1, c2, c3] = 2 * E := by rw [areas]; exact (closed l p g1' g2').1
  have tr := (x1_polar (unit l p) g1').2.1
  have tr1 : 0 < t l p := tr.1
  have tr2 : t l p < π := tr.2
  have ti := ins l p g1' g2'
  have parts := x1_parts bS cq ub uc tr1 tr2 ti
  rw [← eE] at parts
  obtain ⟨K0, kk, k', dk⟩ := x1_dlift (n1 := -(C * d2)) (n2 := C * d1 - S * d3) hP (t l p)
  have dv := x1_swept (e := 1) (P := S * d2) (n1 := -(C * d2)) (n2 := C * d1 - S * d3) (p1 := S) (p2 := 0) (p3 := C) (t := t l p)
    (by norm_num) hP (by linear_combination ub) (by ring) (by
      right
      have := mul_pos hP (mul_pos bS (sin_pos_of_pos_of_lt_pi tr1 tr2))
      rw [zero_mul, sub_zero, one_mul]; exact this.ne')
  have du := x1_swept (e := -1) (P := S * d2) (n1 := -(C * d2)) (n2 := C * d1 - S * d3) (p1 := d1) (p2 := d2) (p3 := d3) (t := t l p)
    (by norm_num) hP uc (by ring) (by
      right
      rw [show -1 * (S * d2 * (d1 * sin (t l p) - d2 * cos (t l p))) = S * d2 * (d2 * cos (t l p) - d1 * sin (t l p)) by ring]
      exact (mul_pos hP ti).ne')
  have wl : ∀ a b c : ℝ, HasDerivAt (fun l => a * (cos p * cos l) + b * (cos p * sin l) + c * sin p) (cos p * (b * cos l - a * sin l)) l := fun a b c =>
    ((((((hasDerivAt_cos l).const_mul (cos p)).const_mul a)).add (((hasDerivAt_sin l).const_mul (cos p)).const_mul b)).add_const _).congr_deriv (by ring)
  have wp : ∀ a b c : ℝ, HasDerivAt (fun p => a * (cos p * cos l) + b * (cos p * sin l) + c * sin p) (c * cos p - sin p * (a * cos l + b * sin l)) p := fun a b c =>
    (((((hasDerivAt_cos p).mul_const (cos l)).const_mul a).add (((hasDerivAt_cos p).mul_const (sin l)).const_mul b)).add
      ((hasDerivAt_sin p).const_mul c)).congr_deriv (by ring)
  have w31 : w3 l p < 1 := arccos_pos.mp (x1_polar (unit l p) g1').1.1
  have tl := x1_arg (C := fun l => w1 l p) (D := fun l => w2 l p) (wl p1 p2 p3) (wl q1 q2 q3) (Or.inr g1'.ne')
  have tp := x1_arg (C := fun p => w1 l p) (D := fun p => w2 l p) (wp p1 p2 p3) (wp q1 q2 q3) (Or.inr g1'.ne')
  have al := x1_along (t := fun l => t l p) (w := fun l => w3 l p) dk du dv (wl m1 m2 m3) tl w31 E0
  have ap := x1_along (t := fun p => t l p) (w := fun p => w3 l p) dk du dv (wp m1 m2 m3) tp w31 E0
  refine ⟨fun l p => (1 - √(1 - w3 l p) * k (t l p)) * x0 + √(1 - w3 l p) * k (t l p) / (2 * E) * (2 * u (t l p)) * x1 +
      √(1 - w3 l p) * k (t l p) / (2 * E) * (2 * v (t l p)) * x2,
    fun l p => (1 - √(1 - w3 l p) * k (t l p)) * y0 + √(1 - w3 l p) * k (t l p) / (2 * E) * (2 * u (t l p)) * y1 +
      √(1 - w3 l p) * k (t l p) / (2 * E) * (2 * v (t l p)) * y2, ?_, by rw [area]; positivity,
    _, _, _, _, al x0 x1 x2, ap x0 x1 x2, al y0 y1 y2, ap y0 y1 y2, ?_⟩
  · have o1 : ∀ᶠ g : ℝ × ℝ in nhds (l, p), 0 < w2 g.1 g.2 :=
      (isOpen_lt (g := fun g : ℝ × ℝ => w2 g.1 g.2) continuous_const (by simp only [hw2]; fun_prop)).mem_nhds g1'
    have o2 : ∀ᶠ g : ℝ × ℝ in nhds (l, p), 0 < d2 * w1 g.1 g.2 - d1 * w2 g.1 g.2 :=
      (isOpen_lt (g := fun g : ℝ × ℝ => d2 * w1 g.1 g.2 - d1 * w2 g.1 g.2) continuous_const (by simp only [hw1, hw2]; fun_prop)).mem_nhds g2'
    filter_upwards [o1, o2] with g h1 h2
    obtain ⟨-, c, c'⟩ := closed g.1 g.2 h1 h2
    obtain ⟨-, -, i1, i2', i3⟩ := x1_polar (unit g.1 g.2) h1
    have i2' : sin (arccos (w3 g.1 g.2)) * cos (t g.1 g.2) = w1 g.1 g.2 := i2'
    have i3 : sin (arccos (w3 g.1 g.2)) * sin (t g.1 g.2) = w2 g.1 g.2 := i3
    rw [i1, i2', i3] at c c'
    unfold place
    rw [turned, turned']
    exact ⟨c, c'⟩
  · rw [area]
    beta_reduce
    rw [show half (-1) (S * d2) (-(C * d2)) (C * d1 - S * d3) d1 d2 d3 (t l p) = E - half 1 (S * d2) (-(C * d2)) (C * d1 - S * d3) S 0 C (t l p) from by linear_combination parts]
    have q0 : √(1 - w3 l p) ≠ 0 := (sqrt_pos.mpr (sub_pos.mpr w31)).ne'
    have n0 : w1 l p ^ 2 + w2 l p ^ 2 ≠ 0 := by have := sq_pos_of_pos g1'; positivity
    refine x1_jac x0 y0 x1 y1 x2 y2 q0 E0.ne' kk ?_
    have key := x1_key e1 e2 e3 hm (w1 := w1 l p) (w2 := w2 l p) rfl rfl (unit l p)
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, key, mul_div_assoc, div_self n0, mul_one]

theorem x1_left {a1 a2 a3 b1 b2 b3 c1 c2 c3 l p : ℝ} (x0 y0 x1 y1 x2 y2 : ℝ)
    (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (hp : |p| < π / 2)
    (left : 0 < triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3]) (h1 : 0 < triple (place l p) #[a1, a2, a3] #[b1, b2, b3])
    (h2 : 0 < triple (place l p) #[c1, c2, c3] #[a1, a2, a3]) :
    ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ g : ℝ × ℝ in nhds (l, p), snyder_fwd (place g.1 g.2) #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]]
        #[#[x0, y0], #[x1, y1], #[x2, y2]] = #[X g.1 g.2, Y g.1 g.2] ∧
        snyder_fwd (place g.1 g.2) #[#[a1, a2, a3], #[c1, c2, c3], #[b1, b2, b3]] #[#[x0, y0], #[x2, y2], #[x1, y1]] = #[X g.1 g.2, Y g.1 g.2]) ∧
      0 < sph_area #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] ∧ ∃ xl xp yl yp, HasDerivAt (fun l => X l p) xl l ∧ HasDerivAt (fun p => X l p) xp p ∧
        HasDerivAt (fun l => Y l p) yl l ∧ HasDerivAt (fun p => Y l p) yp p ∧
        xl * yp - xp * yl = ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2 / sph_area #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] * cos p := by
  have left : 0 < a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1) := left
  have h1 : 0 < cos p * cos l * (a2 * b3 - a3 * b2) + cos p * sin l * (a3 * b1 - a1 * b3) + sin p * (a1 * b2 - a2 * b1) := h1
  have h2 : 0 < cos p * cos l * (c2 * a3 - c3 * a2) + cos p * sin l * (c3 * a1 - c1 * a3) + sin p * (c1 * a2 - c2 * a1) := h2
  obtain ⟨C, hC⟩ : ∃ C, C = a1 * b1 + a2 * b2 + a3 * b3 := ⟨_, rfl⟩
  have lag : (a2 * b3 - a3 * b2) ^ 2 + (a3 * b1 - a1 * b3) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = 1 - C ^ 2 := by
    rw [hC]; linear_combination (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) * ha + hb
  have pos : 0 < 1 - C ^ 2 := by
    rw [← lag]
    by_contra h
    rw [not_lt] at h
    have z1 : a2 * b3 - a3 * b2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith only [h, sq_nonneg (a3 * b1 - a1 * b3), sq_nonneg (a1 * b2 - a2 * b1)]) (sq_nonneg _))
    have z2 : a3 * b1 - a1 * b3 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith only [h, sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a1 * b2 - a2 * b1)]) (sq_nonneg _))
    have z3 : a1 * b2 - a2 * b1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (by linarith only [h, sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a3 * b1 - a1 * b3)]) (sq_nonneg _))
    rw [z1, z2, z3] at h1
    linarith only [h1]
  obtain ⟨S, S0, hS⟩ : ∃ S : ℝ, 0 < S ∧ S ^ 2 = 1 - C ^ 2 := ⟨√(1 - C ^ 2), sqrt_pos.mpr pos, sq_sqrt pos.le⟩
  obtain ⟨s, s0, ss⟩ : ∃ s : ℝ, 0 < s ∧ S * s = 1 := ⟨S⁻¹, inv_pos.mpr S0, mul_inv_cancel₀ S0.ne'⟩
  have s2 : s ^ 2 * (1 - C ^ 2) = 1 := by rw [← hS]; linear_combination (S * s + 1) * ss
  obtain ⟨p1, e1⟩ : ∃ x, x = s * (b1 - C * a1) := ⟨_, rfl⟩
  obtain ⟨p2, e2⟩ : ∃ x, x = s * (b2 - C * a2) := ⟨_, rfl⟩
  obtain ⟨p3, e3⟩ : ∃ x, x = s * (b3 - C * a3) := ⟨_, rfl⟩
  have hap : a1 * p1 + a2 * p2 + a3 * p3 = 0 := by rw [e1, e2, e3]; linear_combination (-s * C) * ha - s * hC
  have hpp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1 := by
    rw [e1, e2, e3]; linear_combination s2 + s ^ 2 * hb + (s ^ 2 * C ^ 2) * ha + (2 * s ^ 2 * C) * hC
  have q : ∀ x y z, (a2 * p3 - a3 * p2) * x + (a3 * p1 - a1 * p3) * y + (a1 * p2 - a2 * p1) * z =
      s * (x * (a2 * b3 - a3 * b2) + y * (a3 * b1 - a1 * b3) + z * (a1 * b2 - a2 * b1)) := fun x y z => by rw [e1, e2, e3]; ring
  refine x1_frame (p1 := p1) (p2 := p2) (p3 := p3) (q1 := a2 * p3 - a3 * p2) (q2 := a3 * p1 - a1 * p3) (q3 := a1 * p2 - a2 * p1)
    x0 y0 x1 y1 x2 y2 ?_ ?_ ?_ hpp ?_ (by ring) hb hc ?_ ?_ ?_ (cos_pos_of_mem_Ioo (abs_lt.mp hp)) ?_ ?_
  · linear_combination (-a1) * hpp + p1 * hap
  · linear_combination (-a2) * hpp + p2 * hap
  · linear_combination (-a3) * hpp + p3 * hap
  · linear_combination (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) * ha + hpp - (a1 * p1 + a2 * p2 + a3 * p3) * hap
  · rw [q]; ring
  · have : p1 * b1 + p2 * b2 + p3 * b3 = s * (1 - C ^ 2) := by rw [e1, e2, e3]; linear_combination s * hb + s * C * hC
    rw [this]; positivity
  · rw [q]
    refine mul_pos s0 (lt_of_lt_of_eq left ?_); ring
  · rw [q]; exact mul_pos s0 h1
  · refine lt_of_lt_of_eq h2 ?_
    linear_combination (-(cos p * cos l * (c2 * a3 - c3 * a2) + cos p * sin l * (c3 * a1 - c1 * a3) + sin p * (c1 * a2 - c2 * a1))) * hpp +
      (p1 * (cos p * sin l * c3 - sin p * c2) + p2 * (sin p * c1 - cos p * cos l * c3) + p3 * (cos p * cos l * c2 - cos p * sin l * c1)) * hap

theorem x1_area_swap {a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ} (left : 0 < triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3]) :
    sph_area #[a1, a2, a3] #[c1, c2, c3] #[b1, b2, b3] = -sph_area #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] := by
  show (2.0 : ℝ) * Complex.arg ⟨1.0 + (a1 * c1 + a2 * c2 + a3 * c3) + (c1 * b1 + c2 * b2 + c3 * b3) + (b1 * a1 + b2 * a2 + b3 * a3),
      a1 * (c2 * b3 - c3 * b2) + a2 * (c3 * b1 - c1 * b3) + a3 * (c1 * b2 - c2 * b1)⟩ =
    -((2.0 : ℝ) * Complex.arg ⟨1.0 + (a1 * b1 + a2 * b2 + a3 * b3) + (b1 * c1 + b2 * c2 + b3 * c3) + (c1 * a1 + c2 * a2 + c3 * a3),
      a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1)⟩)
  have left : 0 < a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1) := left
  rw [← mul_neg, ← x1_flip left]
  congr 3 <;> ring

/-- **Snyder's map of a triangle** (`isea`, `ivea`, `tsea`, `dsea`). `a`, `b`, `c` are the corners of any triangle of the unit
sphere and `(x0, y0)`, `(x1, y1)`, `(x2, y2)` those of any triangle of the plane. At every place seen from `a` between `b` and `c`,
the Jacobian determinant of the map in longitude and latitude is the area element `cos φ` of the sphere times the area of the plane
triangle over the area of the spherical one, both with their signs: they agree when the two triangles turn the same way. -/
theorem _root_.ProjModel.Gen.projections.polyhedral.x1_snyder {a1 a2 a3 b1 b2 b3 c1 c2 c3 l p : ℝ} (x0 y0 x1 y1 x2 y2 : ℝ)
    (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (hp : |p| < π / 2)
    (inside : (0 < triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] ∧ 0 < triple (place l p) #[a1, a2, a3] #[b1, b2, b3] ∧
        0 < triple (place l p) #[c1, c2, c3] #[a1, a2, a3]) ∨
      (triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] < 0 ∧ triple (place l p) #[a1, a2, a3] #[b1, b2, b3] < 0 ∧
        triple (place l p) #[c1, c2, c3] #[a1, a2, a3] < 0)) :
    ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ g : ℝ × ℝ in nhds (l, p), snyder_fwd (place g.1 g.2) #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]]
        #[#[x0, y0], #[x1, y1], #[x2, y2]] = #[X g.1 g.2, Y g.1 g.2]) ∧
      sph_area #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] ≠ 0 ∧ ∃ xl xp yl yp, HasDerivAt (fun l => X l p) xl l ∧ HasDerivAt (fun p => X l p) xp p ∧
        HasDerivAt (fun l => Y l p) yl l ∧ HasDerivAt (fun p => Y l p) yp p ∧
        xl * yp - xp * yl = ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2 / sph_area #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] * cos p := by
  rcases inside with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · obtain ⟨X, Y, e, pos, d⟩ := x1_left (l := l) (p := p) x0 y0 x1 y1 x2 y2 ha hb hc hp h h1 h2
    exact ⟨X, Y, e.mono fun _ h => h.1, pos.ne', d⟩
  · have f : ∀ x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ, triple #[x1, x2, x3] #[z1, z2, z3] #[y1, y2, y3] = -triple #[x1, x2, x3] #[y1, y2, y3] #[z1, z2, z3] :=
      fun x1 x2 x3 y1 y2 y3 z1 z2 z3 => by
      show x1 * (z2 * y3 - z3 * y2) + x2 * (z3 * y1 - z1 * y3) + x3 * (z1 * y2 - z2 * y1) = -(x1 * (y2 * z3 - y3 * z2) + x2 * (y3 * z1 - y1 * z3) + x3 * (y1 * z2 - y2 * z1))
      ring
    have h' : 0 < triple #[a1, a2, a3] #[c1, c2, c3] #[b1, b2, b3] := by rw [f]; exact neg_pos.mpr h
    obtain ⟨X, Y, e, pos, xl, xp, yl, yp, d1, d2, d3, d4, jac⟩ := x1_left (l := l) (p := p) x0 y0 x2 y2 x1 y1 ha hc hb hp h'
      (by unfold place at h2 ⊢; rw [f]; exact neg_pos.mpr h2) (by unfold place at h1 ⊢; rw [f]; exact neg_pos.mpr h1)
    rw [x1_area_swap h']
    refine ⟨X, Y, e.mono fun _ h => h.2, neg_ne_zero.mpr pos.ne', xl, xp, yl, yp, d1, d2, d3, d4, ?_⟩
    rw [jac]
    have := pos.ne'
    field_simp
    ring

/-- **The maps themselves**, on a sphere, turned as the parameters of orientation say. Let `i` be the triangle that the search gives for a
place and for all its neighbours, and let the place be strictly between its two sides from the first corner. The forward answers
around the place, and its Jacobian determinant in longitude and latitude is `cos φ` times the area of the triangle in the net over
its area on the sphere, times the square of the stored radius: equal areas, as `isea` promises. -/
theorem _root_.ProjModel.Gen.projections.polyhedral.x1_equal_area (o : polyhedral.Poly ℝ) (sphere : o.ellipsoidal = false) {lat lon azi : ℝ}
    (ho : o.orient = (orient_matrix lat lon azi).1) (i : ℤ) {a1 a2 a3 b1 b2 b3 c1 c2 c3 l p x0 y0 x1 y1 x2 y2 : ℝ}
    (corners : (Rs.idx o.tris i).sph = #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]]) (net : (Rs.idx o.tris i).face = #[#[x0, y0], #[x1, y1], #[x2, y2]])
    (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (hp : |p| < π / 2)
    (found : ∀ᶠ g : ℝ × ℝ in nhds (l, p), find_triangle o.tris (o.to_cart g.1 g.2) = some i)
    (inside : (0 < triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] ∧ 0 < triple (o.to_cart l p) #[a1, a2, a3] #[b1, b2, b3] ∧
        0 < triple (o.to_cart l p) #[c1, c2, c3] #[a1, a2, a3]) ∨
      (triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] < 0 ∧ triple (o.to_cart l p) #[a1, a2, a3] #[b1, b2, b3] < 0 ∧
        triple (o.to_cart l p) #[c1, c2, c3] #[a1, a2, a3] < 0)) :
    ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ g : ℝ × ℝ in nhds (l, p), o.forward g.1 g.2 = .ok (X g.1 g.2, Y g.1 g.2)) ∧
      ∃ xl xp yl yp, HasDerivAt (fun l => X l p) xl l ∧ HasDerivAt (fun p => X l p) xp p ∧
        HasDerivAt (fun l => Y l p) yl l ∧ HasDerivAt (fun p => Y l p) yp p ∧
        xl * yp - xp * yl = o.rq ^ 2 * (((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2 / sph_area #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3]) * cos p := by
  obtain ⟨p1, p2, p3, q1, q2, q3, hpp, hqq, hpq, rows⟩ : ∃ p1 p2 p3 q1 q2 q3 : ℝ, p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1 ∧ q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 ∧
      p1 * q1 + p2 * q2 + p3 * q3 = 0 ∧ o.orient = turn p1 p2 p3 q1 q2 q3 := by
    rw [ho]
    set A := (Rs.fracPi2 : ℝ) - Rs.toRadians lat
    set L := (Rs.toRadians lon : ℝ)
    set Z := (Rs.toRadians azi : ℝ)
    have hA := sin_sq_add_cos_sq A
    have hL := sin_sq_add_cos_sq L
    have hZ := sin_sq_add_cos_sq Z
    refine ⟨cos Z * (cos A * cos L) - sin Z * (-sin L), cos Z * (cos A * sin L) - sin Z * cos L, cos Z * (-sin A),
      sin Z * (cos A * cos L) + cos Z * (-sin L), sin Z * (cos A * sin L) + cos Z * cos L, sin Z * (-sin A), ?_, ?_, ?_, ?_⟩
    · linear_combination (cos Z ^ 2 * cos A ^ 2 + sin Z ^ 2) * hL + cos Z ^ 2 * hA + hZ
    · linear_combination (sin Z ^ 2 * cos A ^ 2 + cos Z ^ 2) * hL + sin Z ^ 2 * hA + hZ
    · linear_combination (cos Z * sin Z * cos A ^ 2 - cos Z * sin Z) * hL + cos Z * sin Z * hA
    · unfold turn
      have r1 : (cos Z * (cos A * sin L) - sin Z * cos L) * (sin Z * (-sin A)) - cos Z * (-sin A) * (sin Z * (cos A * sin L) + cos Z * cos L) = sin A * cos L := by
        linear_combination (sin A * cos L) * hZ
      have r2 : cos Z * (-sin A) * (sin Z * (cos A * cos L) + cos Z * (-sin L)) - (cos Z * (cos A * cos L) - sin Z * (-sin L)) * (sin Z * (-sin A)) = sin A * sin L := by
        linear_combination (sin A * sin L) * hZ
      have r3 : (cos Z * (cos A * cos L) - sin Z * (-sin L)) * (sin Z * (cos A * sin L) + cos Z * cos L) - (cos Z * (cos A * sin L) - sin Z * cos L) * (sin Z * (cos A * cos L) + cos Z * (-sin L)) = cos A := by
        linear_combination (cos A * (sin L ^ 2 + cos L ^ 2)) * hZ + cos A * hL
      rw [r1, r2, r3]
      rfl
  have cart : ∀ l p, o.to_cart l p = mat_vec (turn p1 p2 p3 q1 q2 q3) (place l p) := fun l p => by
    unfold polyhedral.Poly.to_cart
    simp only [sphere, Bool.false_eq_true, ite_false, rows]
    rfl
  obtain ⟨m1, e1⟩ : ∃ m, m = p2 * q3 - p3 * q2 := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ m, m = p3 * q1 - p1 * q3 := ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ m, m = p1 * q2 - p2 * q1 := ⟨_, rfl⟩
  have hR : ∀ x y z, mat_vec (turn p1 p2 p3 q1 q2 q3) #[x, y, z] = #[p1 * x + p2 * y + p3 * z, q1 * x + q2 * y + q3 * z, m1 * x + m2 * y + m3 * z] :=
    fun x y z => by rw [e1, e2, e3]; rfl
  have hm : m1 ^ 2 + m2 ^ 2 + m3 ^ 2 = 1 := by
    rw [e1, e2, e3]; linear_combination (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) * hpp + hqq - (p1 * q1 + p2 * q2 + p3 * q3) * hpq
  have hpm : p1 * m1 + p2 * m2 + p3 * m3 = 0 := by rw [e1, e2, e3]; ring
  have hqm : q1 * m1 + q2 * m2 + q3 * m3 = 0 := by rw [e1, e2, e3]; ring
  have back : ∀ x y z, mat_vec (turn p1 p2 p3 q1 q2 q3) #[p1 * x + q1 * y + m1 * z, p2 * x + q2 * y + m2 * z, p3 * x + q3 * y + m3 * z] = #[x, y, z] := fun x y z => by
    have ext3 : ∀ {x y z x' y' z' : ℝ}, x = x' → y = y' → z = z' → #[x, y, z] = #[x', y', z'] := fun h h' h'' => by rw [h, h', h'']
    rw [hR]
    exact ext3 (by linear_combination x * hpp + y * hpq + z * hpm) (by linear_combination x * hpq + y * hqq + z * hqm) (by linear_combination x * hpm + y * hqm + z * hm)
  have unit : ∀ x y z, (p1 * x + q1 * y + m1 * z) ^ 2 + (p2 * x + q2 * y + m2 * z) ^ 2 + (p3 * x + q3 * y + m3 * z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := fun x y z => by
    linear_combination x ^ 2 * hpp + y ^ 2 * hqq + z ^ 2 * hm + 2 * x * y * hpq + 2 * x * z * hpm + 2 * y * z * hqm
  have tri : ∀ x y z x' y' z' x'' y'' z'', triple (mat_vec (turn p1 p2 p3 q1 q2 q3) #[x, y, z]) (mat_vec (turn p1 p2 p3 q1 q2 q3) #[x', y', z'])
      (mat_vec (turn p1 p2 p3 q1 q2 q3) #[x'', y'', z'']) = triple #[x, y, z] #[x', y', z'] #[x'', y'', z''] := fun x y z x' y' z' x'' y'' z'' => by
    have t := x1_turn hpp hqq hpq
    unfold triple
    exact (congrArg _ (t.2 x' y' z' x'' y'' z'')).trans (t.1 x y z _ _ _)
  have k := @x1_snyder (p1 * a1 + q1 * a2 + m1 * a3) (p2 * a1 + q2 * a2 + m2 * a3) (p3 * a1 + q3 * a2 + m3 * a3)
    (p1 * b1 + q1 * b2 + m1 * b3) (p2 * b1 + q2 * b2 + m2 * b3) (p3 * b1 + q3 * b2 + m3 * b3)
    (p1 * c1 + q1 * c2 + m1 * c3) (p2 * c1 + q2 * c2 + m2 * c3) (p3 * c1 + q3 * c2 + m3 * c3) l p x0 y0 x1 y1 x2 y2
    ((unit _ _ _).trans ha) ((unit _ _ _).trans hb) ((unit _ _ _).trans hc) hp (by
      rw [cart] at inside
      unfold place at inside ⊢
      rw [← tri, ← tri (cos p * cos l), ← tri (cos p * cos l), back, back, back]
      exact inside)
  obtain ⟨X, Y, e, -, xl, xp, yl, yp, d1, d2, d3, d4, jac⟩ := k
  have area := x1_turn_area hpp hqq hpq (p1 * a1 + q1 * a2 + m1 * a3) (p2 * a1 + q2 * a2 + m2 * a3) (p3 * a1 + q3 * a2 + m3 * a3)
    (p1 * b1 + q1 * b2 + m1 * b3) (p2 * b1 + q2 * b2 + m2 * b3) (p3 * b1 + q3 * b2 + m3 * b3)
    (p1 * c1 + q1 * c2 + m1 * c3) (p2 * c1 + q2 * c2 + m2 * c3) (p3 * c1 + q3 * c2 + m3 * c3)
  simp only [back] at area
  rw [← area] at jac
  refine ⟨fun l p => (X l p - o.x_off) * o.rq, fun l p => (Y l p - o.y_off) * o.rq, ?_, xl * o.rq, xp * o.rq, yl * o.rq, yp * o.rq,
    (d1.sub_const _).mul_const _, (d2.sub_const _).mul_const _, (d3.sub_const _).mul_const _, (d4.sub_const _).mul_const _, ?_⟩
  · filter_upwards [e, found] with g h h'
    have t := x1_snyder_turned hpp hqq hpq (cos g.2 * cos g.1) (cos g.2 * sin g.1) (sin g.2)
      (p1 * a1 + q1 * a2 + m1 * a3) (p2 * a1 + q2 * a2 + m2 * a3) (p3 * a1 + q3 * a2 + m3 * a3)
      (p1 * b1 + q1 * b2 + m1 * b3) (p2 * b1 + q2 * b2 + m2 * b3) (p3 * b1 + q3 * b2 + m3 * b3)
      (p1 * c1 + q1 * c2 + m1 * c3) (p2 * c1 + q2 * c2 + m2 * c3) (p3 * c1 + q3 * c2 + m3 * c3) #[#[x0, y0], #[x1, y1], #[x2, y2]]
    simp only [back] at t
    unfold polyhedral.Poly.forward polyhedral.Poly.project_net
    simp only [h', Rs.okOr, ok_bind, pure_ok, corners, net]
    rw [cart]
    unfold place at h ⊢
    rw [t, h]
    rfl
  · linear_combination (o.rq ^ 2) * jac

end ProjModel.X1Snyder
