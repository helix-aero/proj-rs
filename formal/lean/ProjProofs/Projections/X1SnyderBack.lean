import ProjProofs.LemmasA
import ProjModel.Gen.projections.polyhedral.s01

/-! # Snyder's polyhedral map (`isea`, `ivea`, `tsea`, `dsea`): the way back -/

namespace ProjModel.X1SnyderBack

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

private theorem x1_i2 (x y : ℝ) : Rs.idx #[x, y] 0 = x ∧ Rs.idx #[x, y] 1 = y := ⟨rfl, rfl⟩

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
theorem x1_snyder_turned {p1 p2 p3 q1 q2 q3 : ℝ} (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1)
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

/-! ## The way back -/

theorem x1_angle {a1 a2 a3 b1 b2 b3 : ℝ} (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) :
    angle #[a1, a2, a3] #[b1, b2, b3] = arccos (a1 * b1 + a2 * b2 + a3 * b3) := by
  set c := a1 * b1 + a2 * b2 + a3 * b3 with hc
  have c1 : -1 ≤ c := by nlinarith [sq_nonneg (a1 + b1), sq_nonneg (a2 + b2), sq_nonneg (a3 + b3)]
  have c2 : c ≤ 1 := by nlinarith [sq_nonneg (a1 - b1), sq_nonneg (a2 - b2), sq_nonneg (a3 - b3)]
  have g0 := arccos_nonneg c
  have g1 := arccos_le_pi c
  have hπ := pi_pos
  have la : length #[a1, a2, a3] = 1 := by rw [x1_length, ha, sqrt_one]
  have lb : length #[b1, b2, b3] = 1 := by rw [x1_length, hb, sqrt_one]
  have cg : cos (2 * (arccos c / 2)) = c := by rw [mul_div_cancel₀ _ two_ne_zero, cos_arccos c1 c2]
  have s1 : length (sub (scale #[a1, a2, a3] 1) (scale #[b1, b2, b3] 1)) = 2 * sin (arccos c / 2) := by
    rw [x1_scales, x1_scales, x1_subs, x1_length, ← sqrt_sq (show 0 ≤ 2 * sin (arccos c / 2) from mul_nonneg two_pos.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))]
    congr 1
    have e := cos_sq_add_sin_sq (arccos c / 2)
    rw [cos_two_mul] at cg
    linear_combination ha + hb + 2 * hc + 2 * cg - 4 * e
  have s2 : length (add (scale #[a1, a2, a3] 1) (scale #[b1, b2, b3] 1)) = 2 * cos (arccos c / 2) := by
    rw [x1_scales, x1_scales, x1_adds, x1_length, ← sqrt_sq (show 0 ≤ 2 * cos (arccos c / 2) from mul_nonneg two_pos.le (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩))]
    congr 1
    rw [cos_two_mul] at cg
    linear_combination ha + hb - 2 * hc - 2 * cg
  unfold angle
  simp only [la, lb, s1, s2, num_atan2, lit2]
  rw [arg_polar two_pos (by linarith) (by linarith)]
  ring

theorem x1_slerp {a1 a2 a3 b1 b2 b3 : ℝ} (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) {g : ℝ}
    (hg : arccos (a1 * b1 + a2 * b2 + a3 * b3) = g) (g0 : 0 < g) (s : ℝ) :
    slerp #[a1, a2, a3] #[b1, b2, b3] (s / g) = #[(sin (g - s) * a1 + sin s * b1) / sin g, (sin (g - s) * a2 + sin s * b2) / sin g,
      (sin (g - s) * a3 + sin s * b3) / sin g] := by
  unfold slerp
  simp only [x1_angle ha hb, hg, num_eq, lit0, lit1, g0.ne', ite_false, x1_scales, x1_adds, num_sin]
  rw [show (1 - s / g) * g = g - s by field_simp, div_mul_cancel₀ _ g0.ne']
  have : ∀ x y z w k : ℝ, x * (y / k) + z * (w / k) = (y * x + w * z) / k := fun x y z w k => by ring
  show #[_, _, _] = _
  rw [this, this, this]

theorem x1_bary (b0 b1 b2 x0 y0 x1 y1 x2 y2 : ℝ) (hb : b0 + b1 + b2 = 1) (hd : (x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2) ≠ 0) :
    face_to_bary #[b0 * x0 + b1 * x1 + b2 * x2, b0 * y0 + b1 * y1 + b2 * y2] #[#[x0, y0], #[x1, y1], #[x2, y2]] = #[b0, b1, b2] := by
  obtain rfl : b2 = 1 - b0 - b1 := by linarith
  have h0 : ((x2 - x1) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y2 - y1) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)) = b0 := by
    rw [div_eq_iff hd]; ring
  have h1 : ((x0 - x2) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y0 - y2) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)) = b1 := by
    rw [div_eq_iff hd]; ring
  show #[((x2 - x1) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y2 - y1) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)),
    ((x0 - x2) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y0 - y2) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)),
    1.0 - (((x2 - x1) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y2 - y1) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)) + ((x0 - x2) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y0 - y2) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)))] = _
  rw [h0, h1, lit1, sub_add_eq_sub_sub]

/-- The side `BC` cut in the direction `t`: the point `D` of the side, the arc `s` from `B` to it, and the arc `g` from `B` to `C`. -/
theorem x1_cut {S C c1 c2 c3 t : ℝ} (hS : 0 < S) (h2 : 0 < c2) (ub : S ^ 2 + C ^ 2 = 1) (uc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1)
    (st : 0 < sin t) {q ρ : ℝ} (hq : q = -(C * c2) * cos t + (C * c1 - S * c3) * sin t) (g0 : 0 < ρ) (g2 : ρ ^ 2 = (S * c2) ^ 2 + q ^ 2) :
    ∃ s g : ℝ, 0 < s ∧ s < π ∧ 0 < g ∧ arccos (S * c1 + 0 * c2 + C * c3) = g ∧ sin g = √((C * c2) ^ 2 + (C * c1 - S * c3) ^ 2 + (S * c2) ^ 2) ∧ 0 < sin g ∧
      cos s = (S * c2 * S * cos t - C * q) * ρ⁻¹ ∧ sin s = S * sin t * ρ⁻¹ * sin g ∧
      (sin (g - s) * S + sin s * c1) / sin g = S * c2 * cos t * ρ⁻¹ ∧ (sin (g - s) * 0 + sin s * c2) / sin g = S * c2 * sin t * ρ⁻¹ ∧
      (sin (g - s) * C + sin s * c3) / sin g = -q * ρ⁻¹ := by
  have gg : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ g0.ne'
  have gi := inv_pos.mpr g0
  have cs := sin_sq_add_cos_sq t
  obtain ⟨k, hk⟩ : ∃ k, k = S * c1 + 0 * c2 + C * c3 := ⟨_, rfl⟩
  have lag : (C * c2) ^ 2 + (C * c1 - S * c3) ^ 2 + (S * c2) ^ 2 = 1 - k ^ 2 := by
    rw [hk]; linear_combination (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) * ub + uc
  have kp : 0 < 1 - k ^ 2 := by rw [← lag]; have := mul_pos hS h2; positivity
  obtain ⟨k1, k2⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one k).mp (sub_pos.mp kp))
  obtain ⟨X, hX⟩ : ∃ X, X = S * c2 * S * cos t - C * q := ⟨_, rfl⟩
  have d1 : X * S + S * sin t * (c1 - k * S) = S * c2 * cos t := by
    rw [hX, hk, hq]; linear_combination (S * c2 * cos t - S * sin t * c1) * ub
  have d3 : X * C + S * sin t * (c3 - k * C) = -q := by
    have e : q + S * c3 * sin t = -(C * c2) * cos t + C * c1 * sin t := by rw [hq]; ring
    rw [hX, hk]
    linear_combination (-(q + S * c3 * sin t)) * ub + S ^ 2 * e
  have len : ρ ^ 2 = X ^ 2 + (S * sin t) ^ 2 * (1 - k ^ 2) := by
    have : ρ ^ 2 = (S * c2 * cos t) ^ 2 + (S * sin t * c2) ^ 2 + (-q) ^ 2 := by rw [g2]; linear_combination (-(S * c2) ^ 2) * cs
    rw [this, ← d1, ← d3]
    have e : S * c1 + C * c3 = k := by rw [hk]; ring
    linear_combination (X ^ 2 - 2 * X * (S * sin t) * k + (S * sin t) ^ 2 * k ^ 2) * ub + (S * sin t) ^ 2 * uc + (2 * X * (S * sin t) - 2 * (S * sin t) ^ 2 * k) * e
  have sg : sin (arccos k) = √(1 - k ^ 2) := sin_arccos k
  have sg0 : 0 < sin (arccos k) := by rw [sg]; exact sqrt_pos.mpr kp
  have cg : cos (arccos k) = k := cos_arccos k1.le k2.le
  have one : (X * ρ⁻¹) ^ 2 + (S * sin t * ρ⁻¹ * sin (arccos k)) ^ 2 = 1 := by
    have : sin (arccos k) ^ 2 = 1 - k ^ 2 := by rw [sg, sq_sqrt kp.le]
    linear_combination (S * sin t * ρ⁻¹) ^ 2 * this - ρ⁻¹ ^ 2 * len + (ρ * ρ⁻¹ + 1) * gg
  have pp : 0 < S * sin t * ρ⁻¹ * sin (arccos k) := by positivity
  obtain ⟨x1, x2⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one (X * ρ⁻¹)).mp (by rw [← one]; exact lt_add_of_pos_right _ (pow_pos pp 2)))
  have cs' : cos (arccos (X * ρ⁻¹)) = X * ρ⁻¹ := cos_arccos x1.le x2.le
  have ss' : sin (arccos (X * ρ⁻¹)) = S * sin t * ρ⁻¹ * sin (arccos k) := by
    rw [sin_arccos, show 1 - (X * ρ⁻¹) ^ 2 = (S * sin t * ρ⁻¹ * sin (arccos k)) ^ 2 by linear_combination -one, sqrt_sq pp.le]
  have cut : ∀ b c d, X * b + S * sin t * (c - k * b) = d → (sin (arccos k - arccos (X * ρ⁻¹)) * b + sin (arccos (X * ρ⁻¹)) * c) / sin (arccos k) = d * ρ⁻¹ := fun b c d h => by
    rw [sin_sub, cs', ss', cg, div_eq_iff sg0.ne', ← h]; ring
  refine ⟨arccos (X * ρ⁻¹), arccos k, arccos_pos.mpr x2, ?_, arccos_pos.mpr k2, by rw [hk], by rw [sg, lag], sg0, by rw [cs', hX], ss',
    cut _ _ _ d1, cut _ _ _ (by ring), cut _ _ _ d3⟩
  refine lt_of_le_of_ne (arccos_le_pi _) fun e => ?_
  rw [arccos_eq_pi] at e; linarith


/-- The arc of the side: from the area `2 v` of the part of the triangle, half the arc `s` cut on the side. -/
theorem x1_half_arc {v re im J T k sg e X ρ s : ℝ} (hv : v = Complex.arg ⟨re, T * im⟩) (hT : 0 < T) (hi : 0 < im) (he : 0 < 1 + e) (hρ : 0 < ρ)
    (s0 : 0 < s) (s1 : s < π) (hX : ρ * cos s = X) (hs : ρ * sin s = im * sg) (hre : re + im * J = (1 + e) * (ρ + X)) (α : ℝ) (sign : ℝ)
    (h1 : sign = 1 ∨ sign = -1) (hα : α = sign * (2 * v)) (hk : k = sign * T) :
    Complex.arg ⟨sin α * k + 2 * sin (α / 2) * sin (α / 2) * J, 2 * sin (α / 2) * sin (α / 2) * sg * (1 + e)⟩ = s / 2 := by
  have ip : 0 < T * im := mul_pos hT hi
  have ne : (⟨re, T * im⟩ : ℂ) ≠ 0 := fun h => ip.ne' (congrArg Complex.im h)
  have m0 : 0 < ‖(⟨re, T * im⟩ : ℂ)‖ := norm_pos_iff.mpr ne
  obtain ⟨m, hm⟩ : ∃ m, m = ‖(⟨re, T * im⟩ : ℂ)‖⁻¹ := ⟨_, rfl⟩
  have mp : 0 < m := by rw [hm]; exact inv_pos.mpr m0
  have cv : cos v = re * m := by rw [hv, Complex.cos_arg ne, hm]; rfl
  have sv : sin v = T * im * m := by rw [hv, Complex.sin_arg, hm]; rfl
  have e1 : sin α * k = 2 * sin v * cos v * T := by
    rw [hα, hk]
    rcases h1 with h | h
    · rw [h, one_mul, one_mul, sin_two_mul]
    · rw [h, neg_one_mul, neg_one_mul, sin_neg, sin_two_mul]; ring
  have e2 : sin (α / 2) * sin (α / 2) = sin v * sin v := by
    rw [hα]
    rcases h1 with h | h
    · rw [h, one_mul, mul_div_cancel_left₀ _ two_ne_zero]
    · rw [h, neg_one_mul, neg_div, mul_div_cancel_left₀ _ two_ne_zero, sin_neg]; ring
  have c0 : 0 < cos (s / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have w : cos s = 2 * cos (s / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have w' : sin s = 2 * sin (s / 2) * cos (s / 2) := by rw [← sin_two_mul]; congr 1; ring
  have sv0 : 0 < sin v := by rw [sv]; positivity
  rw [mul_assoc 2, e2, e1, ← arg_polar (r := 2 * sin v * (T * m) * (1 + e) * ρ * (2 * cos (s / 2))) (t := s / 2) (by positivity) (by linarith) (by linarith)]
  congr 2
  · rw [cv]
    have : sin v * J = T * m * (im * J) := by rw [sv]; ring
    have hre' : im * J = (1 + e) * (ρ + ρ * cos s) - re := by rw [hX]; linarith
    rw [w] at hre'
    rw [show 2 * sin v * (re * m) * T + 2 * (sin v * sin v) * J = 2 * sin v * (T * m * re + sin v * J) by ring, this, hre']
    ring
  · rw [w'] at hs
    rw [show 2 * (sin v * sin v) * sg * (1 + e) = 2 * sin v * (1 + e) * (T * m * (im * sg)) by rw [show sin v * sin v = sin v * (T * im * m) by rw [← sv]]; ring, ← hs]
    ring

/-- Going from `A` through `D` as far as the height says ends at the place. -/
theorem x1_travel {P ρ q r t h : ℝ} (hP : 0 < P) (g0 : 0 < ρ) (g2 : ρ ^ 2 = P ^ 2 + q ^ 2) (r0 : 0 < r) (r1 : r < π)
    (eh : h = √(1 - cos r) * (√(1 + q * ρ⁻¹))⁻¹) :
    slerp #[0, 0, 1] #[P * cos t * ρ⁻¹, P * sin t * ρ⁻¹, -q * ρ⁻¹]
      (arcsin (h * vector_difference #[0, 0, 1] #[P * cos t * ρ⁻¹, P * sin t * ρ⁻¹, -q * ρ⁻¹]) /
        arcsin (vector_difference #[0, 0, 1] #[P * cos t * ρ⁻¹, P * sin t * ρ⁻¹, -q * ρ⁻¹])) = #[sin r * cos t, sin r * sin t, cos r] := by
  have cs := sin_sq_add_cos_sq t
  have gg : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ g0.ne'
  have gi := inv_pos.mpr g0
  have unit : (P * cos t * ρ⁻¹) ^ 2 + (P * sin t * ρ⁻¹) ^ 2 + (-q * ρ⁻¹) ^ 2 = 1 := by
    linear_combination (P * ρ⁻¹) ^ 2 * cs - ρ⁻¹ ^ 2 * g2 + (ρ * ρ⁻¹ + 1) * gg
  have one : (-q * ρ⁻¹) ^ 2 + (P * ρ⁻¹) ^ 2 = 1 := by linear_combination unit - (P * ρ⁻¹) ^ 2 * cs
  have pp : 0 < P * ρ⁻¹ := by positivity
  obtain ⟨x1, x2⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one (-q * ρ⁻¹)).mp (by rw [← one]; exact lt_add_of_pos_right _ (pow_pos pp 2)))
  obtain ⟨d, hd⟩ : ∃ d, d = arccos (-q * ρ⁻¹) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact arccos_pos.mpr x2
  have d1 : d < π := by
    rw [hd]
    refine lt_of_le_of_ne (arccos_le_pi _) fun e => ?_
    rw [arccos_eq_pi] at e; linarith
  have cd : cos d = -q * ρ⁻¹ := by rw [hd]; exact cos_arccos x1.le x2.le
  have sd : sin d = P * ρ⁻¹ := by
    rw [hd, sin_arccos, show 1 - (-q * ρ⁻¹) ^ 2 = (P * ρ⁻¹) ^ 2 by linear_combination -one, sqrt_sq pp.le]
  have half : ∀ x, 0 < x → x < π → √(1 - cos x) * (√2)⁻¹ = sin (x / 2) := fun x a b => by
    rw [← div_eq_mul_inv, ← sqrt_div (by linarith [cos_le_one x]), ← sqrt_sq (sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ x / 2 by linarith) (by linarith))]
    congr 1
    have := cos_two_mul (x / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    linear_combination (-1 / 2) * this - sin_sq_add_cos_sq (x / 2)
  have a1 : vector_difference #[0, 0, 1] #[P * cos t * ρ⁻¹, P * sin t * ρ⁻¹, -q * ρ⁻¹] = √(1 + q * ρ⁻¹) * (√2)⁻¹ := by
    rw [x1_apart unit, show 1 - -q * ρ⁻¹ = 1 + q * ρ⁻¹ by ring]
  have a2 : √(1 + q * ρ⁻¹) * (√2)⁻¹ = sin (d / 2) := by rw [← half d d0 d1, cd]; congr 2; ring
  have a3 : h * (√(1 + q * ρ⁻¹) * (√2)⁻¹) = sin (r / 2) := by
    have : √(1 + q * ρ⁻¹) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    rw [← half r r0 r1, eh]
    generalize √(1 + q * ρ⁻¹) = w at *
    rw [mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel₀ this, one_mul]
  rw [a1, a3, a2, arcsin_sin (by linarith) (by linarith), arcsin_sin (by linarith) (by linarith), div_div_div_cancel_right₀ two_ne_zero,
    x1_slerp (by norm_num) unit (g := d) (by rw [hd]; congr 1; ring) d0, cd.symm, sd]
  have s0 := pp.ne'
  have ext3 : ∀ {x y z x' y' z' : ℝ}, x = x' → y = y' → z = z' → #[x, y, z] = #[x', y', z'] := fun h h' h'' => by rw [h, h', h'']
  refine ext3 ?_ ?_ ?_
  · rw [div_eq_iff s0]; ring
  · rw [div_eq_iff s0]; ring
  · rw [div_eq_iff s0, sin_sub, sd]; ring

/-- The same cut, measured from `B` and from `C`. -/
theorem x1_sides {S C c1 c2 c3 t : ℝ} (hS : 0 < S) (h2 : 0 < c2) (ub : S ^ 2 + C ^ 2 = 1) (uc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1)
    (st : 0 < sin t) (inside : 0 < c2 * cos t - c1 * sin t) {q ρ : ℝ} (hq : q = -(C * c2) * cos t + (C * c1 - S * c3) * sin t) (g0 : 0 < ρ)
    (g2 : ρ ^ 2 = (S * c2) ^ 2 + q ^ 2) :
    ∃ s g : ℝ, 0 < s ∧ s < π ∧ 0 < g - s ∧ g - s < π ∧ 0 < g ∧ arccos (S * c1 + 0 * c2 + C * c3) = g ∧
      sin g = √((C * c2) ^ 2 + (C * c1 - S * c3) ^ 2 + (S * c2) ^ 2) ∧
      ρ * cos s = S * c2 * S * cos t - C * q ∧ ρ * sin s = S * sin t * sin g ∧
      ρ * cos (g - s) = S * c2 * (c1 * cos t + c2 * sin t) - c3 * q ∧ ρ * sin (g - s) = (c2 * cos t - c1 * sin t) * sin g ∧
      (sin (g - s) * S + sin s * c1) / sin g = S * c2 * cos t * ρ⁻¹ ∧ (sin (g - s) * 0 + sin s * c2) / sin g = S * c2 * sin t * ρ⁻¹ ∧
      (sin (g - s) * C + sin s * c3) / sin g = -q * ρ⁻¹ := by
  obtain ⟨s, g, s0, s1, gp, hg, sg, sg0, cs, ss, D1, D2, D3⟩ := x1_cut hS h2 ub uc st hq g0 g2
  have gg : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ g0.ne'
  obtain ⟨k, k0⟩ : ∃ k, k = S * c1 + 0 * c2 + C * c3 := ⟨_, rfl⟩
  have hk : -1 ≤ k := by rw [k0]; linarith only [sq_nonneg (S + c1), sq_nonneg (C + c3), sq_nonneg c2, ub, uc]
  have hk' : k ≤ 1 := by rw [k0]; linarith only [sq_nonneg (S - c1), sq_nonneg (C - c3), sq_nonneg c2, ub, uc]
  have kc : cos g = k := by rw [← hg, ← k0, cos_arccos hk hk']
  have x1' : ρ * cos s = S * c2 * S * cos t - C * q := by rw [cs]; linear_combination (S * c2 * S * cos t - C * q) * gg
  have x2' : ρ * sin s = S * sin t * sin g := by rw [ss]; linear_combination (S * sin t * sin g) * gg
  have gs : ρ * sin (g - s) = (c2 * cos t - c1 * sin t) * sin g := by
    rw [div_eq_iff sg0.ne'] at D1
    have : S * (ρ * sin (g - s)) = S * ((c2 * cos t - c1 * sin t) * sin g) := by
      linear_combination ρ * D1 - c1 * x2' + (S * c2 * cos t * sin g) * gg
    exact mul_left_cancel₀ hS.ne' this
  have gl : g ≤ π := by rw [← hg]; exact arccos_le_pi _
  have gs0 : 0 < g - s := by
    by_contra hh
    have a1 : 0 < sin (g - s) := pos_of_mul_pos_right (lt_of_lt_of_eq (mul_pos inside sg0) gs.symm) g0.le
    have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hh) (by linarith)
    linarith
  have sg2 : sin g ^ 2 = 1 - k ^ 2 := by rw [← kc]; linear_combination sin_sq_add_cos_sq g
  have gc : ρ * cos (g - s) = S * c2 * (c1 * cos t + c2 * sin t) - c3 * q := by
    have e : ρ * cos (g - s) = k * (S * c2 * S * cos t - C * q) + S * sin t * (1 - k ^ 2) := by
      rw [cos_sub, ← kc]; linear_combination cos g * x1' + sin g * x2' + S * sin t * (sg2 + (cos g + k) * kc)
    have d1 : (S * c2 * S * cos t - C * q) * S + S * sin t * (c1 - k * S) = S * c2 * cos t := by
      rw [k0, hq]; linear_combination (S * c2 * cos t - S * sin t * c1) * ub
    have d3 : (S * c2 * S * cos t - C * q) * C + S * sin t * (c3 - k * C) = -q := by
      have e : q + S * c3 * sin t = -(C * c2) * cos t + C * c1 * sin t := by rw [hq]; ring
      rw [k0]
      linear_combination (-(q + S * c3 * sin t)) * ub + S ^ 2 * e
    rw [e]
    linear_combination c1 * d1 + c3 * d3 - S * sin t * uc + (S * c2 * S * cos t - C * q - S * sin t * k) * k0
  exact ⟨s, g, s0, s1, gs0, by linarith, gp, hg, sg, x1', x2', gc, gs, D1, D2, D3⟩

/-- The way back for a triangle that stands at the pole, for the two orders of its corners. -/
theorem x1_back {S C c1 c2 c3 r t : ℝ} (x0 y0 x1 y1 x2 y2 : ℝ) (hS : 0 < S) (h2 : 0 < c2) (ub : S ^ 2 + C ^ 2 = 1)
    (uc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (t0 : 0 < t) (t1 : t < π) (inside : 0 < c2 * cos t - c1 * sin t) (r0 : 0 < r) (r1 : r < π)
    (plane : (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0) ≠ 0) {pt : Array ℝ}
    (hpt : pt = snyder_fwd #[sin r * cos t, sin r * sin t, cos r] #[#[0, 0, 1], #[S, 0, C], #[c1, c2, c3]] #[#[x0, y0], #[x1, y1], #[x2, y2]]) :
    pt = snyder_fwd #[sin r * cos t, sin r * sin t, cos r] #[#[0, 0, 1], #[c1, c2, c3], #[S, 0, C]] #[#[x0, y0], #[x2, y2], #[x1, y1]] ∧
    ((∀ i ∈ [(0 : ℤ), 1, 2], Rs.idx (face_to_bary pt #[#[x0, y0], #[x1, y1], #[x2, y2]]) i ≤ 1 - 1e-14) → snyder_inv pt #[#[x0, y0], #[x1, y1], #[x2, y2]] #[#[0, 0, 1], #[S, 0, C], #[c1, c2, c3]] = #[sin r * cos t, sin r * sin t, cos r]) ∧
    ((∀ i ∈ [(0 : ℤ), 1, 2], Rs.idx (face_to_bary pt #[#[x0, y0], #[x2, y2], #[x1, y1]]) i ≤ 1 - 1e-14) → snyder_inv pt #[#[x0, y0], #[x2, y2], #[x1, y1]] #[#[0, 0, 1], #[c1, c2, c3], #[S, 0, C]] = #[sin r * cos t, sin r * sin t, cos r]) := by
  have hP : 0 < S * c2 := mul_pos hS h2
  have st := sin_pos_of_pos_of_lt_pi t0 t1
  obtain ⟨g0, g2, gq⟩ := x1_rho (n1 := -(C * c2)) (n2 := C * c1 - S * c3) hP t
  have hQ : Q (-(C * c2)) (C * c1 - S * c3) t = -(C * c2) * cos t + (C * c1 - S * c3) * sin t := rfl
  obtain ⟨E, eE⟩ : ∃ E, E = Complex.arg ⟨1 + C + (S * c1 + C * c3) + c3, S * c2⟩ := ⟨_, rfl⟩
  have E0 : 0 < E := by
    rw [eE]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hP.le) fun h => hP.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  obtain ⟨u, eu⟩ : ∃ u, u = half (-1) (S * c2) (-(C * c2)) (C * c1 - S * c3) c1 c2 c3 t := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = half 1 (S * c2) (-(C * c2)) (C * c1 - S * c3) S 0 C t := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ h, h = depth (S * c2) (-(C * c2)) (C * c1 - S * c3) r t := ⟨_, rfl⟩
  have parts := x1_parts hS h2 ub uc t0 t1 inside
  rw [← eE, ← eu, ← ev] at parts
  obtain ⟨area, f1, f2⟩ := x1_closed x0 y0 x1 y1 x2 y2 hS h2 ub uc t0 t1 inside r0 r1 eh eE eu ev
  have area' : sph_area #[0, 0, 1] #[c1, c2, c3] #[S, 0, C] = -(2 * E) := by
    rw [← area]
    show (2.0 : ℝ) * Complex.arg ⟨1.0 + (0 * c1 + 0 * c2 + 1 * c3) + (c1 * S + c2 * 0 + c3 * C) + (S * 0 + 0 * 0 + C * 1),
        0 * (c2 * C - c3 * 0) + 0 * (c3 * S - c1 * C) + 1 * (c1 * 0 - c2 * S)⟩ =
      -((2.0 : ℝ) * Complex.arg ⟨1.0 + (0 * S + 0 * 0 + 1 * C) + (S * c1 + 0 * c2 + C * c3) + (c1 * 0 + c2 * 0 + c3 * 1),
        0 * (0 * c3 - C * c2) + 0 * (C * c1 - S * c3) + 1 * (S * c2 - 0 * c1)⟩)
    rw [← mul_neg, ← x1_flip (by linarith)]
    congr 3 <;> ring
  unfold depth at eh
  unfold half at eu ev
  generalize hρ : rho (S * c2) (-(C * c2)) (C * c1 - S * c3) t = ρ at *
  generalize hq : Q (-(C * c2)) (C * c1 - S * c3) t = q at *
  have h0 : 0 < h := by
    rw [eh]
    have : cos r < 1 := by have := cos_lt_cos_of_nonneg_of_le_pi le_rfl r1.le r0; rwa [cos_zero] at this
    have := inv_pos.mpr g0
    have w : 0 < 1 + q * ρ⁻¹ := by
      have a := (abs_lt.mp gq).1
      have : 0 < (ρ + q) * ρ⁻¹ := mul_pos (by linarith) this
      rwa [add_mul, mul_inv_cancel₀ g0.ne'] at this
    exact mul_pos (sqrt_pos.mpr (by linarith)) (inv_pos.mpr (sqrt_pos.mpr w))
  obtain ⟨s, g, s0, s1, gs0, gs1, gp, hg, sg, x1', x2', gc, gs, D1, D2, D3⟩ := x1_sides hS h2 ub uc st inside hQ g0 g2
  have sum : 1 - h + h / (2 * E) * (2 * u) + h / (2 * E) * (2 * v) = 1 := by
    rw [show u = E - v by linarith]; field_simp; ring
  have b1 : face_to_bary pt #[#[x0, y0], #[x1, y1], #[x2, y2]] = #[1 - h, h / (2 * E) * (2 * u), h / (2 * E) * (2 * v)] := by
    rw [hpt, f1]; exact x1_bary _ _ _ _ _ _ _ _ _ sum (fun e => plane (by linear_combination e))
  have b2 : face_to_bary pt #[#[x0, y0], #[x2, y2], #[x1, y1]] = #[1 - h, h / (2 * E) * (2 * v), h / (2 * E) * (2 * u)] := by
    rw [hpt, f1, add_right_comm, add_right_comm ((1 - h) * y0)]
    exact x1_bary _ _ _ _ _ _ _ _ _ (by linarith) (fun e => plane (by linear_combination -e))
  have hC : 0 < 1 + C := by nlinarith only [sq_pos_of_pos hS, ub]
  have hc3 : 0 < 1 + c3 := by nlinarith only [sq_nonneg c1, sq_pos_of_pos h2, uc]
  have hh : 1 - (1 - h) = h := by ring
  have hk : |S * c1 + 0 * c2 + C * c3| ≤ 1 := by
    rw [abs_le]; constructor
    · linarith only [sq_nonneg (S + c1), sq_nonneg (C + c3), sq_nonneg c2, ub, uc]
    · linarith only [sq_nonneg (S - c1), sq_nonneg (C - c3), sq_nonneg c2, ub, uc]
  have w1 := x1_half_arc (v := v) (re := (1 + C) * (ρ - q) + S * c2 * (S * cos t + 0 * sin t)) (im := S * sin t) (J := C * (S * c1 + 0 * c2 + C * c3) - c3)
    (T := S * c2) (k := S * c2) (sg := sin g) (e := C) (X := S * c2 * S * cos t - C * q) (ρ := ρ) (s := s)
    (by rw [ev]; congr 2; ring) hP (mul_pos hS st) hC g0 s0 s1 x1' x2' (by
      rw [hQ]; linear_combination (S * c3 * sin t + (-(C * c2) * cos t + (C * c1 - S * c3) * sin t)) * ub) (h / (2 * E) * (2 * v) / h * (2 * E)) 1 (Or.inl rfl)
    (by field_simp) (by ring)
  have w2 := x1_half_arc (v := u) (re := (1 + c3) * (ρ - q) + S * c2 * (c1 * cos t + c2 * sin t)) (im := c2 * cos t - c1 * sin t) (J := c3 * (S * c1 + 0 * c2 + C * c3) - C)
    (T := S * c2) (k := -(S * c2)) (sg := sin g) (e := c3) (X := S * c2 * (c1 * cos t + c2 * sin t) - c3 * q) (ρ := ρ) (s := g - s)
    (by rw [eu]; congr 2; ring) hP inside hc3 g0 gs0 gs1 gc gs (by
      rw [hQ]; linear_combination (-(C * c2) * cos t + (C * c1 - S * c3) * sin t + (c2 * cos t - c1 * sin t) * C) * uc) (h / (2 * E) * (2 * u) / h * (-(2 * E))) (-1) (Or.inr rfl)
    (by field_simp) (by ring)
  have len : length (cross #[S, 0, C] #[c1, c2, c3]) = sin g := by
    show length #[0 * c3 - C * c2, C * c1 - S * c3, S * c2 - 0 * c1] = _
    rw [x1_length, sg]; congr 1; ring
  have len' : length (cross #[c1, c2, c3] #[S, 0, C]) = sin g := by
    show length #[c2 * C - c3 * 0, c3 * S - c1 * C, c1 * 0 - c2 * S] = _
    rw [x1_length, sg]; congr 1; ring
  have tri : dot #[0, 0, 1] (cross #[S, 0, C] #[c1, c2, c3]) = S * c2 := by
    show 0 * (0 * c3 - C * c2) + 0 * (C * c1 - S * c3) + 1 * (S * c2 - 0 * c1) = _
    ring
  have tri' : dot #[0, 0, 1] (cross #[c1, c2, c3] #[S, 0, C]) = -(S * c2) := by
    show 0 * (c2 * C - c3 * 0) + 0 * (c3 * S - c1 * C) + 1 * (c1 * 0 - c2 * S) = _
    ring
  have o1 : dot #[0, 0, 1] #[S, 0, C] = C := by rw [x1_dots]; ring
  have o1' : dot #[S, 0, C] #[0, 0, 1] = C := by rw [x1_dots]; ring
  have o2 : dot #[0, 0, 1] #[c1, c2, c3] = c3 := by rw [x1_dots]; ring
  have o2' : dot #[c1, c2, c3] #[0, 0, 1] = c3 := by rw [x1_dots]; ring
  have o3 : dot #[S, 0, C] #[c1, c2, c3] = S * c1 + 0 * c2 + C * c3 := x1_dots _ _ _ _ _ _
  have o3' : dot #[c1, c2, c3] #[S, 0, C] = S * c1 + 0 * c2 + C * c3 := by rw [x1_dots]; ring
  have ne : ∀ {x : ℝ}, x ≤ 1 - 1e-14 → ¬ x > 1 - 1.0e-14 := fun h => by norm_num at h ⊢; linarith
  have side : slerp #[S, 0, C] #[c1, c2, c3] (2 / g * (s / 2)) = #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] := by
    rw [show 2 / g * (s / 2) = s / g by ring, x1_slerp (by linear_combination ub) uc hg gp, D1, D2, D3]
  have side' : slerp #[c1, c2, c3] #[S, 0, C] (2 / g * ((g - s) / 2)) = #[S * c2 * cos t * ρ⁻¹, S * c2 * sin t * ρ⁻¹, -q * ρ⁻¹] := by
    rw [show 2 / g * ((g - s) / 2) = (g - s) / g by ring, x1_slerp uc (by linear_combination ub) (by rw [← hg, mul_comm c1, mul_comm c2, mul_comm c3]) gp, ← D1, ← D2, ← D3,
      sub_sub_cancel, add_comm (sin s * c1), add_comm (sin s * c2), add_comm (sin s * c3)]
  have way := x1_travel (t := t) hP g0 g2 r0 r1 eh
  refine ⟨by rw [hpt, f1, f2], fun far => ?_, fun far => ?_⟩
  · rw [b1] at far
    have k0 : 1 - h ≤ 1 - 1e-14 := far 0 (by simp)
    have k1 : h / (2 * E) * (2 * u) ≤ 1 - 1e-14 := far 1 (by simp)
    have k2 : h / (2 * E) * (2 * v) ≤ 1 - 1e-14 := far 2 (by simp)
    unfold snyder_inv
    simp only [b1, (x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2, ne k0, ne k1, ne k2, ite_false, area, len, tri, o1, o2', o3, lit1, lit2, hh, num_sin, num_acos, num_asin,
      num_atan2, clampF_eq hk, hg, w1, side, way, Id.run, pure]
  · rw [b2] at far
    have k0 : 1 - h ≤ 1 - 1e-14 := far 0 (by simp)
    have k1 : h / (2 * E) * (2 * v) ≤ 1 - 1e-14 := far 1 (by simp)
    have k2 : h / (2 * E) * (2 * u) ≤ 1 - 1e-14 := far 2 (by simp)
    unfold snyder_inv
    simp only [b2, (x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2, ne k0, ne k1, ne k2, ite_false, area', len', tri', o2, o1', o3', lit1, lit2, hh, num_sin, num_acos, num_asin,
      num_atan2, clampF_eq hk, hg, w2, side', way, Id.run, pure]

theorem x1_inv_turned {p1 p2 p3 q1 q2 q3 : ℝ} (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1)
    (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) (pt : Array ℝ) (face : Array (Array ℝ)) :
    let R := fun v => mat_vec (turn p1 p2 p3 q1 q2 q3) v
    snyder_inv pt face #[R #[a1, a2, a3], R #[b1, b2, b3], R #[c1, c2, c3]] = R (snyder_inv pt face #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]]) ∧
      ∃ x y z, snyder_inv pt face #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]] = #[x, y, z] := by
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
  have hangle : ∀ x y z x' y' z', angle (R #[x, y, z]) (R #[x', y', z']) = angle #[x, y, z] #[x', y', z'] := fun x y z x' y' z' => by
    unfold angle
    simp only [hlen, hscale, x1_scales, hsub, hadd, x1_subs, x1_adds]
  have hslerp : ∀ x y z x' y' z' k, slerp (R #[x, y, z]) (R #[x', y', z']) k = R (slerp #[x, y, z] #[x', y', z'] k) := fun x y z x' y' z' k => by
    unfold slerp
    simp only [hangle, hscale, x1_scales, hadd]
    split
    · have lerps : ∀ a b c x y z k : ℝ, lerp #[a, b, c] #[x, y, z] k = #[a + k * (x - a), b + k * (y - b), c + k * (z - c)] := fun _ _ _ _ _ _ _ => rfl
      rw [hR, hR, lerps, lerps]
      refine Eq.trans ?_ (hR _ _ _).symm
      exact ext3 (by ring) (by ring) (by ring)
    · rfl
  have trip : ∀ x y z x' y' z' k : ℝ, ∃ u v w, slerp #[x, y, z] #[x', y', z'] k = #[u, v, w] := fun x y z x' y' z' k => by
    unfold slerp
    simp only
    split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  have harea : ∀ x y z x' y' z' x'' y'' z'', sph_area (R #[x, y, z]) (R #[x', y', z']) (R #[x'', y'', z'']) = sph_area #[x, y, z] #[x', y', z'] #[x'', y'', z''] :=
    x1_turn_area hp hq hpq
  have hvd : ∀ x y z x' y' z', vector_difference (R #[x, y, z]) (R #[x', y', z']) = vector_difference #[x, y, z] #[x', y', z'] := fun x y z x' y' z' => by
    unfold vector_difference
    simp only [hsub, hadd, x1_subs, x1_adds, hlen]
  unfold snyder_inv
  simp only [(x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2, hcross, show cross #[b1, b2, b3] #[c1, c2, c3] = #[b2 * c3 - b3 * c2, b3 * c1 - b1 * c3, b1 * c2 - b2 * c1] from rfl,
    hdot, hlen, harea, hslerp]
  generalize (2.0 : ℝ) / _ * _ = k
  obtain ⟨u, v, w, e⟩ := trip b1 b2 b3 c1 c2 c3 k
  simp only [e, hvd, hslerp]
  constructor
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · split
    · exact ⟨_, _, _, rfl⟩
    · split
      · exact ⟨_, _, _, rfl⟩
      · split
        · exact ⟨_, _, _, rfl⟩
        · exact trip _ _ _ _ _ _ _

/-- A triangle that turns left stands at the pole after a rotation, with the place between its two sides. -/
theorem x1_stand {a1 a2 a3 b1 b2 b3 c1 c2 c3 v1 v2 v3 : ℝ}
    (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1)
    (left : 0 < triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3]) (h1 : 0 < triple #[v1, v2, v3] #[a1, a2, a3] #[b1, b2, b3])
    (h2 : 0 < triple #[v1, v2, v3] #[c1, c2, c3] #[a1, a2, a3]) :
    ∃ p1 p2 p3 q1 q2 q3 S C d1 d2 d3 w1 w2 w3 : ℝ, p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1 ∧ q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 ∧ p1 * q1 + p2 * q2 + p3 * q3 = 0 ∧
      mat_vec (turn p1 p2 p3 q1 q2 q3) #[a1, a2, a3] = #[0, 0, 1] ∧ mat_vec (turn p1 p2 p3 q1 q2 q3) #[b1, b2, b3] = #[S, 0, C] ∧
      mat_vec (turn p1 p2 p3 q1 q2 q3) #[c1, c2, c3] = #[d1, d2, d3] ∧ mat_vec (turn p1 p2 p3 q1 q2 q3) #[v1, v2, v3] = #[w1, w2, w3] ∧
      0 < S ∧ 0 < d2 ∧ S ^ 2 + C ^ 2 = 1 ∧ d1 ^ 2 + d2 ^ 2 + d3 ^ 2 = 1 ∧ w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 1 ∧ 0 < w2 ∧ 0 < d2 * w1 - d1 * w2 := by
  have left : 0 < a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1) := left
  have h1 : 0 < v1 * (a2 * b3 - a3 * b2) + v2 * (a3 * b1 - a1 * b3) + v3 * (a1 * b2 - a2 * b1) := h1
  have h2 : 0 < v1 * (c2 * a3 - c3 * a2) + v2 * (c3 * a1 - c1 * a3) + v3 * (c1 * a2 - c2 * a1) := h2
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
  have hqq : (a2 * p3 - a3 * p2) ^ 2 + (a3 * p1 - a1 * p3) ^ 2 + (a1 * p2 - a2 * p1) ^ 2 = 1 := by
    linear_combination (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) * ha + hpp - (a1 * p1 + a2 * p2 + a3 * p3) * hap
  have hpq : p1 * (a2 * p3 - a3 * p2) + p2 * (a3 * p1 - a1 * p3) + p3 * (a1 * p2 - a2 * p1) = 0 := by ring
  have m1 : a1 = p2 * (a1 * p2 - a2 * p1) - p3 * (a3 * p1 - a1 * p3) := by linear_combination (-a1) * hpp + p1 * hap
  have m2 : a2 = p3 * (a2 * p3 - a3 * p2) - p1 * (a1 * p2 - a2 * p1) := by linear_combination (-a2) * hpp + p2 * hap
  have m3 : a3 = p1 * (a3 * p1 - a1 * p3) - p2 * (a2 * p3 - a3 * p2) := by linear_combination (-a3) * hpp + p3 * hap
  have hR : ∀ x y z, mat_vec (turn p1 p2 p3 (a2 * p3 - a3 * p2) (a3 * p1 - a1 * p3) (a1 * p2 - a2 * p1)) #[x, y, z] =
      #[p1 * x + p2 * y + p3 * z, s * (x * (a2 * b3 - a3 * b2) + y * (a3 * b1 - a1 * b3) + z * (a1 * b2 - a2 * b1)), a1 * x + a2 * y + a3 * z] := fun x y z => by
    have : mat_vec (turn p1 p2 p3 (a2 * p3 - a3 * p2) (a3 * p1 - a1 * p3) (a1 * p2 - a2 * p1)) #[x, y, z] =
      #[p1 * x + p2 * y + p3 * z, (a2 * p3 - a3 * p2) * x + (a3 * p1 - a1 * p3) * y + (a1 * p2 - a2 * p1) * z,
        (p2 * (a1 * p2 - a2 * p1) - p3 * (a3 * p1 - a1 * p3)) * x + (p3 * (a2 * p3 - a3 * p2) - p1 * (a1 * p2 - a2 * p1)) * y +
          (p1 * (a3 * p1 - a1 * p3) - p2 * (a2 * p3 - a3 * p2)) * z] := rfl
    rw [this, ← m1, ← m2, ← m3, q]
  have norm : ∀ x y z, (p1 * x + p2 * y + p3 * z) ^ 2 + (s * (x * (a2 * b3 - a3 * b2) + y * (a3 * b1 - a1 * b3) + z * (a1 * b2 - a2 * b1))) ^ 2 +
      (a1 * x + a2 * y + a3 * z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := fun x y z => by
    have := (x1_turn hpp hqq hpq).1 x y z x y z
    simp only [hR, x1_dots] at this
    linear_combination this
  have ext3 : ∀ {x y z x' y' z' : ℝ}, x = x' → y = y' → z = z' → #[x, y, z] = #[x', y', z'] := fun h h' h'' => by rw [h, h', h'']
  have z0 : s * (b1 * (a2 * b3 - a3 * b2) + b2 * (a3 * b1 - a1 * b3) + b3 * (a1 * b2 - a2 * b1)) = 0 := by ring
  have pb : p1 * b1 + p2 * b2 + p3 * b3 = s * (1 - C ^ 2) := by rw [e1, e2, e3]; linear_combination s * hb + s * C * hC
  refine ⟨p1, p2, p3, a2 * p3 - a3 * p2, a3 * p1 - a1 * p3, a1 * p2 - a2 * p1, p1 * b1 + p2 * b2 + p3 * b3, a1 * b1 + a2 * b2 + a3 * b3, _, _, _, _, _, _,
    hpp, hqq, hpq, (hR _ _ _).trans (ext3 (by linear_combination hap) (by ring) (by linear_combination ha)), (hR _ _ _).trans (ext3 rfl z0 rfl), hR _ _ _, hR _ _ _,
    by rw [pb]; positivity, mul_pos s0 (lt_of_lt_of_eq left (by ring)), ?_, (norm _ _ _).trans hc, (norm _ _ _).trans hv, mul_pos s0 h1, ?_⟩
  · have := norm b1 b2 b3
    rw [z0, hb] at this; linear_combination this
  · rw [← q, ← q]
    refine lt_of_lt_of_eq h2 ?_
    linear_combination (-(v1 * (c2 * a3 - c3 * a2) + v2 * (c3 * a1 - c1 * a3) + v3 * (c1 * a2 - c2 * a1))) * hpp +
      (p1 * (v2 * c3 - v3 * c2) + p2 * (v3 * c1 - v1 * c3) + p3 * (v1 * c2 - v2 * c1)) * hap

/-- **The inverse of Snyder's map undoes it** (`isea`, `ivea`, `tsea`, `dsea`). `a`, `b`, `c` are the corners of any triangle of the
unit sphere, `(x0, y0)`, `(x1, y1)`, `(x2, y2)` those of any triangle of the plane that is not flat, and `v` is a point of the sphere seen
from `a` between `b` and `c`. If its image is not within `1e-14` of a corner, where the code answers the corner, then the inverse
gives back `v` exactly. -/
theorem _root_.ProjModel.Gen.projections.polyhedral.x1_snyder_back {a1 a2 a3 b1 b2 b3 c1 c2 c3 v1 v2 v3 x0 y0 x1 y1 x2 y2 : ℝ}
    (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1)
    (plane : (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0) ≠ 0)
    (inside : (0 < triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] ∧ 0 < triple #[v1, v2, v3] #[a1, a2, a3] #[b1, b2, b3] ∧
        0 < triple #[v1, v2, v3] #[c1, c2, c3] #[a1, a2, a3]) ∨
      (triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] < 0 ∧ triple #[v1, v2, v3] #[a1, a2, a3] #[b1, b2, b3] < 0 ∧
        triple #[v1, v2, v3] #[c1, c2, c3] #[a1, a2, a3] < 0)) :
    let sph := #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]]
    let face := #[#[x0, y0], #[x1, y1], #[x2, y2]]
    (∀ i ∈ [(0 : ℤ), 1, 2], Rs.idx (face_to_bary (snyder_fwd #[v1, v2, v3] sph face) face) i ≤ 1 - 1e-14) →
      snyder_inv (snyder_fwd #[v1, v2, v3] sph face) face sph = #[v1, v2, v3] := by
  intro sph face far
  have inj : ∀ {p1 p2 p3 q1 q2 q3 : ℝ}, p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1 → q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 → p1 * q1 + p2 * q2 + p3 * q3 = 0 → ∀ {x y z x' y' z' : ℝ},
      mat_vec (turn p1 p2 p3 q1 q2 q3) #[x, y, z] = mat_vec (turn p1 p2 p3 q1 q2 q3) #[x', y', z'] → #[x, y, z] = #[x', y', z'] :=
    fun {p1 p2 p3 q1 q2 q3} hp hq hpq {x y z x' y' z'} e => by
    have k := (x1_turn hp hq hpq).1
    have k1 := k x y z x y z
    have k2 := k x y z x' y' z'
    have k3 := k x' y' z' x' y' z'
    simp only [e] at k1 k2
    rw [k3, x1_dots, x1_dots] at k1 k2
    have s : (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2 = 0 := by linear_combination 2 * k2 - k1
    have s1 : x - x' = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith only [s, sq_nonneg (y - y'), sq_nonneg (z - z')]) (sq_nonneg _))
    have s2 : y - y' = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith only [s, sq_nonneg (x - x'), sq_nonneg (z - z')]) (sq_nonneg _))
    have s3 : z - z' = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith only [s, sq_nonneg (x - x'), sq_nonneg (y - y')]) (sq_nonneg _))
    rw [sub_eq_zero.mp s1, sub_eq_zero.mp s2, sub_eq_zero.mp s3]
  rcases inside with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · obtain ⟨p1, p2, p3, q1, q2, q3, S, C, d1, d2, d3, w1, w2, w3, hp, hq, hpq, ra, rb, rc, rv, hS, hd, ub, uc, uw, hw, ins⟩ := x1_stand ha hb hc hv h h1 h2
    obtain ⟨r, t, i1, x1_i2, i3⟩ := x1_polar uw hw
    have s0 := sin_pos_of_pos_of_lt_pi r.1 r.2
    have f := x1_snyder_turned hp hq hpq v1 v2 v3 a1 a2 a3 b1 b2 b3 c1 c2 c3 face
    obtain ⟨g, x, y, z, e⟩ := x1_inv_turned hp hq hpq a1 a2 a3 b1 b2 b3 c1 c2 c3 (snyder_fwd #[v1, v2, v3] sph face) face
    simp only [ra, rb, rc, rv] at f g
    have k := (x1_back (r := arccos w3) (t := Complex.arg ⟨w1, w2⟩) x0 y0 x1 y1 x2 y2 hS hd ub uc t.1 t.2 (by
      refine pos_of_mul_pos_left (b := sin (arccos w3)) (lt_of_lt_of_eq ins ?_) s0.le
      linear_combination d1 * i3 - d2 * x1_i2) r.1 r.2 plane (pt := snyder_fwd #[v1, v2, v3] sph face) (by rw [i1, x1_i2, i3]; exact f.symm)).2.1 far
    rw [i1, x1_i2, i3] at k
    rw [e]
    refine inj hp hq hpq ?_
    rw [← e, rv, ← k]
    exact g.symm
  · have sw : ∀ x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ, triple #[x1, x2, x3] #[z1, z2, z3] #[y1, y2, y3] = -triple #[x1, x2, x3] #[y1, y2, y3] #[z1, z2, z3] :=
      fun x1 x2 x3 y1 y2 y3 z1 z2 z3 => by
      show x1 * (z2 * y3 - z3 * y2) + x2 * (z3 * y1 - z1 * y3) + x3 * (z1 * y2 - z2 * y1) = -(x1 * (y2 * z3 - y3 * z2) + x2 * (y3 * z1 - y1 * z3) + x3 * (y1 * z2 - y2 * z1))
      ring
    obtain ⟨p1, p2, p3, q1, q2, q3, S, C, d1, d2, d3, w1, w2, w3, hp, hq, hpq, ra, rc, rb, rv, hS, hd, ub, uc, uw, hw, ins⟩ := x1_stand ha hc hb hv
      (by rw [sw]; exact neg_pos.mpr h) (by rw [sw]; exact neg_pos.mpr h2) (by rw [sw]; exact neg_pos.mpr h1)
    obtain ⟨r, t, i1, x1_i2, i3⟩ := x1_polar uw hw
    have s0 := sin_pos_of_pos_of_lt_pi r.1 r.2
    have f := x1_snyder_turned hp hq hpq v1 v2 v3 a1 a2 a3 b1 b2 b3 c1 c2 c3 face
    obtain ⟨g, x, y, z, e⟩ := x1_inv_turned hp hq hpq a1 a2 a3 b1 b2 b3 c1 c2 c3 (snyder_fwd #[v1, v2, v3] sph face) face
    simp only [ra, rb, rc, rv] at f g
    obtain ⟨m, -, k⟩ := x1_back (r := arccos w3) (t := Complex.arg ⟨w1, w2⟩) x0 y0 x2 y2 x1 y1 hS hd ub uc t.1 t.2 (by
      refine pos_of_mul_pos_left (b := sin (arccos w3)) (lt_of_lt_of_eq ins ?_) s0.le
      linear_combination d1 * i3 - d2 * x1_i2) r.1 r.2 (fun e => plane (by linear_combination -e)) rfl
    rw [i1, x1_i2, i3] at k m
    have f' : snyder_fwd #[v1, v2, v3] sph face = snyder_fwd #[w1, w2, w3] #[#[0, 0, 1], #[S, 0, C], #[d1, d2, d3]] #[#[x0, y0], #[x2, y2], #[x1, y1]] := f.symm.trans m.symm
    rw [← f'] at k
    have k := k far
    rw [e]
    refine inj hp hq hpq ?_
    rw [← e, rv, ← k]
    exact g.symm

/-- `isea`, `ivea`, `tsea`, `dsea` there and back, on a sphere, turned as the parameters of orientation say. The search gives the
triangle `T` for the place, the place is strictly between its two sides from the first corner, and on the net `T` is the first
triangle that holds the image. The forward answers and the inverse gives back the longitude and the latitude exactly. -/
theorem _root_.ProjModel.Gen.projections.polyhedral.x1_round_trip (o : polyhedral.Poly ℝ) (sphere : o.ellipsoidal = false) {lat lon azi : ℝ}
    (ho : o.orient = (orient_matrix lat lon azi).1) (ho' : o.orient_inv = (orient_matrix lat lon azi).2) (hr : o.rq ≠ 0) (i : ℤ) (T : Tri ℝ)
    {before after : List (Tri ℝ)} (hT : Rs.idx o.tris i = T) (net : o.tris.toList = before ++ T :: after)
    {a1 a2 a3 b1 b2 b3 c1 c2 c3 l p x0 y0 x1 y1 x2 y2 : ℝ}
    (corners : T.sph = #[#[a1, a2, a3], #[b1, b2, b3], #[c1, c2, c3]]) (flat : T.face = #[#[x0, y0], #[x1, y1], #[x2, y2]])
    (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = 1) (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1)
    (plane : (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0) ≠ 0) (hl : -π < l ∧ l ≤ π) (hp : |p| < π / 2) (pole : 1e-49 ≤ cos p)
    (found : find_triangle o.tris (o.to_cart l p) = some i)
    (inside : (0 < triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] ∧ 0 < triple (o.to_cart l p) #[a1, a2, a3] #[b1, b2, b3] ∧
        0 < triple (o.to_cart l p) #[c1, c2, c3] #[a1, a2, a3]) ∨
      (triple #[a1, a2, a3] #[b1, b2, b3] #[c1, c2, c3] < 0 ∧ triple (o.to_cart l p) #[a1, a2, a3] #[b1, b2, b3] < 0 ∧
        triple (o.to_cart l p) #[c1, c2, c3] #[a1, a2, a3] < 0))
    (far : ∀ i ∈ [(0 : ℤ), 1, 2], Rs.idx (face_to_bary (snyder_fwd (o.to_cart l p) T.sph T.face) T.face) i ≤ 1 - 1e-14)
    (first : ∀ t ∈ before, ∃ i ∈ [(0 : ℤ), 1, 2], Rs.idx (face_to_bary (snyder_fwd (o.to_cart l p) T.sph T.face) t.face) i < -BARY_EPS)
    (holds : ∀ i ∈ [(0 : ℤ), 1, 2], -BARY_EPS ≤ Rs.idx (face_to_bary (snyder_fwd (o.to_cart l p) T.sph T.face) T.face) i) :
    ∃ x y, o.forward l p = .ok (x, y) ∧ o.inverse x y = .ok (l, p) := by
  obtain ⟨p1, p2, p3, q1, q2, q3, hpp, hqq, hpq, rows⟩ : ∃ p1 p2 p3 q1 q2 q3 : ℝ, p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1 ∧ q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 ∧
      p1 * q1 + p2 * q2 + p3 * q3 = 0 ∧ (orient_matrix lat lon azi).1 = turn p1 p2 p3 q1 q2 q3 := by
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
  obtain ⟨m1, e1⟩ : ∃ m, m = p2 * q3 - p3 * q2 := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ m, m = p3 * q1 - p1 * q3 := ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ m, m = p1 * q2 - p2 * q1 := ⟨_, rfl⟩
  have ext3 : ∀ {x y z x' y' z' : ℝ}, x = x' → y = y' → z = z' → #[x, y, z] = #[x', y', z'] := fun h h' h'' => by rw [h, h', h'']
  have col : (orient_matrix lat lon azi).2 = #[#[p1, q1, m1], #[p2, q2, m2], #[p3, q3, m3]] := by
    have : (orient_matrix lat lon azi).2 = (fun M : Array (Array ℝ) => #[#[Rs.idx (Rs.idx M 0) 0, Rs.idx (Rs.idx M 1) 0, Rs.idx (Rs.idx M 2) 0],
      #[Rs.idx (Rs.idx M 0) 1, Rs.idx (Rs.idx M 1) 1, Rs.idx (Rs.idx M 2) 1], #[Rs.idx (Rs.idx M 0) 2, Rs.idx (Rs.idx M 1) 2, Rs.idx (Rs.idx M 2) 2]]) (orient_matrix lat lon azi).1 := rfl
    rw [this, rows, e1, e2, e3]; rfl
  have cart : o.to_cart l p = #[p1 * (cos p * cos l) + p2 * (cos p * sin l) + p3 * sin p, q1 * (cos p * cos l) + q2 * (cos p * sin l) + q3 * sin p,
      m1 * (cos p * cos l) + m2 * (cos p * sin l) + m3 * sin p] := by
    unfold polyhedral.Poly.to_cart
    simp only [sphere, Bool.false_eq_true, ite_false, ho, rows]
    rw [e1, e2, e3]
    rfl
  have c11 : p1 ^ 2 + q1 ^ 2 + m1 ^ 2 = 1 := by
    rw [e1]; linear_combination (p2 ^ 2 + p3 ^ 2) * hqq + (1 - q1 ^ 2) * hpp - (p2 * q2 + p3 * q3 - p1 * q1) * hpq
  have c22 : p2 ^ 2 + q2 ^ 2 + m2 ^ 2 = 1 := by
    rw [e2]; linear_combination (p3 ^ 2 + p1 ^ 2) * hqq + (1 - q2 ^ 2) * hpp - (p3 * q3 + p1 * q1 - p2 * q2) * hpq
  have c33 : p3 ^ 2 + q3 ^ 2 + m3 ^ 2 = 1 := by
    rw [e3]; linear_combination (p1 ^ 2 + p2 ^ 2) * hqq + (1 - q3 ^ 2) * hpp - (p1 * q1 + p2 * q2 - p3 * q3) * hpq
  have c12 : p1 * p2 + q1 * q2 + m1 * m2 = 0 := by
    rw [e1, e2]; linear_combination (p2 * q1 + p1 * q2) * hpq - p1 * p2 * hqq - q1 * q2 * hpp
  have c23 : p2 * p3 + q2 * q3 + m2 * m3 = 0 := by
    rw [e2, e3]; linear_combination (p3 * q2 + p2 * q3) * hpq - p2 * p3 * hqq - q2 * q3 * hpp
  have c31 : p3 * p1 + q3 * q1 + m3 * m1 = 0 := by
    rw [e3, e1]; linear_combination (p1 * q3 + p3 * q1) * hpq - p3 * p1 * hqq - q3 * q1 * hpp
  have undo : ∀ x y z, mat_vec #[#[p1, q1, m1], #[p2, q2, m2], #[p3, q3, m3]] #[p1 * x + p2 * y + p3 * z, q1 * x + q2 * y + q3 * z, m1 * x + m2 * y + m3 * z] = #[x, y, z] := fun x y z => by
    show #[p1 * (p1 * x + p2 * y + p3 * z) + q1 * (q1 * x + q2 * y + q3 * z) + m1 * (m1 * x + m2 * y + m3 * z),
      p2 * (p1 * x + p2 * y + p3 * z) + q2 * (q1 * x + q2 * y + q3 * z) + m2 * (m1 * x + m2 * y + m3 * z),
      p3 * (p1 * x + p2 * y + p3 * z) + q3 * (q1 * x + q2 * y + q3 * z) + m3 * (m1 * x + m2 * y + m3 * z)] = _
    exact ext3 (by linear_combination x * c11 + y * c12 + z * c31) (by linear_combination x * c12 + y * c22 + z * c23) (by linear_combination x * c31 + y * c23 + z * c33)
  have hv := (x1_turn hpp hqq hpq).1 (cos p * cos l) (cos p * sin l) (sin p) (cos p * cos l) (cos p * sin l) (sin p)
  have hw : (p1 * (cos p * cos l) + p2 * (cos p * sin l) + p3 * sin p) ^ 2 + (q1 * (cos p * cos l) + q2 * (cos p * sin l) + q3 * sin p) ^ 2 +
      (m1 * (cos p * cos l) + m2 * (cos p * sin l) + m3 * sin p) ^ 2 = 1 := by
    linear_combination (cos p * cos l) ^ 2 * c11 + (cos p * sin l) ^ 2 * c22 + sin p ^ 2 * c33 + 2 * (cos p * cos l) * (cos p * sin l) * c12 +
      2 * (cos p * sin l) * sin p * c23 + 2 * sin p * (cos p * cos l) * c31 + cos p ^ 2 * sin_sq_add_cos_sq l + sin_sq_add_cos_sq p
  have home : o.to_lonlat (o.to_cart l p) = .ok (l, p) := by
    have s1 := abs_sin_lt_one hp
    have hp' := abs_lt.mp hp
    unfold polyhedral.Poly.to_lonlat polyhedral.aasin polyhedral.aatan2 ATOL
    rw [cart, ho', col, undo]
    simp only [(x1_i0 _ _ _).1, (x1_i0 _ _ _).2.1, (x1_i0 _ _ _).2.2, num_abs, lit1, not_le.mpr s1, ge_iff_le, ite_false, sphere, Bool.false_eq_true, num_asin,
      arcsin_sin hp'.1.le hp'.2.le, pure_ok, ok_bind, num_atan2]
    rw [ite_eq_right, arg_polar (by linarith) hl.1 hl.2]
    rintro ⟨h1, h2⟩
    have k1 := abs_lt.mp h1
    have k2 := abs_lt.mp h2
    have b1 : (cos p * sin l) ^ 2 ≤ (1.0e-50) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have b2 : (cos p * cos l) ^ 2 ≤ (1.0e-50) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have b3 : (1e-49 : ℝ) ^ 2 ≤ cos p ^ 2 := pow_le_pow_left₀ (by norm_num) pole 2
    have b4 : cos p ^ 2 = (cos p * sin l) ^ 2 + (cos p * cos l) ^ 2 := by linear_combination -cos p ^ 2 * sin_sq_add_cos_sq l
    norm_num at b1 b2 b3
    linarith
  have there : snyder_inv (snyder_fwd (o.to_cart l p) T.sph T.face) T.face T.sph = o.to_cart l p := by
    rw [corners, flat] at far ⊢
    rw [cart] at far inside ⊢
    exact x1_snyder_back ha hb hc hw plane inside far
  obtain ⟨X, Y, hXY⟩ : ∃ X Y, snyder_fwd (o.to_cart l p) T.sph T.face = #[X, Y] := by
    unfold snyder_fwd bary_to_face
    simp only
    split <;> exact ⟨_, _, rfl⟩
  rw [hXY] at first holds there
  refine ⟨(X - o.x_off) * o.rq, (Y - o.y_off) * o.rq, ?_, ?_⟩
  · unfold polyhedral.Poly.forward polyhedral.Poly.project_net
    simp only [found, Rs.okOr, ok_bind, pure_ok, hT, hXY]
    rfl
  · unfold polyhedral.Poly.inverse
    rw [mul_div_cancel_right₀ _ hr, mul_div_cancel_right₀ _ hr, sub_add_cancel, sub_add_cancel]
    simp only [← Array.forIn_toList, net]
    clear net
    induction before with
    | nil =>
      have h := And.intro (And.intro (holds 0 (by simp)) (holds 1 (by simp))) (holds 2 (by simp))
      simp only [List.nil_append, List.forIn_cons, ge_iff_le, h, and_self, ite_true, there, home, ok_bind, pure_ok]
    | cons t rest ih =>
      have h : ¬ ((-BARY_EPS ≤ Rs.idx (face_to_bary #[X, Y] t.face) 0 ∧ -BARY_EPS ≤ Rs.idx (face_to_bary #[X, Y] t.face) 1) ∧
          -BARY_EPS ≤ Rs.idx (face_to_bary #[X, Y] t.face) 2) := by
        rintro ⟨⟨h0, h1⟩, h2⟩
        obtain ⟨i, hi, hh⟩ := first t (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> exact absurd hh (not_lt.mpr (by assumption))
      simp only [List.cons_append, List.forIn_cons, ge_iff_le, h, ite_false, ok_bind, pure_ok]
      exact ih fun t ht => first t (List.mem_cons_of_mem _ ht)

end ProjModel.X1SnyderBack
