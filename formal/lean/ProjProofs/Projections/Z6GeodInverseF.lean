import ProjProofs.Projections.Z6GeodInverseE

/-! # `geodesic`: the short line of `inverse_start` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

/-- On the auxiliary sphere, less than half a turn of arc is less than half a turn of longitude. -/
theorem z6_sphere_range {g ep sa ca : ℝ} (N : Numbers g ep sa ca) (sp : 0 < sa) {t1 t2 : ℝ} (h : t1 ≤ t2) (hp : t2 - t1 < π) :
    0 ≤ lonSphere sa ca t1 t2 ∧ lonSphere sa ca t1 t2 < π ∧
      cosB sa ca t2 * cosB sa ca t1 * sin (lonSphere sa ca t1 t2) = sa * sin (t2 - t1) ∧
      cosB sa ca t2 * cosB sa ca t1 * cos (lonSphere sa ca t1 t2) = cos t1 * cos t2 + sa ^ 2 * (sin t1 * sin t2) := by
  have key (t : ℝ) : cosB sa ca t * cosB sa ca t1 * sin (lonSphere sa ca t1 t) = sa * sin (t - t1) ∧
      cosB sa ca t * cosB sa ca t1 * cos (lonSphere sa ca t1 t) = cos t1 * cos t + sa ^ 2 * (sin t1 * sin t) := by
    obtain ⟨e1, e2⟩ := N.x3_sphere t1 t
    obtain ⟨p0, q0⟩ := N.x3_cosB t1
    have q1 : cosB sa ca t1 ^ 2 = cos t1 ^ 2 + sa ^ 2 * sin t1 ^ 2 := by
      rw [q0, mul_pow, show ca ^ 2 = 1 - sa ^ 2 by linarith [N.one]]
      linear_combination -(sa ^ 2) * sin_sq_add_cos_sq t1
    constructor
    · rw [sin_sub, mul_sub, ← mul_assoc, e2, show sa * (cos t * sin t1) = cos t * (sa * sin t1) by ring, e1]
      field_simp
      rw [q1]; ring
    · rw [show sa ^ 2 * (sin t1 * sin t) = sa * sin t1 * (sa * sin t) by ring, e2, e1]
      field_simp
      rw [q1]; ring
  have zero : lonSphere sa ca t1 t1 = 0 := by unfold lonSphere; simp
  have cont : Continuous (lonSphere sa ca t1) :=
    continuous_iff_continuousAt.mpr fun u => (N.x3_sphere_cont.integral_hasStrictDerivAt t1 u).hasDerivAt.continuousAt
  refine ⟨?_, ?_, key t2⟩
  · unfold lonSphere
    exact intervalIntegral.integral_nonneg h fun u _ => div_nonneg sp.le (sq_nonneg _)
  · by_contra z
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc h cont.continuousOn ⟨by rw [zero]; exact pi_pos.le, not_lt.mp z⟩
    have k := (key t).1
    rw [e, sin_pi, mul_zero] at k
    have s0 := (mul_eq_zero.mp k.symm).resolve_left sp.ne'
    rcases eq_or_lt_of_le ht.1 with q | q
    · rw [← q, zero] at e; exact pi_pos.ne e
    · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])).ne' s0

theorem z6_ep_small {f : ℝ} (hf : |f| ≤ 1 / 100) : |f * (2 - f) / (1 - f) ^ 2| ≤ 206 / 100 * |f| := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g2 : 0 < (1 - f) ^ 2 := by have : 0 < 1 - f := by linarith
                                  positivity
  rw [abs_div, abs_mul, abs_of_pos (show 0 < 2 - f by linarith), abs_of_pos g2, div_le_iff₀ g2]
  have := abs_nonneg f
  nlinarith [mul_nonneg this (show 0 ≤ 206 / 100 * (1 - f) ^ 2 - (2 - f) by nlinarith)]

set_option maxHeartbeats 1000000 in
/-- The triangle of a short line on the sphere, as an arc of the auxiliary sphere. -/
theorem z6_short_frame {f s1 c1 s2 c2 ω H Z σ : ℝ} (hf : |f| ≤ 1 / 100) (s10 : s1 < 0) (c10 : 0 < c1) (c20 : 0 < c2) (u1 : c1 ^ 2 + s1 ^ 2 = 1)
    (u2 : c2 ^ 2 + s2 ^ 2 = 1) (o0 : 0 < ω) (o1 : ω < π) (hZ : Z = s1 * s2 + c1 * c2 * cos ω) (Z0 : 7 / 10 ≤ Z)
    (hH : H = √((c2 * sin ω) ^ 2 + (c1 * s2 - s1 * c2 * cos ω) ^ 2)) (hσ : σ = Complex.arg ⟨Z, H⟩) :
    ∃ sa ca t1 t2, sa = c1 * c2 * sin ω / H ∧ 0 < sa ∧ 0 < ca ∧ sa ^ 2 + ca ^ 2 = 1 ∧ 0 < H ∧ H ^ 2 + Z ^ 2 = 1 ∧ 0 ≤ σ ∧ σ ≤ 10 / 7 * H ∧ t2 - t1 =
        σ ∧
      ca * sin t1 = s1 ∧ ca * cos t1 = c1 * ((c1 * s2 - s1 * c2 * cos ω) / H) ∧ ca * sin t2 = s2 ∧ ca * cos t2 = c2 *
          ((c1 * s2 * cos ω - s1 * c2) / H) ∧
      cosB sa ca t1 = c1 ∧ cosB sa ca t2 = c2 ∧ lonSphere sa ca t1 t2 = ω := by
  have so : 0 < sin ω := sin_pos_of_pos_of_lt_pi o0 o1
  have uo := sin_sq_add_cos_sq ω
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have fa := abs_nonneg f
  obtain ⟨N', hN⟩ : ∃ N', N' = c1 * s2 - s1 * c2 * cos ω := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = c1 * s2 * cos ω - s1 * c2 := ⟨_, rfl⟩
  rw [← hN] at hH
  have H0 : 0 < H := by rw [hH]; exact sqrt_pos.mpr (by positivity)
  have H2 : H ^ 2 = (c2 * sin ω) ^ 2 + N' ^ 2 := by rw [hH]; exact sq_sqrt (by positivity)
  have HZ : H ^ 2 + Z ^ 2 = 1 := by
    rw [H2, hZ, hN]
    linear_combination c2 ^ 2 * uo + (c2 ^ 2 * cos ω ^ 2 + s2 ^ 2) * u1 + u2
  obtain ⟨sa, hsa⟩ : ∃ sa, sa = c1 * c2 * sin ω / H := ⟨_, rfl⟩
  have sp : 0 < sa := by rw [hsa]; positivity
  have W : N' ^ 2 + (s1 * c2 * sin ω) ^ 2 = (1 - sa ^ 2) * H ^ 2 := by
    rw [hsa, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ (pow_pos H0 2).ne', H2]
    linear_combination (c2 * sin ω) ^ 2 * u1
  have pos : 0 < 1 - sa ^ 2 := by
    have : 0 < (1 - sa ^ 2) * H ^ 2 := by
      rw [← W]
      have := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero s10.ne c20.ne') so.ne')
      positivity
    exact pos_of_mul_pos_left this (sq_nonneg H)
  obtain ⟨ca, hca⟩ : ∃ ca, ca = √(1 - sa ^ 2) := ⟨_, rfl⟩
  have ca0 : 0 < ca := by rw [hca]; exact sqrt_pos.mpr pos
  have ca2 : ca ^ 2 = 1 - sa ^ 2 := by rw [hca]; exact sq_sqrt pos.le
  have one : sa ^ 2 + ca ^ 2 = 1 := by linarith
  have N := z6_numbers hf one sp.ne'
  have n1 : s1 ^ 2 + (c1 * (N' / H)) ^ 2 = ca ^ 2 := by
    have : ca ^ 2 * H ^ 2 = (s1 ^ 2 + (c1 * (N' / H)) ^ 2) * H ^ 2 := by
      rw [ca2, ← W, mul_div_assoc', div_pow, add_mul, div_mul_cancel₀ _ (pow_pos H0 2).ne', H2]
      linear_combination -(N' ^ 2) * u1
    exact (mul_right_cancel₀ (pow_pos H0 2).ne' this).symm
  obtain ⟨t1, st1, ct1⟩ := x3_j_unit (y := s1) (x := c1 * (N' / H)) (Or.inl s10.ne)
  simp only [norm2, id_run, id_pure, num_hypot, num_div, n1, sqrt_sq ca0.le] at st1 ct1
  have Zp : 0 < Z := by linarith
  have trig : cos σ = Z ∧ sin σ = H := by
    obtain ⟨b1, b2⟩ := x3_t_atan H Z (Or.inl Zp.ne')
    rw [num_atan2, ← hσ, show Z ^ 2 + H ^ 2 = 1 by linarith, sqrt_one, div_one] at b1 b2
    exact ⟨b1, b2⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; exact Complex.arg_nonneg_iff.mpr H0.le
  have σ1 : σ < π / 2 := by
    rw [hσ]; exact (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < (⟨Z, H⟩ : ℂ).re from Zp)))).2
  have σ2 : σ ≤ 10 / 7 * H := by
    refine (le_tan σ0 σ1).trans ?_
    rw [tan_eq_sin_div_cos, trig.1, trig.2, div_le_iff₀ Zp]
    nlinarith
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = t1 + σ := ⟨_, rfl⟩
  have x1 : ca * sin t1 = s1 := by rw [st1]; field_simp
  have x2 : ca * cos t1 = c1 * (N' / H) := by rw [ct1]; field_simp
  have x3 : ca * sin t2 = s2 := by
    rw [ht2, sin_add, trig.1, trig.2, mul_add, ← mul_assoc, ← mul_assoc, x1, x2, mul_assoc, div_mul_cancel₀ _ H0.ne', hZ, hN]
    linear_combination s2 * u1
  have x4 : ca * cos t2 = c2 * (M / H) := by
    rw [ht2, cos_add, trig.1, trig.2, mul_sub, ← mul_assoc, ← mul_assoc, x1, x2]
    have : c1 * N' * Z - s1 * H ^ 2 = c2 * M := by
      rw [hN, hM]
      linear_combination (-s1) * HZ + Z * s2 * u1 + s1 * u2 + (Z * s1 + s2) * hZ
    field_simp
    linear_combination this
  have cB1 : cosB sa ca t1 = c1 := by
    refine (pow_left_inj₀ (N.x3_cosB t1).1.le c10.le two_ne_zero).mp ?_
    rw [(N.x3_cosB t1).2, x2]
    linear_combination n1 + one - u1
  have cB2 : cosB sa ca t2 = c2 := by
    refine (pow_left_inj₀ (N.x3_cosB t2).1.le c20.le two_ne_zero).mp ?_
    rw [(N.x3_cosB t2).2, show (ca * cos t2) ^ 2 = ca ^ 2 - s2 ^ 2 by rw [← x3]; linear_combination ca ^ 2 * sin_sq_add_cos_sq t2]
    linarith
  have le12 : t1 ≤ t2 := by rw [ht2]; linarith
  have gap : t2 - t1 = σ := by rw [ht2]; ring
  obtain ⟨w0, w1, w2, w3⟩ := z6_sphere_range N sp le12 (by rw [gap]; linarith [pi_pos])
  obtain ⟨w, hw⟩ : ∃ w, w = lonSphere sa ca t1 t2 := ⟨_, rfl⟩
  have same : w = ω := by
    rw [← hw] at w0 w1 w3
    have k0 : 0 < c1 * c2 * ca ^ 2 := by positivity
    have W' : N' ^ 2 + (s1 * c2 * sin ω) ^ 2 = ca ^ 2 * H ^ 2 := by rw [W, ca2]
    have NM : N' * M + c1 * c2 * sin ω ^ 2 * s1 * s2 = cos ω * (ca ^ 2 * H ^ 2) := by
      rw [← W', hM, hN]; linear_combination (s1 * s2 * c1 * c2 - s1 ^ 2 * c2 ^ 2 * cos ω) * uo
    have cw : c1 * c2 * ca ^ 2 * cos w = c1 * c2 * ca ^ 2 * cos ω := by
      rw [cB1, cB2] at w3
      have e : c1 * c2 * ca ^ 2 * cos w = (ca * cos t1) * (ca * cos t2) + sa ^ 2 * ((ca * sin t1) * (ca * sin t2)) := by
          linear_combination ca ^ 2 * w3
      rw [e, x1, x2, x3, x4, hsa]
      field_simp
      linear_combination NM
    exact injOn_cos ⟨w0, w1.le⟩ ⟨o0.le, o1.le⟩ (mul_left_cancel₀ k0.ne' cw)
  refine ⟨sa, ca, t1, t2, hsa, sp, ca0, one, H0, HZ, σ0, σ2, gap, x1, by rw [← hN]; exact x2, x3, by rw [← hM]; exact x4, cB1, cB2, by
      rw [← hw]; exact same⟩

set_option maxHeartbeats 1000000 in
/-- Along a short arc, the speed stays near the speed `D` at the mean latitude. -/
theorem z6_short_speed {f ep sa ca t1 t2 s1 c1 s2 c2 D σ : ℝ} (N : Numbers (1 - f) ep sa ca) (eps : |ep| ≤ 206 / 100 * |f|) (hf : |f| ≤ 1 / 100)
    (ca0 : 0 < ca)
    (one : sa ^ 2 + ca ^ 2 = 1) (c10 : 0 < c1) (c20 : 0 < c2) (u1 : c1 ^ 2 + s1 ^ 2 = 1) (u2 : c2 ^ 2 + s2 ^ 2 = 1) (gap : t2 - t1 = σ) (σ0 : 0 ≤ σ)
    (σs : σ ≤ 1 / 70) (x1 : ca * sin t1 = s1) (x3 : ca * sin t2 = s2) (cB1 : cosB sa ca t1 = c1) (cB2 : cosB sa ca t2 = c2)
    (hD : D = √(1 + ep * ((s1 + s2) ^ 2 / ((s1 + s2) ^ 2 + (c1 + c2) ^ 2)))) : ∀ x, t1 ≤ x → x ≤ t2 → |speedB ep ca x - D| ≤ 225 / 100 * |f| * σ := by
  have eps0 := abs_le.mp (eps.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
  obtain ⟨m, hm⟩ : ∃ m, m = (s1 + s2) ^ 2 / ((s1 + s2) ^ 2 + (c1 + c2) ^ 2) := ⟨_, rfl⟩
  rw [← hm] at hD
  have hz (x : ℝ) : |ca * sin x| ≤ 1 := abs_le_of_sq_le_sq
      (by rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left (sin_sq_le_one x) (sq_nonneg ca), sq_nonneg sa]) one_pos.le
  have ca1 : ca ≤ 1 := (sq_le_one_iff₀ ca0.le).mp (by linarith [sq_nonneg sa])
  have arc (x y : ℝ) : |ca * sin x - ca * sin y| ≤ |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos ca0]
    calc _ ≤ 1 * |x - y| := mul_le_mul ca1 (abs_sin_sub_sin_le x y) (abs_nonneg _) one_pos.le
      _ = _ := one_mul _
  have PQ : 0 < (s1 + s2) ^ 2 + (c1 + c2) ^ 2 := by positivity
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ 1 := by rw [hm, div_le_one PQ]; linarith [sq_nonneg (c1 + c2)]
  have root : 0 ≤ 1 + ep * m := by linarith [mul_nonneg m0 (show 0 ≤ ep + 3 / 100 by linarith)]
  have D2 : D ^ 2 = 1 + ep * m := by rw [hD]; exact sq_sqrt root
  have D0 : 98 / 100 ≤ D := by rw [hD]; refine le_sqrt_of_sq_le ?_; linarith [mul_nonneg m0 (show 0 ≤ ep + 3 / 100 by linarith)]
  have cc : |c2 - c1| ≤ σ := by
    have a1 := z6_cosB_low N t1 t2
    have a2 := z6_cosB_low N t2 t1
    rw [cB1, cB2, gap, abs_of_nonneg σ0] at a1
    rw [cB1, cB2, abs_sub_comm, gap, abs_of_nonneg σ0] at a2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ss : |s2 - s1| ≤ σ := by
    have := arc t2 t1
    rwa [x1, x3, gap, abs_of_nonneg σ0] at this
  intro x b1 b2
  obtain ⟨q0, q2⟩ := N.x3_speedB x
  obtain ⟨y, hy⟩ : ∃ y, y = ca * sin x := ⟨_, rfl⟩
  have y1 := hz x
  have y2 := arc x t1
  have y3 := arc x t2
  rw [x1, ← hy, abs_of_nonneg (show 0 ≤ x - t1 by linarith)] at y2
  rw [x3, ← hy, abs_sub_comm x, abs_of_nonneg (show 0 ≤ t2 - x by linarith)] at y3
  rw [← hy] at y1
  rw [show ca ^ 2 * ep * sin x ^ 2 = ep * y ^ 2 by rw [hy]; ring] at q2
  have y11 := abs_le.mp y1
  have q1 : 98 / 100 ≤ speedB ep ca x := by
    have : (98 / 100) ^ 2 ≤ speedB ep ca x ^ 2 := by
      rw [q2]
      have : y ^ 2 ≤ 1 := by have := sq_le_sq' y11.1 y11.2; linarith
      linarith [mul_nonneg (sq_nonneg y) (show 0 ≤ ep + 3 / 100 by linarith)]
    exact (pow_le_pow_iff_left₀ (by norm_num) q0.le two_ne_zero).mp this
  have mid : |m - y ^ 2| ≤ 21 / 10 * σ := by
    obtain ⟨r, hr⟩ : ∃ r, r = (s2 - s1) ^ 2 + (c2 - c1) ^ 2 := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; positivity
    have r1 : r ≤ 2 * σ ^ 2 := by
      have a1 := sq_le_sq' (by linarith [(abs_le.mp ss).1]) (abs_le.mp ss).2
      have a2 := sq_le_sq' (by linarith [(abs_le.mp cc).1]) (abs_le.mp cc).2
      linarith
    have r2 : (s1 + s2) ^ 2 + (c1 + c2) ^ 2 = 4 - r := by rw [hr]; linear_combination 2 * u1 + 2 * u2
    have σσ : σ ^ 2 ≤ σ / 70 := by linarith [mul_le_mul_of_nonneg_left σs σ0]
    have P4 : (s1 + s2) ^ 2 ≤ 4 := by linarith [sq_nonneg (c1 + c2)]
    have e : m - y ^ 2 = (s1 + s2) ^ 2 * r / (4 * (4 - r)) + ((s1 + s2) / 2 - y) * ((s1 + s2) / 2 + y) := by
      rw [hm, r2]
      have : 4 - r ≠ 0 := by rw [← r2]; exact PQ.ne'
      field_simp; ring
    have a1 : |(s1 + s2) ^ 2 * r / (4 * (4 - r))| ≤ 3 / 100 * σ := by
      have k : 0 < 4 * (4 - r) := by rw [← r2]; positivity
      rw [abs_of_nonneg (by positivity), div_le_iff₀ k]
      have : r ≤ σ / 35 := by linarith
      linarith [mul_le_mul P4 this r0 (by norm_num), mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) σ0]
    have a2 : |(s1 + s2) / 2 - y| ≤ σ := by
      have b3 := abs_le.mp y2; have b4 := abs_le.mp y3
      rw [abs_le]; constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]
    have a3 : |(s1 + s2) / 2 + y| ≤ 2 := by
      have s1b : |s1| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg c1]) one_pos.le
      have s2b : |s2| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg c2]) one_pos.le
      have b3 := abs_le.mp s1b; have b4 := abs_le.mp s2b
      rw [abs_le]; constructor <;> linarith [b3.1, b3.2, b4.1, b4.2, y11.1, y11.2]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul ((s1 + s2) / 2 - y)]
    linarith [mul_le_mul a2 a3 (abs_nonneg _) σ0]
  have fac : (speedB ep ca x - D) * (speedB ep ca x + D) = -(ep * (m - y ^ 2)) := by
    rw [show (speedB ep ca x - D) * (speedB ep ca x + D) = speedB ep ca x ^ 2 - D ^ 2 by ring, q2, D2]; ring
  have h1 : |speedB ep ca x - D| * (speedB ep ca x + D) = |ep| * |m - y ^ 2| := by
    rw [← abs_of_pos (show 0 < speedB ep ca x + D by linarith), ← abs_mul, fac, abs_neg, abs_mul]
  have h2 := mul_le_mul eps mid (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show 196 / 100 ≤ speedB ep ca x + D by linarith) (abs_nonneg (speedB ep ca x - D))
  have h4 : 0 ≤ |f| * σ := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **A short arc.** Two places are joined on the sphere by the arc `σ` for a difference of longitude `ω`, and `D` is the speed at the mean
latitude. Then the arc of geodesic with the same azimuths has the length `σ D` within `225/100 |f| σ² + 11 |n|^7 σ`, and the difference of longitude
`(1 - f) D ω` as near. -/
theorem z6_short_arc {f s1 c1 s2 c2 ω H Z D σ : ℝ} (hf : |f| ≤ 1 / 100) (s10 : s1 < 0) (c10 : 0 < c1) (c20 : 0 < c2) (u1 : c1 ^ 2 + s1 ^ 2 = 1)
    (u2 : c2 ^ 2 + s2 ^ 2 = 1) (o0 : 0 < ω) (o1 : ω < π) (hZ : Z = s1 * s2 + c1 * c2 * cos ω) (Z0 : 7 / 10 ≤ Z)
    (hH : H = √((c2 * sin ω) ^ 2 + (c1 * s2 - s1 * c2 * cos ω) ^ 2)) (hσ : σ = Complex.arg ⟨Z, H⟩) (small : H ≤ 1 / 100)
    (hD : D = √(1 + f * (2 - f) / (1 - f) ^ 2 * ((s1 + s2) ^ 2 / ((s1 + s2) ^ 2 + (c1 + c2) ^ 2)))) :
    ∃ s' L', Link f s1 c1 (c2 * sin ω / H) ((c1 * s2 - s1 * c2 * cos ω) / H) s2 c2 (c1 * sin ω / H) ((c1 * s2 * cos ω - s1 * c2) / H) s' L' ∧
      |σ * D - s'| ≤ 225 / 100 * |f| * σ ^ 2 + 11 * |f / (2 - f)| ^ 7 * σ ∧
      |L' - (1 - f) * D * ω| * c2 ≤ 228 / 100 * |f| * σ * (π * H) + 36 * |f| * |f / (2 - f)| ^ 6 * σ ∧ 0 ≤ σ ∧ σ ≤ 10 / 7 * H := by
  obtain ⟨sa, ca, t1, t2, hsa, sp, ca0, one, H0, HZ, σ0, σ2, gap, x1, x2, x3, x4, cB1, cB2, same⟩ :=
    z6_short_frame hf s10 c10 c20 u1 u2 o0 o1 hZ Z0 hH hσ
  have so : 0 < sin ω := sin_pos_of_pos_of_lt_pi o0 o1
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have fa := abs_nonneg f
  have H2 : H ^ 2 = (c2 * sin ω) ^ 2 + (c1 * s2 - s1 * c2 * cos ω) ^ 2 := by rw [hH]; exact sq_sqrt (by positivity)
  have N := z6_numbers hf one sp.ne'
  have le12 : t1 ≤ t2 := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = lonSphere sa ca t1 t2 := ⟨_, rfl⟩
  rw [← hw] at same
  obtain ⟨ep, hep⟩ : ∃ ep, ep = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  have eps := z6_ep_small hf
  rw [← hep] at eps hD N
  have speed := z6_short_speed N eps hf ca0 one c10 c20 u1 u2 gap σ0 (by linarith) x1 x3 cB1 cB2 hD
  have n1' := z6_third_small hf
  obtain ⟨kk, sm⟩ := x3_t_third hf N.toArc
  have n0 := abs_nonneg (f / (2 - f))
  have contS : Continuous (speedB ep ca) := by unfold speedB; fun_prop
  have contB : Continuous fun u => sa / cosB sa ca u ^ 2 := N.x3_sphere_cont
  refine ⟨_, _, ⟨sa, ca, t1, t2, ca0, sp.ne', one, by rw [hsa]; ring, by rw [hsa]; ring, x1.symm, x3.symm, x2.symm, x4.symm, rfl, 0, by
    rw [Int.cast_zero, mul_zero, add_zero]⟩, ?_, ?_, σ0, σ2⟩
  · rw [← hep]
    have len := x3_s_length kk sm n1' t1 t2
    rw [gap, abs_of_nonneg σ0] at len
    have i1 : |(∫ u in t1..t2, speedB ep ca u) - D * σ| ≤ 225 / 100 * |f| * σ * σ := by
      have e : (∫ u in t1..t2, speedB ep ca u) - D * σ = ∫ u in t1..t2, (speedB ep ca u - D) := by
        rw [intervalIntegral.integral_sub (contS.intervalIntegrable _ _) (by simp), intervalIntegral.integral_const, gap, smul_eq_mul]; ring
      have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := t1) (b := t2) (f := fun u => speedB ep ca u - D) (C := 225 / 100 * |f| * σ)
        (fun u hu => by rw [Set.uIoc_of_le le12] at hu; exact speed u hu.1.le hu.2)
      rw [gap, abs_of_nonneg σ0, Real.norm_eq_abs] at key
      rw [e]; exact key
    change |_ - _ - ∫ u in t1..t2, speedB ep ca u| ≤ _ at len
    have b1 := abs_le.mp i1; have b2 := abs_le.mp len
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · rw [← hep]
    have gapL := N.x3_lon_gap 0 t1 t2
    rw [← hw, same] at gapL
    have lon := x3_s_lon kk sm n1' le_rfl (by linarith) t1 t2
    rw [gap, abs_of_nonneg σ0] at lon
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫ u in t1..t2, (2 - f) / (1 + (1 - f) * √(1 + ca ^ 2 * ep * sin u ^ 2)) := ⟨_, rfl⟩
    rw [← hJ] at gapL lon
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = seriesLon (third (ca ^ 2 * ep)) (f / (2 - f)) t2 - seriesLon (third (ca ^ 2 * ep)) (f / (2 - f)) t1 := ⟨_, rfl⟩
    rw [← hΔ] at lon
    have i2 : |lonAt (1 - f) ep sa ca 0 t1 t2 - (1 - f) * D * ω| ≤ (1 - f) * (225 / 100 * |f| * σ) * ω := by
      have e : lonAt (1 - f) ep sa ca 0 t1 t2 - (1 - f) * D * ω = ∫ u in t1..t2, (1 - f) * (speedB ep ca u - D) * (sa / cosB sa ca u ^ 2) := by
        rw [← same, hw]
        unfold lonAt lonSphere
        rw [zero_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
        · congr 1; funext u; ring
        · refine Continuous.intervalIntegrable ?_ _ _
          have : (fun u => (1 - f) * sa * speedB ep ca u / cosB sa ca u ^ 2) = fun u => (1 - f) * speedB ep ca u * (sa / cosB sa ca u ^ 2) := by
              funext u; ring
          rw [this]; fun_prop
        · exact (contB.const_mul _).intervalIntegrable _ _
      have key := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := t1) (b := t2)
        (f := fun u => (1 - f) * (speedB ep ca u - D) * (sa / cosB sa ca u ^ 2))
        (g := fun u => (1 - f) * (225 / 100 * |f| * σ) * (sa / cosB sa ca u ^ 2)) le12
        (Filter.Eventually.of_forall fun u hu => by
          have q : 0 ≤ sa / cosB sa ca u ^ 2 := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos g0, abs_of_nonneg q]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (speed u hu.1.le hu.2) g0.le) q)
        ((contB.const_mul _).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul] at key
      change _ ≤ _ * lonSphere sa ca t1 t2 at key
      rw [← hw, same, Real.norm_eq_abs] at key
      rw [e]; exact key
    have wide : ω * c2 ≤ π * H := by
      rcases le_or_gt 0 (cos ω) with z | z
      · have o2 : ω ≤ π / 2 := by
          by_contra q
          exact absurd z (not_le.mpr (cos_neg_of_pi_div_two_lt_of_lt (not_le.mp q) (by linarith [pi_pos])))
        have a1 := mul_le_sin o0.le o2
        have a2 : c2 * sin ω ≤ H := abs_le_of_sq_le_sq' (by rw [H2]; linarith [sq_nonneg (c1 * s2 - s1 * c2 * cos ω)]) H0.le |>.2
        have a3 : ω ≤ π / 2 * sin ω := by
          have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ π / 2 by positivity)
          rwa [show π / 2 * (2 / π * ω) = ω by field_simp] at this
        have := pi_pos
        linarith [mul_le_mul_of_nonneg_right a3 c20.le, mul_le_mul_of_nonneg_left a2 (show 0 ≤ π / 2 by positivity), mul_pos this H0]
      · have a1 : Z ≤ s1 * s2 := by rw [hZ]; linarith [mul_neg_of_pos_of_neg (mul_pos c10 c20) z]
        have a2 : Z ^ 2 ≤ s2 ^ 2 := by
          have : Z ^ 2 ≤ (s1 * s2) ^ 2 := by gcongr
          rw [mul_pow] at this
          have q : s1 ^ 2 * s2 ^ 2 = s2 ^ 2 - c1 ^ 2 * s2 ^ 2 := by linear_combination s2 ^ 2 * u1
          linarith [mul_nonneg (sq_nonneg c1) (sq_nonneg s2)]
        have a3 : c2 ≤ H := abs_le_of_sq_le_sq' (by linarith) H0.le |>.2
        exact mul_le_mul o1.le a3 c20.le pi_pos.le
    have sa1 : |sa| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg ca]) one_pos.le
    have c21 : c2 ≤ 1 := (sq_le_one_iff₀ c20.le).mp (by linarith [sq_nonneg s2])
    have e : lonT f (third (ca ^ 2 * ep)) (f / (2 - f)) sa ca t1 t2 - (1 - f) * D * ω =
        (lonAt (1 - f) ep sa ca 0 t1 t2 - (1 - f) * D * ω) - f * sa * (Δ - J) := by
      unfold lonT
      rw [← hw, same, ← hΔ, gapL]; ring
    rw [e]
    have i3 : |f * sa * (Δ - J)| ≤ |f| * (36 * |f / (2 - f)| ^ 6 * σ) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ |f| * 1 * (36 * |f / (2 - f)| ^ 6 * σ) := mul_le_mul (mul_le_mul_of_nonneg_left sa1 fa) lon (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add i2 i3)) c20.le).trans ?_
    have q1 : 0 ≤ |f| * (36 * |f / (2 - f)| ^ 6 * σ) := by positivity
    have q2 := mul_le_mul_of_nonneg_left c21 q1
    have q3 : (1 - f) * (225 / 100 * |f| * σ) * ω * c2 ≤ 228 / 100 * |f| * σ * (π * H) := by
      have t0 : 0 ≤ |f| * σ := by positivity
      have t1 : 0 ≤ |f| * σ * (π * H) := by have := pi_pos; positivity
      have t2 := mul_le_mul_of_nonneg_left wide t0
      have t3 : 0 ≤ |f| * σ * (ω * c2) := by positivity
      calc _ = (1 - f) * (225 / 100) * (|f| * σ * (ω * c2)) := by ring
        _ ≤ 228 / 100 * (|f| * σ * (ω * c2)) := mul_le_mul_of_nonneg_right (by linarith) t3
        _ ≤ 228 / 100 * (|f| * σ * (π * H)) := by linarith
        _ = _ := by ring
    rw [add_mul]
    linarith

end ProjModel.Z6Geod
