import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.stere.s01

/-! # `stere`, `ups`: the stereographic projection -/

namespace ProjModel.Gen.projections.stere

open Real LemmasB

/-- What `build` stores for `+proj=stere` on the sphere. -/
structure Stere.BuiltSphere (o : Stere ℝ) : Prop where
  ellips : o.ellips = false
  akm1 : 0 < o.akm1
  oblique : o.mode = .Oblique → |o.phi0| < π / 2 ∧ o.sinph0 = sin o.phi0 ∧ o.cosph0 = cos o.phi0

theorem eps_pos : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num

/-- `S / (1 + C) = tan (z / 2)`. -/
theorem dist_facts {S C : ℝ} (hC : 0 < 1 + C) (h : S ^ 2 + C ^ 2 = 1) :
    sin (2 * arctan (S / (1 + C))) = S ∧ cos (2 * arctan (S / (1 + C))) = C := by
  have e : 1 + (S / (1 + C)) ^ 2 = 2 / (1 + C) := by
    field_simp
    linarith
  have hs : √(1 + (S / (1 + C)) ^ 2) ^ 2 = 2 / (1 + C) := by rw [sq_sqrt (by positivity), e]
  have hp : 0 < √(1 + (S / (1 + C)) ^ 2) := by positivity
  constructor
  · rw [sin_two_mul, sin_arctan, cos_arctan]
    rw [show 2 * (S / (1 + C) / √(1 + (S / (1 + C)) ^ 2)) * (1 / √(1 + (S / (1 + C)) ^ 2)) =
      2 * (S / (1 + C)) / √(1 + (S / (1 + C)) ^ 2) ^ 2 by field_simp, hs]
    field_simp
  · rw [cos_two_mul, cos_arctan, div_pow, hs]
    field_simp
    ring

/-- Sphere, all four modes: wherever the forward answers, farther than `EPS10` from the origin, the inverse gives the
point back. -/
theorem Stere.sphere_round_trip (self : Stere ℝ) (hb : self.BuiltSphere) (lam phi x y : ℝ) (h1 : -π < lam)
    (h2 : lam ≤ π) (hp : |phi| < π / 2) (far : EPS10 < √(x ^ 2 + y ^ 2))
    (ok : Stere.forward self lam phi = .ok (x, y)) : Stere.inverse self x y = .ok (lam, phi) := by
  have hE := eps_pos
  have hcos := cos_pos' hp
  have hp' := abs_lt.mp hp
  have hk := hb.akm1
  have far' : ¬ |√(x ^ 2 + y ^ 2)| ≤ (EPS10 : ℝ) := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact not_le.mpr far
  have okS : Stere.forward_sphere self lam phi = .ok (x, y) := by
    unfold Stere.forward at ok
    simp only [hb.ellips] at ok
    num_at ok
    cases h : Stere.forward_sphere self lam phi with
    | error e => rw [h] at ok; cases ok
    | ok v => rw [h] at ok; simpa using ok
  suffices inv : Stere.inverse_sphere self x y = .ok (lam, phi) by
    unfold Stere.inverse
    simp only [hb.ellips]
    num_goal
    simp only [inv]
  clear ok
  have side : ∀ K c : ℝ, 0 < K → 0 < c → x = K * (cos phi * sin lam) → ¬ c * cos phi * cos lam = 0 ∨ ¬ x = 0 := by
    intro K c hK hc hx
    by_contra hn
    rw [not_or, not_not, not_not] at hn
    have a : cos lam = 0 := by simpa [hc.ne', hcos.ne'] using hn.1
    have b : sin lam = 0 := by simpa [hx, hK.ne', hcos.ne'] using hn.2
    have := sin_sq_add_cos_sq lam
    rw [a, b] at this
    norm_num at this
  have polar : ∀ t : ℝ, |t| < π / 2 → 0 < tan (π / 4 + 1 / 2 * t) ∧
      2 * arctan (tan (π / 4 + 1 / 2 * t)) = π / 2 + t := by
    intro t ht
    have := abs_lt.mp ht
    refine ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
    rw [arctan_tan (by linarith) (by linarith)]
    ring
  unfold Stere.forward_sphere at okS
  unfold Stere.inverse_sphere
  cases hm : self.mode
  · -- South
    simp only [hm] at okS ⊢
    num_at okS; num_goal
    split at okS
    · cases okS
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    obtain ⟨hx, hy⟩ := okS
    obtain ⟨a, b⟩ := polar phi hp
    have hK : 0 < self.akm1 * tan (π / 4 + 1 / 2 * phi) := by positivity
    have hrh : √(x ^ 2 + y ^ 2) = self.akm1 * tan (π / 4 + 1 / 2 * phi) := by
      rw [← hx, ← hy, mul_comm (sin lam), sqrt_polar hK.le]
    have hxy : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨u, v⟩
      rw [u, v] at hrh
      simp at hrh
      rcases hrh with h | h <;> linarith
    rw [ite_eq_right far', ite_eq_right hxy, hrh, mul_div_cancel_left₀ _ hk.ne', b, add_comm, cos_add_pi_div_two,
      neg_neg, arcsin_sin' hp.le, arg_of hK hy.symm (by rw [← hx]; ring) h1 h2]
  · -- North
    simp only [hm] at okS ⊢
    num_at okS; num_goal
    split at okS
    · cases okS
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    obtain ⟨hx, hy⟩ := okS
    obtain ⟨a, b⟩ := polar (-phi) (by rwa [abs_neg])
    have hK : 0 < self.akm1 * tan (π / 4 + 1 / 2 * -phi) := by positivity
    have hrh : √(x ^ 2 + y ^ 2) = self.akm1 * tan (π / 4 + 1 / 2 * -phi) := by
      rw [← hx, ← hy, mul_neg, mul_neg (self.akm1 * _), neg_sq, mul_comm (sin lam), ← mul_neg, sqrt_polar hK.le]
    have hxy : ¬ (x = 0 ∧ -y = 0) := by
      rintro ⟨u, v⟩
      rw [u, neg_eq_zero.mp v, show √((0 : ℝ) ^ 2 + 0 ^ 2) = 0 by simp] at hrh
      exact hK.ne hrh
    rw [ite_eq_right far', ite_eq_right hxy, hrh, mul_div_cancel_left₀ _ hk.ne', b, add_comm, cos_add_pi_div_two,
      sin_neg, neg_neg, arcsin_sin' hp.le, arg_of hK (by rw [← hy]; ring) (by rw [← hx]; ring) h1 h2]
  · -- Oblique
    obtain ⟨h0, hs0, hc0⟩ := hb.oblique hm
    have hc0' := cos_pos' h0
    simp only [hm, hs0, hc0] at okS ⊢
    num_at okS; num_goal
    split at okS
    · cases okS
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    obtain ⟨hx, hy⟩ := okS
    have hC : 0 < 1 + sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam := by linarith [not_le.mp hv]
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth (div_pos hk hC) hc0' hp h1 h2 (by rw [← hx]; ring) hy.symm (hE.trans far)
    have hC0 := hC
    rw [add_assoc, ← hCd] at hrh hC
    obtain ⟨hsin, hcosz⟩ := dist_facts hC hSC
    have e : √(x ^ 2 + y ^ 2) / self.akm1 = S / (1 + C) := by rw [hrh]; field_simp
    rw [e]
    simp only [ite_eq_right far', hsin, hcosz, hphi, arcsin_sin' hp.le]
    have hs := side _ _ (div_pos hk hC0) hc0' (by rw [← hx]; ring)
    rw [← sphere_cos, ← hCd] at hs
    rw [ite_eq_left hs, mul_assoc x, hlam]
  · -- Equator
    simp only [hm] at okS ⊢
    num_at okS; num_goal
    split at okS
    · cases okS
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    obtain ⟨hx, hy⟩ := okS
    have hC : 0 < 1 + cos phi * cos lam := by linarith [not_le.mp hv]
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth_eq (div_pos hk hC) hp h1 h2 (by rw [← hx]; ring) hy.symm (hE.trans far)
    have hC0 := hC
    rw [← hCd] at hrh hC
    obtain ⟨hsin, hcosz⟩ := dist_facts hC hSC
    have e : √(x ^ 2 + y ^ 2) / self.akm1 = S / (1 + C) := by rw [hrh]; field_simp
    rw [e]
    simp only [ite_eq_right far', hsin, hcosz, hphi, arcsin_sin' hp.le]
    have hs := side _ 1 (div_pos hk hC0) one_pos (by rw [← hx]; ring)
    rw [one_mul, ← hCd] at hs
    rw [ite_eq_left hs, hlam]

/-! ## The ellipsoid -/

/-- The inverse iterates `phi ← g phi` until two values are under `CONV` apart, eight times at most, and answers the
last value. -/
theorem iterate_loop {R ε : Type} (g : ℝ → ℝ) (out : ℝ → R) (stop : ℝ → Prop) [DecidablePred stop] :
    ∀ (l : List ℤ) (a : ℝ), (∃ k < l.length, stop (g^[k] a)) →
      ∃ k < l.length, stop (g^[k] a) ∧
        forIn l ((none : Option R), a) (fun _ s => if stop s.2 then
          (Except.ok (ForInStep.done (some (out s.2), s.2)) : Except ε _) else .ok (.yield (none, g s.2))) =
          .ok (some (out (g^[k] a)), g^[k] a) := by
  intro l
  induction l with
  | nil => rintro a ⟨k, hk, -⟩; simp at hk
  | cons x l ih =>
    rintro a ⟨k, hk, hs⟩
    simp only [List.forIn_cons, bind, Except.bind]
    by_cases h : stop a
    · refine ⟨0, by simp, h, ?_⟩
      simp only [h, ite_true, pure, Except.pure, Function.iterate_zero, id]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
        cases k with
        | zero => exact absurd hs h
        | succ j => exact ⟨j, rfl⟩
      obtain ⟨m, hm, hms, hr⟩ := ih (g a) ⟨j, by simpa using hk, by simpa using hs⟩
      refine ⟨m + 1, by simpa using hm, by simpa using hms, ?_⟩
      simp only [h, ite_false, Function.iterate_succ, Function.comp]
      exact hr

/-- An iteration that shrinks the error by `q`, but for `d`. -/
theorem iterate_error {g : ℝ → ℝ} {φ q d : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (h : ∀ s, |g s - φ| ≤ q * |s - φ| + d) (a : ℝ) (k : ℕ) : |g^[k] a - φ| ≤ q ^ k * |a - φ| + d / (1 - q) := by
  have hp : 0 < 1 - q := by linarith
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp]
    have := h (g^[k] a)
    have h2 := mul_le_mul_of_nonneg_left ih hq0
    have e : q * (q ^ k * |a - φ| + d / (1 - q)) + d = q ^ (k + 1) * |a - φ| + d / (1 - q) := by
      field_simp; ring
    linarith

theorem gd_lipschitz (a b : ℝ) : |2 * arctan (exp a) - 2 * arctan (exp b)| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (f := fun t => 2 * arctan (exp t))
    (fun t _ => (((hasDerivAt_arctan (exp t)).comp t (hasDerivAt_exp t)).const_mul 2).hasDerivWithinAt)
    (fun t _ => ?_) (Set.mem_univ b) (Set.mem_univ a)
  · simpa only [Real.norm_eq_abs, one_mul] using this
  · have := exp_pos t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show 2 * (1 / (1 + exp t ^ 2) * exp t) = 2 * exp t / (1 + exp t ^ 2) by ring, div_le_one (by positivity)]
    nlinarith [sq_nonneg (exp t - 1)]

open projmath in
/-- `((1 + e sin φ) / (1 - e sin φ))^(e/2)` is `exp (e artanh (e sin φ))`. -/
theorem pow_shift {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (φ : ℝ) :
    ((1 + e * sin φ) / (1 - e * sin φ)) ^ (1 / 2 * e) = exp (shift e φ) := by
  have hm := abs_lt.mp (e_sin_lt h0 h1 φ)
  have hp : 0 < (1 + e * sin φ) / (1 - e * sin φ) := div_pos (by linarith) (by linarith)
  rw [rpow_def_of_pos hp]
  unfold shift
  rw [artanh_eq_half_log ⟨hm.1.le, hm.2.le⟩]
  congr 1
  ring

theorem artanh_odd {t : ℝ} (h : |t| < 1) : artanh (-t) = -artanh t := by
  have hs := abs_lt.mp h
  rw [artanh_eq_half_log ⟨by linarith, by linarith⟩, artanh_eq_half_log ⟨hs.1.le, hs.2.le⟩, ← mul_neg, ← log_inv,
    inv_div]
  congr 3
  ring

open projmath in
/-- One round of the inverse: `T` is `tan(π/4 + χ/2)`, `χ` the conformal latitude. -/
noncomputable def round (e T s : ℝ) : ℝ := 2 * arctan (T * exp (shift e s)) - π / 2

open projmath in
/-- A round shrinks the error by `e² / (1 - e²)`, but for the error `d` of `ln T`. -/
theorem round_shrinks {e T φ d : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (hφ : |φ| < π / 2) (hT : 0 < T)
    (hd : |log T + shift e φ - artanh (sin φ)| ≤ d) (s : ℝ) :
    |round e T s - φ| ≤ e ^ 2 / (1 - e ^ 2) * |s - φ| + d := by
  have hm := abs_lt.mp hφ
  have ht : tan (π / 4 + φ / 2) = exp (artanh (sin φ)) := by
    have := tan_quarter (φ := -φ) (by rwa [abs_neg])
    rw [sin_neg] at this
    rw [artanh_odd (abs_sin_lt_one hφ), neg_neg] at this
    rw [← this]; congr 1; ring
  have hφ' : 2 * arctan (exp (artanh (sin φ))) - π / 2 = φ := by
    rw [← ht, arctan_tan (by linarith) (by linarith)]; ring
  have e1 : round e T s = 2 * arctan (exp (log T + shift e s)) - π / 2 := by
    unfold round; rw [exp_add, exp_log hT]
  have a := gd_lipschitz (log T + shift e s) (artanh (sin φ))
  have b := abs_add_le (shift e s - shift e φ) (log T + shift e φ - artanh (sin φ))
  rw [show shift e s - shift e φ + (log T + shift e φ - artanh (sin φ)) = log T + shift e s - artanh (sin φ) by ring] at b
  have c := shift_lipschitz h0 h1 s φ
  conv_lhs => rw [e1, ← hφ']
  rw [sub_sub_sub_cancel_right]
  linarith

/-- For `e² ≤ 1/51`, every ellipsoid of the Earth, the inverse loop always ends within its eight rounds, and what it
answers is within `1.1 e² · 1e-10 + 1.1 d` of the latitude. -/
theorem round_loop {R ε : Type} {e T φ d : ℝ} (h0 : 0 ≤ e) (h1 : e ^ 2 ≤ 1 / 51) (hφ : |φ| < π / 2) (hT : 0 < T)
    (hd0 : d ≤ 1e-20) (hd : |log T + projmath.shift e φ - artanh (sin φ)| ≤ d) (a : ℝ) (ha : |a| ≤ 3 * π / 2)
    (out : ℝ → R) :
    ∃ s, |round e T s - φ| ≤ 1.1 * e ^ 2 * 1e-10 + 1.1 * d ∧
      forIn (Rs.rangeI 0 8).toList ((none : Option R), a) (fun _ s => if |s.2 - round e T s.2| < CONV then
          (Except.ok (ForInStep.done (some (out s.2), s.2)) : Except ε _) else .ok (.yield (none, round e T s.2))) =
        .ok (some (out s), s) := by
  have he1 : e < 1 := by nlinarith
  have hdp : 0 ≤ d := (abs_nonneg _).trans hd
  set q := e ^ 2 / (1 - e ^ 2) with hq
  have h2 : 0 < 1 - e ^ 2 := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 50 := by rw [hq, div_le_iff₀ h2]; linarith
  have hq2 : q ≤ 51 / 50 * e ^ 2 := by rw [hq, div_le_iff₀ h2]; nlinarith [sq_nonneg e]
  have hs := round_shrinks h0 he1 hφ hT hd
  have hC : (CONV : ℝ) = 1e-10 := by show (1.0e-10 : ℝ) = 1e-10; norm_num
  have hlen : (Rs.rangeI 0 8).toList.length = 8 := by simp [Rs.rangeI]
  have hstop : ∃ k < (Rs.rangeI 0 8).toList.length, |(round e T)^[k] a - round e T ((round e T)^[k] a)| < CONV := by
    refine ⟨7, by rw [hlen]; norm_num, ?_⟩
    have a1 := iterate_error hq0 (by linarith) hdp hs a 7
    have a2 := hs ((round e T)^[7] a)
    have a3 := abs_sub_le ((round e T)^[7] a) φ (round e T ((round e T)^[7] a))
    rw [abs_sub_comm φ] at a3
    have a4 : |a - φ| ≤ 8 := by
      have := abs_sub a φ
      linarith [pi_le_four]
    have a5 : q ^ 7 ≤ (1 / 50) ^ 7 := pow_le_pow_left₀ hq0 hq1 7
    have a6 : d / (1 - q) ≤ 2 * d := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have a7 : q ^ 7 * |a - φ| ≤ (1 / 50) ^ 7 * 8 := by gcongr
    rw [hC]
    have a8 : q * |(round e T)^[7] a - φ| ≤ 1 / 50 * |(round e T)^[7] a - φ| := by gcongr
    norm_num at *
    linarith
  obtain ⟨k, -, hk, hr⟩ := iterate_loop (R := R) (ε := ε) (round e T) out (fun s => |s - round e T s| < CONV) _ a hstop
  refine ⟨(round e T)^[k] a, ?_, hr⟩
  generalize (round e T)^[k] a = s at hk
  have b1 := hs s
  have b2 := abs_sub_le s (round e T s) φ
  rw [hC] at hk
  have b3 : (1 - q) * |round e T s - φ| ≤ q * 1e-10 + d := by nlinarith
  have b4 : 49 / 50 * |round e T s - φ| ≤ (1 - q) * |round e T s - φ| := by gcongr; linarith
  norm_num at *
  linarith

/-- What `build` stores for `+proj=stere` on an ellipsoid of the Earth; `χ₀` is the conformal latitude of the origin. -/
structure Stere.BuiltEllipsoid (o : Stere ℝ) (χ₀ : ℝ) : Prop where
  ellips : o.ellips = true
  e0 : 0 ≤ o.e
  e1 : o.e ^ 2 ≤ 1 / 51
  akm1 : 0 < o.akm1
  chi : |χ₀| < π / 2
  sin_x1 : (o.mode = .Oblique ∨ o.mode = .Equator) → o.sin_x1 = sin χ₀ ∧ o.cos_x1 = cos χ₀
  equator : o.mode = .Equator → χ₀ = 0

theorem arg_arctan {u v : ℝ} (hu : 0 < u) : Complex.arg ⟨u, v⟩ = arctan (v / u) := by
  have hc := cos_arctan_pos (v / u)
  have h1 := neg_pi_div_two_lt_arctan (v / u)
  have h2 := arctan_lt_pi_div_two (v / u)
  have hp := pi_pos
  refine arg_of (r := u / cos (arctan (v / u))) (by positivity) (by field_simp) ?_ (by linarith) (by linarith)
  have : sin (arctan (v / u)) = v / u * cos (arctan (v / u)) := by
    have h := tan_arctan (v / u)
    rwa [tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h
  rw [this]
  field_simp

open projmath in
/-- `ssfn` is `tan(π/4 + χ/2)`, `χ` the conformal latitude. -/
theorem ssfn_eq {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |φ| < π / 2) :
    0 < ssfn φ (sin φ) e ∧ log (ssfn φ (sin φ) e) + shift e φ - artanh (sin φ) = 0 := by
  have hm := abs_lt.mp h
  have hs := abs_lt.mp (abs_sin_lt_one h)
  have ht : tan (1 / 2 * (π / 2 + φ)) = exp (artanh (sin φ)) := by
    have := tan_quarter (φ := -φ) (by rwa [abs_neg])
    rw [sin_neg] at this
    rw [artanh_odd (abs_sin_lt_one h), neg_neg] at this
    rw [← this]; congr 1; ring
  have hsh : shift e (-φ) = -shift e φ := by
    unfold shift
    rw [sin_neg, mul_neg, artanh_odd (e_sin_lt h0 h1 φ), mul_neg]
  have hp := pow_shift h0 h1 (-φ)
  rw [sin_neg, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, hsh] at hp
  have e1 : ssfn φ (sin φ) e = exp (artanh (sin φ) - shift e φ) := by
    unfold ssfn
    simp only [Id.run]
    num_goal
    rw [mul_comm (sin φ), hp, ht, ← exp_add, sub_eq_add_neg]
  rw [e1, log_exp]
  exact ⟨exp_pos _, by ring⟩

open projmath in
/-- On every ellipsoid of the Earth, all four modes: wherever the forward answers off the origin (and off its antipode in the equatorial mode), the inverse answers,
its loop always converging, with the exact longitude and a latitude within `1.1 e² · 1e-10 + 3e-21` radian: less than
`8e-13` for WGS 84. -/
theorem Stere.ellipsoid_round_trip (self : Stere ℝ) (χ₀ : ℝ) (hb : self.BuiltEllipsoid χ₀) (lam phi x y : ℝ)
    (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| < π / 2 - 1e-15) (far : 0 < √(x ^ 2 + y ^ 2))
    (anti : self.mode = .Equator → cos lam ≠ -1)
    (ok : Stere.forward self lam phi = .ok (x, y)) :
    ∃ phi', Stere.inverse self x y = .ok (lam, phi') ∧ |phi' - phi| ≤ 1.1 * self.e ^ 2 * 1e-10 + 3e-21 := by
  have hp0 : |phi| < π / 2 := by norm_num at hp ⊢; linarith
  have hcos := cos_pos' hp0
  have hm' := abs_lt.mp hp
  have hk := hb.akm1
  have he0 := hb.e0
  have he1 : self.e < 1 := by nlinarith [hb.e1]
  have okS : Stere.forward_ellipsoid self lam phi = .ok (x, y) := by
    unfold Stere.forward at ok
    simp only [hb.ellips] at ok
    num_at ok
    cases h : Stere.forward_ellipsoid self lam phi with
    | error e => rw [h] at ok; cases ok
    | ok v => rw [h] at ok; simpa using ok
  suffices inv : ∃ phi', Stere.inverse_ellipsoid self x y = .ok (lam, phi') ∧
      |phi' - phi| ≤ 1.1 * self.e ^ 2 * 1e-10 + 3e-21 by
    obtain ⟨phi', hi, hbd⟩ := inv
    refine ⟨phi', ?_, hbd⟩
    unfold Stere.inverse
    simp only [hb.ellips]
    num_goal
    simp only [sub_zero, hi, add_zero]
  clear ok
  -- the polar modes, for `ψ = ±φ`
  have polar : ∀ (ψ r u v : ℝ) (out : ℝ → ℝ × ℝ), |ψ| < π / 2 → r = self.akm1 * tsfn ψ (sin ψ) self.e →
      ∃ s, |round self.e (1 / tsfn ψ (sin ψ) self.e) s - ψ| ≤ 1.1 * self.e ^ 2 * 1e-10 + 3e-21 ∧
        forIn (Rs.rangeI 0 8).toList ((none : Option (ℝ × ℝ)), π / 2 - 2 * arctan (-r / self.akm1)) (fun _ s =>
          if |s.2 - (2 * arctan (-r / self.akm1 *
              ((1 + self.e * sin s.2) / (1 - self.e * sin s.2)) ^ (-(1 / 2) * self.e)) - -(π / 2))| < CONV then
            (Except.ok (ForInStep.done (some (out (2 * arctan (-r / self.akm1 *
              ((1 + self.e * sin s.2) / (1 - self.e * sin s.2)) ^ (-(1 / 2) * self.e)) - -(π / 2))), s.2)) :
              Except Gen.engine.TransformError _)
          else .ok (.yield (none, 2 * arctan (-r / self.akm1 *
              ((1 + self.e * sin s.2) / (1 - self.e * sin s.2)) ^ (-(1 / 2) * self.e)) - -(π / 2)))) =
          .ok (some (out (round self.e (1 / tsfn ψ (sin ψ) self.e) s)), s) := by
    intro ψ r u v out hψ hr
    obtain ⟨ht, hl⟩ := log_tsfn he0 he1 hψ
    generalize hT : tsfn ψ (sin ψ) self.e = t at *
    have hrt : -r / self.akm1 = -t := by rw [hr]; field_simp
    have hg : ∀ s, 2 * arctan (-t * ((1 + self.e * sin s) / (1 - self.e * sin s)) ^ (-(1 / 2) * self.e)) - -(π / 2) =
        round self.e (1 / t) s := by
      intro s
      have hz := abs_lt.mp (e_sin_lt he0 he1 s)
      rw [neg_mul (1 / 2) self.e, rpow_neg (div_nonneg (by linarith) (by linarith)), pow_shift he0 he1, neg_mul,
        arctan_neg]
      unfold round
      have hi := arctan_inv_of_pos (x := t * (exp (projmath.shift self.e s))⁻¹) (by positivity)
      rw [show 1 / t * exp (projmath.shift self.e s) = (t * (exp (projmath.shift self.e s))⁻¹)⁻¹ by field_simp, hi]
      ring
    have a1 := arctan_lt_pi_div_two t
    have a2 := arctan_nonneg.mpr ht.le
    have := round_loop (R := ℝ × ℝ) (ε := Gen.engine.TransformError) (T := 1 / t) (d := 2e-21) he0 hb.e1 hψ
      (by positivity) (by norm_num) (by
        rw [one_div, log_inv, ← abs_neg]
        unfold iso at hl
        convert hl using 2; ring) (π / 2 - 2 * arctan (-r / self.akm1)) (by
        rw [hrt, arctan_neg, abs_of_nonneg (by linarith [pi_pos])]; linarith)
      (fun s => out (round self.e (1 / t) s))
    obtain ⟨s, hs, hf⟩ := this
    refine ⟨s, hs.trans (by norm_num), ?_⟩
    rw [hrt] at hf ⊢
    simp only [hg]
    exact hf
  -- the two other modes
  obtain ⟨hT, hl⟩ := ssfn_eq he0 he1 hp0
  have obl : ∀ X : ℝ, X = 2 * arctan (ssfn phi (sin phi) self.e) - π / 2 → (self.mode = .Oblique ∨ self.mode = .Equator) →
      0 < 1 + sin χ₀ * sin X + cos χ₀ * cos X * cos lam →
      x = self.akm1 / (cos χ₀ * (1 + sin χ₀ * sin X + cos χ₀ * cos X * cos lam)) * (cos X * sin lam) →
      y = self.akm1 / (cos χ₀ * (1 + sin χ₀ * sin X + cos χ₀ * cos X * cos lam)) *
        (cos χ₀ * sin X - sin χ₀ * cos X * cos lam) →
      ∃ phi', Stere.inverse_ellipsoid self x y = .ok (lam, phi') ∧
        |phi' - phi| ≤ 1.1 * self.e ^ 2 * 1e-10 + 3e-21 := by
    intro X hX hmode hC hx hy
    have hc0 := cos_pos' hb.chi
    have a1 := arctan_lt_pi_div_two (ssfn phi (sin phi) self.e)
    have a2 : 0 < arctan (ssfn phi (sin phi) self.e) := arctan_pos.mpr hT
    have hXp : |X| < π / 2 := by rw [abs_lt]; constructor <;> linarith
    have hcX := cos_pos' hXp
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, -⟩ :=
      azimuth (div_pos hk (mul_pos hc0 hC)) hc0 hXp h1 h2 hx hy far
    have hC0 := hC
    rw [add_assoc, ← hCd] at hrh hC
    obtain ⟨hsin, hcosz⟩ := dist_facts hC hSC
    have e1 : √(x ^ 2 + y ^ 2) * cos χ₀ / self.akm1 = S / (1 + C) := by rw [hrh]; field_simp
    have hT' : tan (1 / 2 * (π / 2 + X)) = ssfn phi (sin phi) self.e := by
      rw [show 1 / 2 * (π / 2 + X) = arctan (ssfn phi (sin phi) self.e) by rw [hX]; ring, tan_arctan]
    have hK : 0 < √(x ^ 2 + y ^ 2) * cos X := by positivity
    have him : x * S = √(x ^ 2 + y ^ 2) * cos X * sin lam := by
      rw [hrh, hx, add_assoc, ← hCd]; ring
    have hre : √(x ^ 2 + y ^ 2) * cos χ₀ * C - y * sin χ₀ * S = √(x ^ 2 + y ^ 2) * cos X * cos lam := by
      rw [hrh, hy, add_assoc, ← hCd]
      have : cos χ₀ * C - sin χ₀ * (cos χ₀ * sin X - sin χ₀ * cos X * cos lam) = cos X * cos lam := by
        rw [hCd]; linear_combination cos X * cos lam * sin_sq_add_cos_sq χ₀
      linear_combination self.akm1 / (cos χ₀ * (1 + C)) * S * this
    have hxy : ¬ (x * S = 0 ∧ √(x ^ 2 + y ^ 2) * cos χ₀ * C - y * sin χ₀ * S = 0) := by
      rw [him, hre]
      rintro ⟨u, v⟩
      have := sin_sq_add_cos_sq lam
      rw [(mul_eq_zero.mp u).resolve_left hK.ne', (mul_eq_zero.mp v).resolve_left hK.ne'] at this
      norm_num at this
    have hlam := arg_of hK hre him h1 h2
    obtain ⟨s, hs, hf⟩ := round_loop (R := ℝ × ℝ) (ε := Gen.engine.TransformError) (d := 0) he0 hb.e1 hp0 hT
      (by norm_num) (by rw [hl, abs_zero]) X (by linarith [pi_pos])
      (fun s => (lam, round self.e (ssfn phi (sin phi) self.e) s))
    refine ⟨_, ?_, hs.trans (by norm_num)⟩
    unfold round at hf ⊢
    simp only [← pow_shift he0 he1] at hf ⊢
    obtain ⟨hs1, hc1⟩ := hb.sin_x1 hmode
    unfold Stere.inverse_ellipsoid
    rcases hmode with hm | hm <;>
    · simp only [hm, hs1, hc1]
      num_goal
      simp only [arg_arctan hk, e1, hsin, hcosz, ite_eq_right far.ne', hphi, arcsin_sin' hXp.le, hT',
        ite_eq_right hxy, hlam, ← Array.forIn_toList, hf]
  unfold Stere.forward_ellipsoid at okS
  unfold Stere.inverse_ellipsoid
  cases hm : self.mode
  · -- South
    simp only [hm] at okS ⊢
    num_at okS; num_goal
    have hb1 : ¬ |-phi - π / 2| < 1.0e-15 := by
      rw [not_lt, abs_of_neg (by linarith)]
      norm_num at hm' ⊢
      linarith
    rw [← sin_neg, ite_eq_right hb1] at okS
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    obtain ⟨hx, hy⟩ := okS
    have ht := (log_tsfn he0 he1 (φ := -phi) (by rwa [abs_neg])).1
    have hK : 0 < self.akm1 * tsfn (-phi) (sin (-phi)) self.e := by positivity
    have hrh : √(x ^ 2 + y ^ 2) = self.akm1 * tsfn (-phi) (sin (-phi)) self.e := by
      rw [← hx, ← hy, neg_mul_neg, sqrt_polar hK.le]
    have hxy : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨u, v⟩
      rw [u, v] at far
      simp at far
    obtain ⟨s, hs, hf⟩ := polar (-phi) _ x y (fun t => (lam, -t)) (by rwa [abs_neg]) hrh
    refine ⟨-round self.e (1 / tsfn (-phi) (sin (-phi)) self.e) s, ?_, ?_⟩
    · simp only [ite_eq_right hxy, ← Array.forIn_toList, arg_of hK (show y = _ by rw [← hy]; ring) hx.symm h1 h2, hf]
    · rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_neg_eq_add]
  · -- North
    simp only [hm] at okS ⊢
    num_at okS; num_goal
    have hb1 : ¬ |phi - π / 2| < 1.0e-15 := by
      rw [not_lt, abs_of_neg (by linarith)]
      norm_num at hm' ⊢
      linarith
    rw [ite_eq_right hb1] at okS
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    obtain ⟨hx, hy⟩ := okS
    have ht := (log_tsfn he0 he1 hp0).1
    have hK : 0 < self.akm1 * tsfn phi (sin phi) self.e := by positivity
    have hrh : √(x ^ 2 + y ^ 2) = self.akm1 * tsfn phi (sin phi) self.e := by
      rw [← hx, ← hy, neg_mul, neg_sq, sqrt_polar hK.le]
    have hxy : ¬ (x = 0 ∧ -y = 0) := by
      rintro ⟨u, v⟩
      rw [u, neg_eq_zero.mp v] at far
      simp at far
    obtain ⟨s, hs, hf⟩ := polar phi _ x y (fun t => (lam, t)) hp0 hrh
    refine ⟨round self.e (1 / tsfn phi (sin phi) self.e) s, ?_, hs⟩
    simp only [ite_eq_right hxy, ← Array.forIn_toList, arg_of hK (show -y = _ by rw [← hy]; ring) hx.symm h1 h2, hf]
  · -- Oblique
    clear polar
    obtain ⟨hs1, hc1⟩ := hb.sin_x1 (.inl hm)
    simp only [hm, hs1, hc1] at okS
    num_at okS
    have hc0 := cos_pos' hb.chi
    split at okS
    · cases okS
    rename_i hd
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    set X := 2 * arctan (ssfn phi (sin phi) self.e) - π / 2 with hX
    have hC : 0 < 1 + sin χ₀ * sin X + cos χ₀ * cos X * cos lam := by
      refine lt_of_le_of_ne ?_ (fun h => hd (by rw [← h, mul_zero]))
      nlinarith [sphere_sum χ₀ X lam, sq_nonneg (cos X * sin lam),
        sq_nonneg (cos χ₀ * sin X - sin χ₀ * cos X * cos lam),
        sq_nonneg (sin χ₀ * sin X + cos χ₀ * cos X * cos lam + 1)]
    have := obl X hX (.inl hm) hC (by rw [← okS.1]; ring) okS.2.symm
    unfold Stere.inverse_ellipsoid at this
    simpa only [hm] using this
  · -- Equator
    clear polar
    have h0 := hb.equator hm
    simp only [hm] at okS
    num_at okS
    set X := 2 * arctan (ssfn phi (sin phi) self.e) - π / 2 with hX
    by_cases hd : 1 + cos X * cos lam = 0
    · refine absurd ?_ (anti hm)
      have a1 := arctan_lt_pi_div_two (ssfn phi (sin phi) self.e)
      have a2 : 0 < arctan (ssfn phi (sin phi) self.e) := arctan_pos.mpr hT
      have hcX : 0 < cos X := cos_pos' (by rw [abs_lt]; constructor <;> linarith)
      nlinarith [neg_one_le_cos lam, cos_le_one X, cos_le_one lam]
    rw [ite_eq_right hd] at okS
    simp only [Except.ok.injEq, Prod.mk.injEq] at okS
    have hC : 0 < 1 + cos X * cos lam := by
      refine lt_of_le_of_ne ?_ (Ne.symm hd)
      nlinarith [abs_le.mp (abs_cos_le_one X), abs_le.mp (abs_cos_le_one lam), sq_nonneg (cos X + cos lam)]
    have := obl X hX (.inr hm) (by rw [h0]; simpa using hC) (by rw [h0, ← okS.1]; simp; ring)
      (by rw [h0, ← okS.2]; simp)
    unfold Stere.inverse_ellipsoid at this
    simpa only [hm] using this

end ProjModel.Gen.projections.stere
