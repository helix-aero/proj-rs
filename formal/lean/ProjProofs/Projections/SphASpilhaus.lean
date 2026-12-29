import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjProofs.Projections.GenericInverse
import ProjModel.Gen.projections.spilhaus.s02

/-! # `spilhaus`: the oblique aspect and the rotation are undone exactly -/

namespace ProjModel.Gen.projections.spilhaus

open Real ProjModel.LotA

/-- The Newton inverse of the square answers only a point that its forward sends within `1e-10` of the one asked for. -/
theorem adams_ws2_inverse_sound (x y lam phi : ℝ) (h : adams_ws2_inverse x y = .ok (lam, phi)) :
    ∃ x' y', adams_ws2_forward lam phi = .ok (x', y') ∧ |x' - x| < 1e-10 ∧ |y' - y| < 1e-10 := by
  unfold adams_ws2_inverse at h
  obtain ⟨x', y', h1, h2, h3⟩ := ProjModel.Gen.projections.generic_inverse.generic_inverse_sound _ _ _ _ _ _ _ _ h
  have e : (ADAMS_INV_TOL : ℝ) = 1e-10 := by unfold ADAMS_INV_TOL; norm_num
  rw [e] at h2 h3
  exact ⟨x', y', h1, h2, h3⟩

/-- On the sphere (`e = 0`), for a true rotation `(sinalpha, cosalpha)`, away from the poles and for a longitude within
half a turn of `lambda_0`: the forward hands some point of the square `(xa, ya)` to the scaling and rotation, and the
inverse hands exactly it back to the Newton inverse. Whenever that inverse answers the oblique coordinates of the point
(`sin phi_s` the oblique sine, the longitude `lam_s - beta` with the oblique sine and cosine), `inverse ∘ forward` is the
identity. -/
theorem Spilhaus.round_trip_sphere (self : Spilhaus ℝ) (lam phi x y : ℝ) (he : self.e = 0)
    (ha : self.sinalpha ^ 2 + self.cosalpha ^ 2 = 1) (hr : self.cosrot ^ 2 + self.sinrot ^ 2 = 1)
    (hk : self.conformal_distortion * self.k0 ≠ 0) (hphi : |phi| ≤ π / 2) (hcp : (1 : ℝ) / 10 ^ 49 ≤ cos phi)
    (hl1 : -π < lam - self.lambda_0) (hl2 : lam - self.lambda_0 ≤ π)
    (ok : Spilhaus.forward self lam phi = .ok (x, y)) :
    ∃ (s xa ya : ℝ), s = self.sinalpha * sin phi - self.cosalpha * cos phi * cos (lam - self.lambda_0) ∧
      (∃ lam_a, adams_ws2_forward lam_a (arcsin s) = .ok (xa, ya)) ∧
      ∀ θ lam_s : ℝ, adams_ws2_inverse xa ya = .ok (lam_s, arcsin s) → cos (lam_s - self.beta) = cos θ →
        sin (lam_s - self.beta) = sin θ → cos (arcsin s) * cos θ =
          self.sinalpha * cos phi * cos (lam - self.lambda_0) + self.cosalpha * sin phi →
        cos (arcsin s) * sin θ = cos phi * sin (lam - self.lambda_0) →
        Spilhaus.inverse self x y = .ok (lam, phi) := by
  set ψ := lam - self.lambda_0 with hψ
  set s := self.sinalpha * sin phi - self.cosalpha * cos phi * cos ψ with hs
  set A := self.sinalpha * cos phi * cos ψ + self.cosalpha * sin phi with hA
  unfold Spilhaus.forward conformal_lat at ok
  simp only [he, lit0, lit1, lit2, num_eq, ite_true, pure_ok, num_sin, num_cos, num_atan2, num_pi, Id.run_pure, ← hψ] at ok
  obtain ⟨pa, hpa, ok⟩ := ProjModel.LotC.bind_eq_ok ok
  unfold domain_err at hpa
  have hb : |s| ≤ 1.00000000000001 ∧ pa = arcsin s := by
    match e : Gen.projmath.aasin (α := ℝ) s with
    | .error u => rw [show self.sinalpha * sin phi - self.cosalpha * cos phi * cos ψ = s from hs.symm, e] at hpa; cases hpa
    | .ok a =>
      rw [show self.sinalpha * sin phi - self.cosalpha * cos phi * cos ψ = s from hs.symm, e] at hpa
      obtain ⟨b, c⟩ := aasin_eq_ok e
      cases hpa; exact ⟨b, c⟩
  obtain ⟨-, rfl⟩ := hb
  have key : A ^ 2 + (cos phi * sin ψ) ^ 2 = 1 - s ^ 2 := by
    rw [hA, hs]
    linear_combination (cos phi ^ 2 * cos ψ ^ 2 + sin phi ^ 2) * ha + cos phi ^ 2 * sin_sq_add_cos_sq ψ +
      sin_sq_add_cos_sq phi
  have s1 : |s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg A, sq_nonneg (cos phi * sin ψ)]
  obtain ⟨sl, sh⟩ := abs_le.mp s1
  obtain ⟨lam_a, -, ok⟩ : ∃ la : ℝ, True ∧ (adams_ws2_forward la (arcsin s) >>= fun t =>
      (.ok ((-(t.1 * self.cosrot + t.2 * self.sinrot)) * (self.conformal_distortion * self.k0),
        (-(t.1 * (-self.sinrot) + t.2 * self.cosrot)) * (self.conformal_distortion * self.k0)) :
        Except Gen.engine.TransformError (ℝ × ℝ))) = .ok (x, y) := by
    obtain ⟨_, -, ok⟩ := ProjModel.LotC.bind_eq_ok ok
    obtain ⟨_, -, ok⟩ := ProjModel.LotC.bind_eq_ok ok
    exact ⟨_, trivial, ok⟩
  obtain ⟨⟨xa, ya⟩, hf, ok⟩ := ProjModel.LotC.bind_eq_ok ok
  injection ok with ok
  injection ok with hx hy
  refine ⟨s, xa, ya, rfl, ⟨lam_a, hf⟩, ?_⟩
  intro θ lam_s hinv hc hsn k1 k2
  have bx : -(x * self.cosrot + y * -self.sinrot) * (1 / (self.conformal_distortion * self.k0)) = xa := by
    rw [← hx, ← hy]; generalize self.conformal_distortion * self.k0 = f at hk ⊢
    field_simp; linear_combination xa * hr
  have by' : -(x * self.sinrot + y * self.cosrot) * (1 / (self.conformal_distortion * self.k0)) = ya := by
    rw [← hx, ← hy]; generalize self.conformal_distortion * self.k0 = f at hk ⊢
    field_simp; linear_combination ya * hr
  have hsin : self.sinalpha * sin (arcsin s) + self.cosalpha * cos (arcsin s) * cos θ
      = sin phi := by
    rw [sin_arcsin sl sh, mul_assoc, k1, hs, hA]; linear_combination sin phi * ha
  have hcos : self.sinalpha * cos (arcsin s) * cos θ - self.cosalpha * sin (arcsin s)
      = cos phi * cos ψ := by
    rw [sin_arcsin sl sh, mul_assoc, k1, hs, hA]; linear_combination (cos phi * cos ψ) * ha
  have hcp0 : 0 < cos phi := lt_of_lt_of_le (by positivity) hcp
  have hat : Gen.projmath.aatan2 (cos phi * sin ψ) (cos phi * cos ψ) = ψ := by
    rw [aatan2_eq, arg_polar hcp0 hl1 hl2]
    have h50 : (1 : ℝ) / 10 ^ 50 ≤ cos phi * (1 / 2) := by
      have : (1 : ℝ) / 10 ^ 50 ≤ 1 / 10 ^ 49 * (1 / 2) := by norm_num
      exact this.trans (mul_le_mul_of_nonneg_right hcp (by norm_num))
    have big : ∀ v : ℝ, 1 / 2 ≤ |v| → (1 : ℝ) / 10 ^ 50 ≤ |cos phi * v| := by
      intro v hv
      rw [abs_mul, abs_of_pos hcp0]
      exact h50.trans (mul_le_mul_of_nonneg_left hv hcp0.le)
    rcases le_total (1 / 2) |sin ψ| with h | h
    · exact Or.inl (big _ h)
    · refine Or.inr (big _ ?_)
      have q : |sin ψ| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at q
      have c : (1 / 2 : ℝ) ^ 2 ≤ |cos ψ| ^ 2 := by
        rw [sq_abs]; linarith only [q, sin_sq_add_cos_sq ψ]
      exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp c
  unfold Spilhaus.inverse
  simp only [lit1, bx, by', hinv, ok_bind, num_sin, num_cos, hc, hsn, hsin]
  have hp := abs_le.mp hphi
  rw [aasin_of_le_one (abs_sin_le_one phi), arcsin_sin hp.1 hp.2, k2, hcos, hat]
  unfold domain_err conformal_lat_inverse
  simp only [mapError_ok, ok_bind, he, lit0, num_eq, ite_true, pure_ok]
  congr 2
  rw [hψ]; ring

/-- What `build` stores is what the round trip assumes: both rotations are true rotations. -/
theorem build_rotations (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build (α := ℝ) "spilhaus" params frame = .ok (some st)) :
    ∃ (self : Spilhaus ℝ) (l0 : ℝ), st = Gen.engine.classic_step { frame with lam0 := l0 } self.toKernel ∧
      self.sinalpha ^ 2 + self.cosalpha ^ 2 = 1 ∧ self.cosrot ^ 2 + self.sinrot ^ 2 = 1 ∧ self.e = frame.earth.e ∧
      self.k0 = frame.k0 := by
  unfold build at h
  rw [ite_eq_right (by simp)] at h
  simp only [pure_ok, ok_bind] at h
  match e1 : Gen.engine.Params.radians (α := ℝ) params "azi" with
  | .error e => rw [e1] at h; cases h
  | .ok o1 =>
  match e2 : Gen.engine.Params.radians (α := ℝ) params "rot" with
  | .error e => rw [e1, e2] at h; cases h
  | .ok o2 =>
  rw [e1, e2] at h
  simp only [ok_bind, lit1, num_sin, num_cos, num_sqrt] at h
  injection h with h
  injection h with h
  refine ⟨_, _, h.symm, ?_, cos_sq_add_sin_sq _, rfl, rfl⟩
  set c := conformal_lat (α := ℝ) _ _
  set a := o1.getD _
  have b : |-(cos c) * cos a| ≤ 1 := by
    rw [abs_mul, abs_neg]
    exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
  have b2 := (sq_le_one_iff_abs_le_one _).mpr b
  change (-(cos c) * cos a) ^ 2 + √(1 - -(cos c) * cos a * (-(cos c) * cos a)) ^ 2 = 1
  rw [sq_sqrt (by nlinarith)]; ring

end ProjModel.Gen.projections.spilhaus
