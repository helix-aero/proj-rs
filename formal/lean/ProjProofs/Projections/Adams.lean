import ProjProofs.LemmasA
import ProjModel.Gen.projections.adams.s01

/-! # `adams_hemi`, `adams_ws1`, `adams_ws2` -/

namespace ProjModel.Gen.projections.adams

open Real ProjModel.LotA

theorem ell_int_5_odd (t : ℝ) : ell_int_5 (-t) = -ell_int_5 t := by
  unfold ell_int_5
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

theorem Adams.hemi_refuses (self : Adams) (lam phi : ℝ) (hm : self.mode = .Hemi) (h : π / 2 + 1.0e-9 < |lam|) :
    Adams.forward self lam phi = .error .OutsideDomain := by
  unfold Adams.forward adams_forward TOL
  simp only [hm, num_abs, fracPi2_real]
  rw [ite_eq_left (by linarith)]; rfl

theorem Adams.inverse_only_ws2 (self : Adams) (x y : ℝ) (hm : self.mode ≠ .Ws2) :
    Adams.inverse self x y = .error .NoInverse := by
  unfold Adams.inverse; rw [ite_eq_right hm]

set_option maxHeartbeats 2000000 in
/-- An answer of the inverse of `adams_ws2` is a point of the sphere that the forward sends within `1e-10` of the point
asked for. -/
theorem Adams.ws2_inverse_ok (self : Adams) (x y lam phi : ℝ) (hm : self.mode = .Ws2)
    (h : Adams.inverse self x y = .ok (lam, phi)) :
    ∃ r, adams_forward .Ws2 lam phi = .ok r ∧ r.outside = false ∧ |r.x - x| < 1.0e-10 ∧ |r.y - y| < 1.0e-10 := by
  unfold Adams.inverse at h
  rw [ite_eq_left hm] at h
  unfold ws2_inverse INV_TOL at h
  simp only [num_abs, num_pi, fracPi2_real, pure_ok, throw_error] at h
  generalize hm : (forIn (Rs.rangeI 0 15) _ _ : Except Gen.engine.TransformError _) = m at h
  rcases m with e | s
  · cases h
  have inv := array_inv _ _ (fun s => s.1 = none)
    (fun s => ∃ l p, s.1 = some (l, p) ∧ ∃ r, adams_forward .Ws2 l p = .ok r ∧ r.outside = false ∧ |r.x - x| < 1.0e-10 ∧ |r.y - y| < 1.0e-10)
    ?_ ?_ _ s rfl hm
  · rcases inv with h1 | ⟨l', p', h1, h2⟩
    · simp only [ok_bind, h1] at h; cases h
    · simp only [ok_bind, h1] at h; cases h; exact h2
  · intro a s s' hs e
    beta_reduce at e
    generalize (if s.2.2.1 > 0.0 then (-1.0e-6 : ℝ) else 1.0e-6) = dl at e
    generalize (if s.2.1 > 0.0 then (-1.0e-6 : ℝ) else 1.0e-6) = dp at e
    match h1 : adams_forward Mode.Ws2 s.2.2.1 s.2.1 with
    | .error _ => rw [h1] at e; cases e
    | .ok r =>
      match h2 : adams_forward Mode.Ws2 (s.2.2.1 + dl) s.2.1, h3 : adams_forward Mode.Ws2 s.2.2.1 (s.2.1 + dp) with
      | .error _, _ => simp only [h1, h2, ok_bind, error_bind] at e; (repeat' split at e) <;> cases e <;> rfl
      | .ok _, .error _ => simp only [h1, h2, h3, ok_bind, error_bind] at e; (repeat' split at e) <;> cases e <;> rfl
      | .ok u, .ok v =>
        simp only [h1, h2, h3, ok_bind, error_bind] at e
        generalize (u.x - r.x) / dl = A at e
        generalize (v.y - r.y) / dp = B at e
        generalize (v.x - r.x) / dp = C at e
        generalize (u.y - r.y) / dl = D at e
        generalize A * B - C * D = det at e
        generalize B / det = k1 at e
        generalize -C / det = k2 at e
        generalize -D / det = k3 at e
        generalize A / det = k4 at e
        generalize cpp_max (cpp_min ((r.x - x) * k1 + (r.y - y) * k2) 0.3) (-0.3) = m1 at e
        generalize cpp_max (cpp_min ((r.x - x) * k3 + (r.y - y) * k4) 0.3) (-0.3) = m2 at e
        generalize cpp_max (cpp_min ((r.x - x) * s.2.2.2.2.1 + (r.y - y) * s.2.2.2.2.2.1) 0.3) (-0.3) = m3 at e
        generalize cpp_max (cpp_min ((r.x - x) * s.2.2.2.2.2.2.1 + (r.y - y) * s.2.2.2.2.2.2.2) 0.3) (-0.3) = m4 at e
        (repeat' split at e) <;> cases e <;> rfl
  · intro a s s' hs e
    beta_reduce at e
    generalize (if s.2.2.1 > 0.0 then (-1.0e-6 : ℝ) else 1.0e-6) = dl at e
    generalize (if s.2.1 > 0.0 then (-1.0e-6 : ℝ) else 1.0e-6) = dp at e
    have key : ∀ r, adams_forward Mode.Ws2 s.2.2.1 s.2.1 = .ok r → ¬ (s.2.2.2.1 || r.outside) = true →
        |r.x - x| < 1.0e-10 ∧ |r.y - y| < 1.0e-10 → ∃ r, adams_forward Mode.Ws2 s.2.2.1 s.2.1 = .ok r ∧ r.outside = false ∧ |r.x - x| < 1.0e-10 ∧ |r.y - y| < 1.0e-10 := by
      intro r h1 h2 h3
      rw [Bool.or_eq_true, not_or] at h2
      exact ⟨r, h1, by simpa using h2.2, h3⟩
    match h1 : adams_forward Mode.Ws2 s.2.2.1 s.2.1 with
    | .error _ => rw [h1] at e; cases e
    | .ok r =>
      match h2 : adams_forward Mode.Ws2 (s.2.2.1 + dl) s.2.1, h3 : adams_forward Mode.Ws2 s.2.2.1 (s.2.1 + dp) with
      | .error _, _ =>
        simp only [h1, h2, ok_bind, error_bind] at e
        split at e
        · next g1 =>
          split at e
          · cases e
          · next g2 => cases e; exact ⟨_, _, rfl, key r h1 g2 g1⟩
        · (repeat' split at e) <;> cases e
      | .ok _, .error _ =>
        simp only [h1, h2, h3, ok_bind, error_bind] at e
        split at e
        · next g1 =>
          split at e
          · cases e
          · next g2 => cases e; exact ⟨_, _, rfl, key r h1 g2 g1⟩
        · (repeat' split at e) <;> cases e
      | .ok u, .ok v =>
        simp only [h1, h2, h3, ok_bind, error_bind] at e
        generalize (u.x - r.x) / dl = A at e
        generalize (v.y - r.y) / dp = B at e
        generalize (v.x - r.x) / dp = C at e
        generalize (u.y - r.y) / dl = D at e
        generalize A * B - C * D = det at e
        generalize B / det = k1 at e
        generalize -C / det = k2 at e
        generalize -D / det = k3 at e
        generalize A / det = k4 at e
        generalize cpp_max (cpp_min ((r.x - x) * k1 + (r.y - y) * k2) 0.3) (-0.3) = m1 at e
        generalize cpp_max (cpp_min ((r.x - x) * k3 + (r.y - y) * k4) 0.3) (-0.3) = m2 at e
        generalize cpp_max (cpp_min ((r.x - x) * s.2.2.2.2.1 + (r.y - y) * s.2.2.2.2.2.1) 0.3) (-0.3) = m3 at e
        generalize cpp_max (cpp_min ((r.x - x) * s.2.2.2.2.2.2.1 + (r.y - y) * s.2.2.2.2.2.2.2) 0.3) (-0.3) = m4 at e
        split at e
        · next g1 =>
          split at e
          · cases e
          · next g2 => cases e; exact ⟨_, _, rfl, key r h1 g2 g1⟩
        · (repeat' split at e) <;> cases e

end ProjModel.Gen.projections.adams
