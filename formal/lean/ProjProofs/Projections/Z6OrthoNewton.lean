import ProjProofs.LemmasB
import ProjProofs.Core.Angle
import ProjProofs.Projections.PaOrthoEll

/-! # `ortho` on an ellipsoid, oblique aspect: what the search of the inverse stops on -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 2000000

namespace ProjModel.Gen.projections.ortho

open Real LemmasB PaOrthoEll

/-- The normal radius of curvature, in half-axes. -/
noncomputable def z6N (es phi : ℝ) : ℝ := 1 / √(1 - es * sin phi * sin phi)

/-- Where a place is drawn before `+alpha` and `+k_0`. -/
noncomputable def Ortho.z6X (o : Ortho ℝ) (lam phi : ℝ) : ℝ := z6N o.es phi * cos phi * sin lam

noncomputable def Ortho.z6Y (o : Ortho ℝ) (lam phi : ℝ) : ℝ :=
  z6N o.es phi * (sin phi * o.cosph0 - cos phi * o.sinph0 * cos lam) + o.es * (o.nu0 * o.sinph0 - z6N o.es phi * sin phi) * o.cosph0

/-- The radius of curvature of the meridian. -/
noncomputable def z6M (es phi : ℝ) : ℝ := (1 - es) * z6N es phi / (1 - es * sin phi * sin phi)

theorem Ortho.z6_forward (o : Ortho ℝ) (he : o.ellips = true) (lam phi x y : ℝ) (ok : Ortho.forward o lam phi = .ok (x, y)) :
    (x, y) = Ortho.rotate_fwd o (o.z6X lam phi) (o.z6Y lam phi) ∧
      -1e-10 ≤ o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam := by
  unfold Ortho.forward EPS10 at ok
  simp only [he] at ok
  pa_ell at ok
  split at ok
  · cases ok
  rename_i h
  simp only [Except.ok.injEq] at ok
  refine ⟨?_, by norm_num at h ⊢; linarith⟩
  rw [← ok]
  unfold Ortho.z6X Ortho.z6Y z6N
  rfl

/-- `(lam', phi')` is a place one last step of less than `1e-12` rad on each angle away from a place `(g1, g2)`, where that step is the one that the
slopes at `(g1, g2)` ask for to reach the point `(u, v)`. -/
def Ortho.Z6Stop (o : Ortho ℝ) (u v lam' phi' : ℝ) : Prop :=
    ∃ g1 g2 dlam dphi : ℝ, |dphi| < 1.0e-12 ∧ |dlam| < 1.0e-12 ∧
      u - o.z6X g1 g2 =
        -(z6M o.es g2) * sin g2 * sin g1 * dphi + z6N o.es g2 * cos g2 * cos g1 * dlam ∧
      v - o.z6Y g1 g2 =
        z6M o.es g2 * (cos g2 * o.cosph0 + sin g2 * o.sinph0 * cos g1) * dphi + z6N o.es g2 * o.sinph0 * cos g2 * sin g1 * dlam ∧
      cos phi' * cos lam' = cos (g2 + dphi) * cos (g1 + dlam) ∧ cos phi' * sin lam' = cos (g2 + dphi) * sin (g1 + dlam) ∧
      sin phi' = sin (g2 + dphi)

/-- What the search answers is such a place. -/
theorem Ortho.z6_stop (o : Ortho ℝ) (he : o.ellips = true) (hm : o.mode = .Oblique) (x y lam' phi' : ℝ)
    (ok : Ortho.inverse o x y = .ok (lam', phi')) :
    o.Z6Stop (Ortho.rotate_inv o x y).1 (Ortho.rotate_inv o x y).2 lam' phi' := by
  unfold Ortho.inverse at ok
  simp only [he, hm] at ok
  pa_ell at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i g0 hg0
  simp only [← Array.forIn_toList] at ok
  split at ok
  · cases ok
  rename_i r hr
  have eN : ∀ p : ℝ, 1 / √(1 - o.es * sin p * sin p) = z6N o.es p := fun _ => rfl
  have eM : ∀ p : ℝ, (1 - o.es) * z6N o.es p / (1 - o.es * sin p * sin p) = z6M o.es p := fun _ => rfl
  have eX : ∀ l p : ℝ, z6N o.es p * cos p * sin l = o.z6X l p := fun _ _ => rfl
  have eY : ∀ l p : ℝ, z6N o.es p * (sin p * o.cosph0 - cos p * o.sinph0 * cos l) +
    o.es * (o.nu0 * o.sinph0 - z6N o.es p * sin p) * o.cosph0 = o.z6Y l p := fun _ _ => rfl
  simp only [eN, eM, eX, eY] at hr
  have solve : ∀ A B C D u v : ℝ, A * D - B * C ≠ 0 → ∃ p l : ℝ, (D * u - B * v) / (A * D - B * C) = p ∧
      (-C * u + A * v) / (A * D - B * C) = l ∧ u = A * p + B * l ∧ v = C * p + D * l := by
    intro A B C D u v h
    refine ⟨_, _, rfl, rfl, ?_, ?_⟩ <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff h] <;> ring
  have half : ∀ a t l : ℝ, cos (angle.adjlon (t + π) + l) = -cos (t + l) ∧ sin (angle.adjlon (t + π) + l) = -sin (t + l) := by
    intro a t l
    obtain ⟨k, hk⟩ := angle.adjlon_congr (t + π)
    have e : angle.adjlon (t + π) + l = (t + l + π) + ((-k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_add_pi, sin_add_pi]
    exact ⟨rfl, rfl⟩
  have up : ∀ a : ℝ, cos (π / 2 - (a - π / 2)) = -cos a ∧ sin (π / 2 - (a - π / 2)) = sin a := by
    intro a
    rw [show π / 2 - (a - π / 2) = π - a by ring, cos_pi_sub, sin_pi_sub]
    exact ⟨rfl, rfl⟩
  have down : ∀ a : ℝ, cos (-(π / 2) + (-(π / 2) - a)) = -cos a ∧ sin (-(π / 2) + (-(π / 2) - a)) = sin a := by
    intro a
    rw [show -(π / 2) + (-(π / 2) - a) = -(a + π) by ring, cos_neg, sin_neg, cos_add_pi, sin_add_pi]
    exact ⟨rfl, neg_neg _⟩
  have key : ∀ p, r.1 = some p → o.Z6Stop (Ortho.rotate_inv o x y).1 (Ortho.rotate_inv o x y).2 p.1 p.2 := by
    refine forIn_rule _ (fun _ b => b.1 = none)
      (fun b => ∀ p, b.1 = some p → o.Z6Stop (Ortho.rotate_inv o x y).1 (Ortho.rotate_inv o x y).2 p.1 p.2) ?_ ?_ ?_ _ _ _ rfl hr
    · intro n a b b' _ h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (simp only [Except.ok.injEq, ForInStep.yield.injEq] at h; rw [← h])
    · intro n a b b' _ h
      split at h
      · cases h
      rename_i hd
      obtain ⟨dphi, dlam, e1, e2, s1, s2⟩ := solve _ _ _ _ ((Ortho.rotate_inv o x y).1 - o.z6X b.2.1 b.2.2)
        ((Ortho.rotate_inv o x y).2 - o.z6Y b.2.1 b.2.2) hd
      simp only [e1, e2] at h
      split at h
      · split at h
        · rename_i hc
          simp only [Except.ok.injEq, ForInStep.done.injEq] at h
          rw [← h]
          intro p hp
          simp only [Option.some.injEq] at hp
          rw [← hp]
          refine ⟨b.2.1, b.2.2, dlam, dphi, hc.1, hc.2, s1, s2, ?_, ?_, ?_⟩ <;>
            simp only [(half 0 b.2.1 dlam).1, (half 0 b.2.1 dlam).2, (up (b.2.2 + dphi)).1, (up (b.2.2 + dphi)).2, neg_mul_neg]
        · cases h
      split at h
      · split at h
        · rename_i hc
          simp only [Except.ok.injEq, ForInStep.done.injEq] at h
          rw [← h]
          intro p hp
          simp only [Option.some.injEq] at hp
          rw [← hp]
          refine ⟨b.2.1, b.2.2, dlam, dphi, hc.1, hc.2, s1, s2, ?_, ?_, ?_⟩ <;>
            simp only [(half 0 b.2.1 dlam).1, (half 0 b.2.1 dlam).2, (down (b.2.2 + dphi)).1, (down (b.2.2 + dphi)).2, neg_mul_neg]
        · cases h
      · split at h
        · rename_i hc
          simp only [Except.ok.injEq, ForInStep.done.injEq] at h
          rw [← h]
          intro p hp
          simp only [Option.some.injEq] at hp
          rw [← hp]
          refine ⟨b.2.1, b.2.2, dlam, dphi, hc.1, hc.2, s1, s2, ?_, ?_, ?_⟩ <;> rfl
        · cases h
    · intro b hb p hp
      rw [hb] at hp
      cases hp
  split at ok
  · rename_i p hp
    simp only [Except.ok.injEq] at ok
    have := key p hp
    rw [ok] at this
    exact this
  · cases ok

end ProjModel.Gen.projections.ortho
