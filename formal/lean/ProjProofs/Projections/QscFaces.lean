import ProjProofs.Projections.Qsc

/-! # `qsc`: the six faces -/

namespace ProjModel.Gen.projections.qsc

open Real LemmasB

theorem theta_range_strict {θ : ℝ} (h : |θ| < π / 4) : |θ + arccos (sin θ * cos (π / 4)) - π / 2| < π / 12 := by
  have hp := pi_pos
  have pos : ∀ θ : ℝ, 0 ≤ θ → θ < π / 4 → θ - arcsin (sin θ * cos (π / 4)) < π / 12 := by
    intro θ h0 h1
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hk : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hk2 : cos (π / 4) ^ 2 = 1 / 2 := by rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
    have key : sin (θ - π / 12) < sin θ * cos (π / 4) := by
      have c1 : cos (θ - π / 3) < cos (θ - π / 6) := by
        rw [← cos_abs (θ - π / 3), ← cos_abs (θ - π / 6)]
        apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_of_neg (by linarith : θ - π / 3 < 0), abs_lt]; constructor <;> linarith
      have e1 : 2 * (sin (θ - π / 12) * sin (π / 4)) = cos (θ - π / 3) - cos (θ + π / 6) := by
        rw [show θ - π / 3 = (θ - π / 12) - π / 4 by ring, show θ + π / 6 = (θ - π / 12) + π / 4 by ring,
          cos_sub (θ - π / 12), cos_add (θ - π / 12)]; ring
      have e2 : 2 * (sin θ * (1 / 2)) = cos (θ - π / 6) - cos (θ + π / 6) := by
        rw [cos_sub, cos_add, sin_pi_div_six]; ring
      rw [show sin (π / 4) = cos (π / 4) by rw [sin_pi_div_four, cos_pi_div_four]] at e1
      have : sin (θ - π / 12) * cos (π / 4) < sin θ * cos (π / 4) * cos (π / 4) := by
        rw [mul_assoc, ← sq, hk2]; linarith
      exact lt_of_mul_lt_mul_right this hk.le
    have hle : sin θ * cos (π / 4) ≤ 1 := (mul_le_of_le_one_right hs (cos_le_one _)).trans (sin_le_one _)
    have := arcsin_lt_arcsin (neg_one_le_sin _) key hle
    rw [arcsin_sin (by linarith) (by linarith)] at this
    linarith
  have lo := theta_range h.le
  have e : θ + arccos (sin θ * cos (π / 4)) - π / 2 = θ - arcsin (sin θ * cos (π / 4)) := by rw [arccos]; ring
  have hm := abs_lt.mp h
  rcases le_total 0 θ with h0 | h0
  · have a := pos θ h0 hm.2
    have b : arcsin (sin θ * cos (π / 4)) ≤ arcsin (sin θ) :=
      arcsin_le_arcsin (mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) (cos_le_one _))
    rw [arcsin_sin (by linarith) (by linarith)] at b
    rw [e, abs_lt]; constructor <;> linarith
  · have a := pos (-θ) (by linarith) (by linarith)
    have b : arcsin (sin (-θ) * cos (π / 4)) ≤ arcsin (sin (-θ)) :=
      arcsin_le_arcsin (mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (cos_le_one _))
    rw [arcsin_sin (by linarith) (by linarith)] at b
    rw [sin_neg, neg_mul, arcsin_neg] at a b
    rw [e, abs_lt]; constructor <;> linarith

/-- The square and the angles on a face: from the point drawn, the inverse finds the angle `φf` from the middle of the
face, the angle `θ` and the quarter that the forward started from, and gives them to `invert_face`. On the sphere, off
the middle of the face and off the diagonals. -/
theorem Qsc.square_back (self : Qsc ℝ) (hs : self.ellipsoidal = false) {lam phi x y φf θ : ℝ} {area : Area}
    (ha : Qsc.face_angles self phi lam = (φf, θ, area)) (hθ1 : |θ| < π / 4) (p1 : 0 < φf) (p2 : φf < π)
    (ok : Qsc.forward self lam phi = .ok (x, y)) :
    Qsc.inverse self x y = .ok (Qsc.invert_face self (cos φf) θ area) := by
  have hp := pi_pos
  have n12 : (12.0 : ℝ) = 12 := by norm_num
  have hθm := abs_lt.mp hθ1
  have hcθ : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hback := theta_back hθ1.le
  have hrange := theta_range_strict hθ1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = θ + arccos (sin θ * cos (π / 4)) - π / 2 := ⟨_, rfl⟩
  rw [← hτ] at hback hrange
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = arctan (12 / π * τ) := ⟨_, rfl⟩
  have hμt : tan μ = 12 / π * τ := by rw [hμ, tan_arctan]
  have hμc : 0 < cos μ := by rw [hμ]; exact cos_arctan_pos _
  have hμr : -(π / 2) < μ ∧ μ < π / 2 := by rw [hμ]; exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  have hsc : |sin μ| < cos μ := by
    have h3 : |tan μ| < 1 := by
      rw [hμt, abs_mul, abs_of_pos (by positivity)]
      calc 12 / π * |τ| < 12 / π * (π / 12) := by gcongr
        _ = 1 := by field_simp
    rwa [tan_eq_sin_div_cos, abs_div, abs_of_pos hμc, div_lt_one hμc] at h3
  have hsc' := abs_lt.mp hsc
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - cos (arctan (1 / cos θ)) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD, cos_arctan, sub_pos, div_lt_one (by positivity)]
    apply lt_sqrt_of_sq_lt
    have : 0 < (1 / cos θ) ^ 2 := by positivity
    linarith
  have hsφ : cos φf < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl p2.le p1
    rwa [cos_zero] at this
  obtain ⟨t, ht⟩ : ∃ t, t = √((1 - cos φf) / (cos μ * cos μ) / D) := ⟨_, rfl⟩
  have hin : 0 < (1 - cos φf) / (cos μ * cos μ) / D := by
    have : 0 < 1 - cos φf := by linarith
    positivity
  have ht0 : 0 < t := by rw [ht]; exact sqrt_pos.mpr hin
  have ht2 : cos μ * cos μ * t * t * D = 1 - cos φf := by
    rw [mul_assoc _ t t, ← sq t, ht, sq_sqrt hin.le]; field_simp
  have hcl : Rs.clampF (1 - (1 - cos φf)) (-1) 1 = cos φf := by
    unfold Rs.clampF
    num_goal
    rw [sub_sub_cancel, ite_eq_right (not_lt.mpr (neg_one_le_cos φf)), ite_eq_right (not_lt.mpr hsφ.le)]
  unfold Qsc.forward at ok
  num_at ok
  simp only [hs, Bool.false_eq_true, ite_false, n12, ha] at ok
  rw [← hτ, ← hμ, ← hD, ← ht] at ok
  -- the end of the inverse, once the quarter and the angle in it are found
  have fin : ∀ m a, (∀ X Y : ℝ, X = x → Y = y → √(X * X + Y * Y) = t ∧
      (if 0 ≤ X ∧ |Y| ≤ X then (Complex.arg ⟨X, Y⟩, Area.A0) else if 0 ≤ Y ∧ |X| ≤ Y then
        (Complex.arg ⟨X, Y⟩ - π / 2, Area.A1) else if X < 0 ∧ |Y| ≤ -X then
        (if Complex.arg ⟨X, Y⟩ < 0 then Complex.arg ⟨X, Y⟩ + π else Complex.arg ⟨X, Y⟩ - π, Area.A2) else
        (Complex.arg ⟨X, Y⟩ + π / 2, Area.A3)) = (m, a)) → m = μ → a = area →
      Qsc.inverse self x y = .ok (Qsc.invert_face self (cos φf) θ area) := by
    intro m a h hm harea
    obtain ⟨h1, h2⟩ := h x y rfl rfl
    subst hm harea
    unfold Qsc.inverse
    num_goal
    simp only [hs, Bool.false_eq_true, ite_false, n12, h1, tan_arctan]
    by_cases c0 : 0 ≤ x ∧ |y| ≤ x
    · simp only [ite_eq_left c0, Prod.mk.injEq] at h2 ⊢
      rw [h2.1, ← h2.2, hμt, show π / 12 * (12 / π * τ) = τ by field_simp, hback, ← hD, ht2, hcl]
    simp only [ite_eq_right c0] at h2 ⊢
    by_cases c1 : 0 ≤ y ∧ |x| ≤ y
    · simp only [ite_eq_left c1, Prod.mk.injEq] at h2 ⊢
      rw [h2.1, ← h2.2, hμt, show π / 12 * (12 / π * τ) = τ by field_simp, hback, ← hD, ht2, hcl]
    simp only [ite_eq_right c1] at h2 ⊢
    by_cases c2 : x < 0 ∧ |y| ≤ -x
    · simp only [ite_eq_left c2, Prod.mk.injEq] at h2 ⊢
      rw [h2.1, ← h2.2, hμt, show π / 12 * (12 / π * τ) = τ by field_simp, hback, ← hD, ht2, hcl]
    · simp only [ite_eq_right c2, Prod.mk.injEq] at h2 ⊢
      rw [h2.1, ← h2.2, hμt, show π / 12 * (12 / π * τ) = τ by field_simp, hback, ← hD, ht2, hcl]
  have root : ∀ m : ℝ, √(t * cos m * (t * cos m) + t * sin m * (t * sin m)) = t := by
    intro m
    rw [show t * cos m * (t * cos m) + t * sin m * (t * sin m) = t ^ 2 by
      linear_combination t ^ 2 * sin_sq_add_cos_sq m, sqrt_sq ht0.le]
  have tsc : |t * sin μ| < t * cos μ := by rw [abs_mul, abs_of_pos ht0]; gcongr
  have tsc' := abs_lt.mp tsc
  have tc0 : 0 < t * cos μ := by positivity
  cases area
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    refine fin μ .A0 (fun X Y hX hY => ?_) rfl rfl
    rw [← ok.1] at hX
    rw [← ok.2] at hY
    subst hX hY
    exact ⟨root μ, by rw [ite_eq_left ⟨tc0.le, tsc.le⟩, arg_of ht0 rfl rfl (by linarith) (by linarith)]⟩
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    refine fin μ .A1 (fun X Y hX hY => ?_) rfl rfl
    have hr := root (μ + π / 2)
    have hA := arg_of (θ := μ + π / 2) ht0 rfl rfl (by linarith) (by linarith)
    rw [← ok.1] at hX
    rw [← ok.2] at hY
    subst hX hY
    refine ⟨hr, ?_⟩
    rw [hA, cos_add_pi_div_two, sin_add_pi_div_two, ite_eq_right (fun h => by
      have := h.2; rw [abs_of_pos tc0] at this; linarith), ite_eq_left ⟨tc0.le, by
      rw [mul_neg, abs_neg]; exact tsc.le⟩, add_sub_cancel_right]
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    refine fin μ .A2 (fun X Y hX hY => ?_) rfl rfl
    have hr := root (μ + π)
    rw [← ok.1] at hX
    rw [← ok.2] at hY
    subst hX hY
    refine ⟨hr, ?_⟩
    rw [cos_add_pi, sin_add_pi, ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by
      have := h.2; rw [mul_neg, abs_neg, abs_of_pos tc0] at this; linarith), ite_eq_left ⟨by linarith, by
      rw [mul_neg, abs_neg]; linarith⟩]
    rcases le_or_gt μ 0 with h | h
    · rw [arg_of (θ := μ + π) ht0 (by rw [cos_add_pi]) (by rw [sin_add_pi]) (by linarith) (by linarith),
        ite_eq_right (by linarith), add_sub_cancel_right]
    · rw [arg_of (θ := μ - π) ht0 (by rw [cos_sub_pi]) (by rw [sin_sub_pi]) (by linarith) (by linarith),
        ite_eq_left (by linarith), sub_add_cancel]
  · have e3 : (PI_HALFPI : ℝ) = π + π / 2 := by unfold PI_HALFPI; num_goal
    have c3 : cos (μ + (π + π / 2)) = sin μ := by rw [← add_assoc, cos_add_pi_div_two, sin_add_pi, neg_neg]
    have s3 : sin (μ + (π + π / 2)) = -cos μ := by rw [← add_assoc, sin_add_pi_div_two, cos_add_pi]
    simp only [Except.ok.injEq, Prod.mk.injEq, e3, c3, s3] at ok
    refine fin μ .A3 (fun X Y hX hY => ?_) rfl rfl
    have hr := root (μ + (π + π / 2))
    rw [c3, s3] at hr
    rw [← ok.1] at hX
    rw [← ok.2] at hY
    subst hX hY
    refine ⟨hr, ?_⟩
    rw [ite_eq_right (fun h => by have := h.2; rw [mul_neg, abs_neg, abs_of_pos tc0] at this; linarith),
      ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by
        have := h.2; rw [mul_neg, abs_neg, abs_of_pos tc0] at this; linarith),
      arg_of (θ := μ - π / 2) ht0 (by rw [cos_sub_pi_div_two]) (by rw [sin_sub_pi_div_two]) (by linarith) (by linarith),
      sub_add_cancel]

/-- The top face, sphere: every point off the pole, off the seam `lam = π` and off the diagonals comes back. -/
theorem Qsc.top_back (self : Qsc ℝ) (hf : self.face = .Top) (hs : self.ellipsoidal = false) {lam phi x y : ℝ}
    (h1 : -π < lam) (h2 : lam < π) (p1 : -(π / 2) < phi) (p2 : phi < π / 2)
    (d1 : |lam| ≠ π / 4) (d2 : |lam| ≠ π / 2 + π / 4) (ok : Qsc.forward self lam phi = .ok (x, y)) :
    Qsc.inverse self x y = .ok (lam, phi) := by
  have hp := pi_pos
  have a0 : lam ≠ π / 4 := fun h => d1 (by rw [h, abs_of_pos (by linarith)])
  have a1 : lam ≠ -(π / 4) := fun h => d1 (by rw [h, abs_neg, abs_of_pos (by linarith)])
  have a2 : lam ≠ π / 2 + π / 4 := fun h => d2 (by rw [h, abs_of_pos (by linarith)])
  have a3 : lam ≠ -(π / 2 + π / 4) := fun h => d2 (by rw [h, abs_neg, abs_of_pos (by linarith)])
  have hac : arccos (cos (π / 2 - phi)) = π / 2 - phi := arccos_cos (by linarith) (by linarith)
  have go : ∀ θ a, Qsc.face_angles self phi lam = (π / 2 - phi, θ, a) → |θ| < π / 4 →
      Qsc.invert_face self (cos (π / 2 - phi)) θ a = (lam, phi) → Qsc.inverse self x y = .ok (lam, phi) := by
    intro θ a ha hθ hi
    rw [Qsc.square_back self hs ha hθ (by linarith) (by linarith) ok, hi]
  have hfa : Qsc.face_angles self phi lam = if π / 4 ≤ lam ∧ lam ≤ π / 2 + π / 4 then (π / 2 - phi, lam - π / 2, Area.A0)
      else if π / 2 + π / 4 < lam ∨ lam ≤ -(π / 2 + π / 4) then
        (π / 2 - phi, if 0 < lam then lam - π else lam + π, Area.A1)
      else if -(π / 2 + π / 4) < lam ∧ lam ≤ -(π / 4) then (π / 2 - phi, lam + π / 2, Area.A2)
      else (π / 2 - phi, lam, Area.A3) := by
    unfold Qsc.face_angles
    simp only [hf]
    num_goal
  have hinv : ∀ c θ a, Qsc.invert_face self c θ a = ((match a with
      | .A0 => θ + π / 2
      | .A1 => (if θ < 0 then θ + π else θ - π)
      | .A2 => θ - π / 2
      | .A3 => θ), π / 2 - arccos c) := by
    intro c θ a
    unfold Qsc.invert_face
    simp only [hf, Id.run, pure]
    num_goal
    cases a <;> rfl
  by_cases c0 : π / 4 ≤ lam ∧ lam ≤ π / 2 + π / 4
  · rw [ite_eq_left c0] at hfa
    refine go _ _ hfa ?_ (by rw [hinv, hac]; refine Prod.ext ?_ ?_ <;> simp only <;> ring)
    rw [abs_lt]
    constructor
    · linarith [lt_of_le_of_ne c0.1 (Ne.symm a0)]
    · linarith [lt_of_le_of_ne c0.2 a2]
  rw [ite_eq_right c0] at hfa
  by_cases c1 : π / 2 + π / 4 < lam ∨ lam ≤ -(π / 2 + π / 4)
  · rw [ite_eq_left c1] at hfa
    rcases c1 with c1 | c1
    · rw [ite_eq_left (by linarith)] at hfa
      refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith) ?_
      rw [hinv, hac]; simp only
      rw [ite_eq_left (by linarith)]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    · rw [ite_eq_right (by linarith)] at hfa
      have c1' := lt_of_le_of_ne c1 a3
      refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith) ?_
      rw [hinv, hac]; simp only
      rw [ite_eq_right (by linarith)]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [ite_eq_right c1] at hfa
  rw [not_or, not_lt, not_le] at c1
  by_cases c2 : -(π / 2 + π / 4) < lam ∧ lam ≤ -(π / 4)
  · rw [ite_eq_left c2] at hfa
    have c2' := lt_of_le_of_ne c2.2 a1
    refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith [c2.1]) ?_
    rw [hinv, hac]; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rw [ite_eq_right c2] at hfa
    have c3 : -(π / 4) < lam := by by_contra h; exact c2 ⟨c1.2, not_lt.mp h⟩
    have c4 : lam < π / 4 := by by_contra h; exact c0 ⟨not_lt.mp h, c1.1⟩
    refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith) ?_
    rw [hinv, hac]; refine Prod.ext ?_ ?_ <;> simp only <;> ring

end ProjModel.Gen.projections.qsc
