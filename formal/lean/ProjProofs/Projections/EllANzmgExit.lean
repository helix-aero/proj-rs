import ProjProofs.Projections.Nzmg
import ProjProofs.LemmasC

/-! # `nzmg`: what an answer of the Newton loop of the inverse is -/

namespace ProjModel.Gen.projections.nzmg

open Real LemmasB ProjModel.LotC

/-- `q` is a Newton step, no longer than `1e-10`, from a point `p`, for the series of the grid at `y + i x`. -/
def LastStep (x y : ℝ) (q : Complex ℝ) : Prop :=
  ∃ p : Complex ℝ, toC (zpolyd1 p BF).2 ≠ 0 ∧
    toC q = toC p - (poly BF (toC p) - ⟨y, x⟩) / toC (zpolyd1 p BF).2 ∧
    |q.re - p.re| + |q.im - p.im| ≤ 1e-10

/-- Whatever `unit_inverse` answers comes from such a step: the longitude is its imaginary part, the latitude the series
`TPHI` at its real part. -/
theorem Nzmg.unit_inverse_exit (self : Nzmg ℝ) (x y lam phi : ℝ) (ok : Nzmg.unit_inverse self x y = .ok (lam, phi)) :
    ∃ q : Complex ℝ, LastStep x y q ∧ lam = q.im ∧ phi = self.phi0 + horner q.re TPHI * SEC5_TO_RAD := by
  unfold Nzmg.unit_inverse at ok
  simp only [← Array.forIn_toList] at ok
  obtain ⟨s, hs, ok⟩ := bind_eq_ok ok
  have key : s.2 = true → LastStep x y s.1 := by
    revert hs
    generalize (Rs.rangeI 0 20).toList = l
    have : ∀ (l : List ℤ) (p : Complex ℝ) (f : ℤ → Complex ℝ × Bool → Except Gen.engine.TransformError
          (ForInStep (Complex ℝ × Bool))),
        (∀ a p r, f a (p, false) = .ok r → (∃ q, r = .yield (q, false)) ∨ (∃ q, r = .done (q, true) ∧ LastStep x y q)) →
        ∀ s, forIn l (p, false) f = .ok s → s.2 = true → LastStep x y s.1 := by
      intro l
      induction l with
      | nil =>
        intro p f _ s h ht
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact Bool.noConfusion ht
      | cons a l ih =>
        intro p f hf s h ht
        rw [List.forIn_cons] at h
        obtain ⟨r, hr, h⟩ := bind_eq_ok h
        rcases hf a p r hr with ⟨q, rfl⟩ | ⟨q, rfl, hq⟩
        · exact ih q f hf s h ht
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact hq
    intro hs
    refine this l _ _ ?_ s hs
    intro a p r h
    dsimp only at h
    split at h
    · cases h
    rename_i hden
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i hsmall
      cases h
      refine Or.inr ⟨_, rfl, p, ?_⟩
      num_at hden
      num_at hsmall
      simp only [show (0.0 : ℝ) = 0 by norm_num, EPSLN, show (1.0e-10 : ℝ) = 1e-10 by norm_num] at hden hsmall
      obtain ⟨-, ha, -⟩ := table p
      rw [← ha]
      have hne : toC (zpolyd1 p BF).2 ≠ 0 := fun c => hden (by
        rw [show (zpolyd1 p BF).2.re = 0 from congrArg _root_.Complex.re c,
          show (zpolyd1 p BF).2.im = 0 from congrArg _root_.Complex.im c]
        ring)
      refine ⟨hne, ?_, ?_⟩
      · rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hne]
        have hn : (zpolyd1 p BF).2.re * (zpolyd1 p BF).2.re + (zpolyd1 p BF).2.im * (zpolyd1 p BF).2.im ≠ 0 := hden
        rw [_root_.Complex.ext_iff]
        num_goal
        simp only [toC, _root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.sub_re,
          _root_.Complex.sub_im]
        simp only [← sq] at hn ⊢
        constructor <;> field_simp <;> ring
      · num_goal
        simp only [add_sub_cancel_left]
        exact hsmall
    · cases h
      exact Or.inl ⟨_, rfl⟩
  obtain ⟨p, c⟩ := s
  dsimp only at ok key
  split at ok
  · cases ok
  rename_i hc
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  exact ⟨p, key (by simpa using hc), ok.1.symm, ok.2.symm⟩

end ProjModel.Gen.projections.nzmg
