import ProjProofs.LemmasA
import ProjModel.Gen.projections.peirce.s01

/-! # `peirce_q`: Peirce's quincuncial projection -/

namespace ProjModel.Gen.projections.peirce

open Real ProjModel.LotA

/-- Whatever the path of the iteration, its answer is a point the forward sends within `tol` of the point asked for,
and it is on the sphere as soon as the start is. -/
theorem generic_inverse_ok (x y lam phi tol : ℝ) (forward : ℝ → ℝ → ℝ × ℝ) (l p : ℝ) (hl : |lam| ≤ π) (hp : |phi| ≤ π / 2)
    (h : generic_inverse x y lam phi tol forward = .ok (l, p)) :
    |(forward l p).1 - x| < tol ∧ |(forward l p).2 - y| < tol ∧ |l| ≤ π ∧ |p| ≤ π / 2 := by
  have hpi := pi_pos
  unfold generic_inverse at h
  simp only [num_abs, num_pi, fracPi2_real, pure_ok, throw_error] at h
  generalize hm : (forIn (Rs.rangeI 0 15) _ _ : Except Gen.engine.TransformError _) = m at h
  rcases m with e | s
  · cases h
  have inv := array_inv _ _ (fun s => s.1 = none ∧ |s.2.1| ≤ π ∧ |s.2.2.1| ≤ π / 2)
    (fun s => ∃ l p, s.1 = some (l, p) ∧ |(forward l p).1 - x| < tol ∧ |(forward l p).2 - y| < tol ∧ |l| ≤ π ∧ |p| ≤ π / 2)
    ?_ ?_ _ s ⟨rfl, hl, hp⟩ hm
  · rcases inv with ⟨h1, -⟩ | ⟨l', p', h1, h2⟩
    · simp only [ok_bind, h1] at h; cases h
    · simp only [ok_bind, h1] at h; cases h; exact h2
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · cases e
    · split_ifs at e <;> (cases e; exact ⟨rfl, abs_clampF_le _ hpi.le, abs_clampF_le _ (by linarith)⟩)
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · next h => cases e; exact ⟨_, _, rfl, h.1, h.2, hs.2.1, hs.2.2⟩
    · split_ifs at e <;> cases e

/-- Hemisphere shapes refuse the other hemisphere. -/
theorem PeirceQ.north_refuses (self : PeirceQ ℝ) (lam phi : ℝ) (hs : self.shape = .North) (h : phi < -1.0e-9) :
    PeirceQ.forward self lam phi = .error .OutsideDomain := by
  unfold PeirceQ.forward hemisphere_rejected TOL
  simp only [hs, h, decide_true, ite_true, throw_error]; rfl

theorem PeirceQ.south_refuses (self : PeirceQ ℝ) (lam phi : ℝ) (hs : self.shape = .South) (h : -1.0e-9 < phi) :
    PeirceQ.forward self lam phi = .error .OutsideDomain := by
  unfold PeirceQ.forward hemisphere_rejected TOL
  simp only [hs, gt_iff_lt, h, decide_true, ite_true, throw_error]; rfl

theorem PeirceQ.inverse_only_two (self : PeirceQ ℝ) (x y : ℝ) (hs : self.shape ≠ .Square) (hd : self.shape ≠ .Diamond) :
    PeirceQ.inverse self x y = .error .NoInverse := by
  unfold PeirceQ.inverse
  rcases h : self.shape <;> first | exact absurd h hs | exact absurd h hd | rfl

/-- The elliptic integral is taken by a polynomial in the square of the angle: it is odd. -/
theorem ell_int_5_odd (t : ℝ) : ell_int_5 (-t) = -ell_int_5 t := by
  unfold ell_int_5
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

end ProjModel.Gen.projections.peirce
