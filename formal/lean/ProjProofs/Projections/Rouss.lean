import ProjProofs.LemmasA
import ProjModel.Gen.projections.rouss.s01
import ProjModel.Gen.projections.rouss.s02

/-! # `rouss`: the Roussilhe stereographic projection -/

namespace ProjModel.Gen.projections.rouss

open Real ProjModel.LotA

/-- The meridian arc is inverted by at most twenty steps: an answer is one step under `1e-14` past a point whose arc is
the one asked for to that order. -/
theorem Mdist.inverse_exit (self : Mdist ℝ) (d phi : ℝ) (h : Mdist.inverse self d = .ok phi) :
    ∃ z, |phi - z| < 1.0e-14 ∧ |(Mdist.forward self z - d) * ((1 - self.es * sin z * sin z) * √(1 - self.es * sin z * sin z)) *
      (1 / (1 - self.es))| < 1.0e-14 := by
  unfold Mdist.inverse at h
  simp only [num_sin, num_sqrt, num_abs, lit1, pure_ok, throw_error] at h
  generalize hm : (forIn (Rs.rangeI 0 20) _ _ : Except Gen.engine.TransformError _) = m at h
  rcases m with e | s
  · cases h
  have inv := array_inv _ _ (fun s => s.1 = none)
    (fun s => ∃ p, s.1 = some p ∧ ∃ z, |p - z| < 1.0e-14 ∧ |(Mdist.forward self z - d) * ((1 - self.es * sin z * sin z) * √(1 - self.es * sin z * sin z)) *
      (1 / (1 - self.es))| < 1.0e-14) ?_ ?_ _ s rfl hm
  · rcases inv with h1 | ⟨p, h1, h2⟩
    · simp only [ok_bind, h1] at h; cases h
    · simp only [ok_bind, h1] at h; cases h; exact h2
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · cases e
    · cases e; rfl
  · intro a s s' hs e
    beta_reduce at e
    split at e
    · next h1 =>
      cases e
      refine ⟨_, rfl, s.2, ?_, h1⟩
      rw [sub_sub_cancel_left, abs_neg]; exact h1
    · cases e

end ProjModel.Gen.projections.rouss
