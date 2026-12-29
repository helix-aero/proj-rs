import ProjProofs.Projections.Tinshift

/-! # `tinshift`: neighbouring triangles agree on their shared side -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.tinshift

/-- Continuity of the shift: on the side `i j` shared by the triangles `i j k` and `j i m`, both give the same value in
every column (target coordinates, height offset), the linear one between the two shared corners. So which of the two
neighbours the search picks does not matter. -/
theorem shared_side_agrees (tin : Tin ℝ) (i j k m cx cy : ℤ) (s a1 a2 a3 b1 b2 b3 : ℝ) (inside inside' : Bool) (x y : ℝ)
    (hx : x = s * tin.vertex i cx + (1 - s) * tin.vertex j cx)
    (hy : y = s * tin.vertex i cy + (1 - s) * tin.vertex j cy)
    (h1 : barycentric tin #[i, j, k] cx cy x y inside = some (a1, a2, a3))
    (h2 : barycentric tin #[j, i, m] cx cy x y inside' = some (b1, b2, b3)) (c : ℤ) :
    tin.vertex i c * a1 + tin.vertex j c * a2 + tin.vertex k c * a3 = s * tin.vertex i c + (1 - s) * tin.vertex j c ∧
    tin.vertex j c * b1 + tin.vertex i c * b2 + tin.vertex m c * b3 = s * tin.vertex i c + (1 - s) * tin.vertex j c := by
  have idx : ∀ p q r : ℤ, Rs.idx #[p, q, r] 0 = p ∧ Rs.idx #[p, q, r] 1 = q ∧ Rs.idx #[p, q, r] 2 = r := by
    intro p q r; refine ⟨?_, ?_, ?_⟩ <;> simp [Rs.idx]
  have e1 : tin.vertex (Rs.idx #[i, j, k] 0) cx * s + tin.vertex (Rs.idx #[i, j, k] 1) cx * (1 - s) +
      tin.vertex (Rs.idx #[i, j, k] 2) cx * 0 = x := by
    rw [(idx i j k).1, (idx i j k).2.1, hx]; ring
  have e2 : tin.vertex (Rs.idx #[i, j, k] 0) cy * s + tin.vertex (Rs.idx #[i, j, k] 1) cy * (1 - s) +
      tin.vertex (Rs.idx #[i, j, k] 2) cy * 0 = y := by
    rw [(idx i j k).1, (idx i j k).2.1, hy]; ring
  have f1 : tin.vertex (Rs.idx #[j, i, m] 0) cx * (1 - s) + tin.vertex (Rs.idx #[j, i, m] 1) cx * s +
      tin.vertex (Rs.idx #[j, i, m] 2) cx * 0 = x := by
    rw [(idx j i m).1, (idx j i m).2.1, hx]; ring
  have f2 : tin.vertex (Rs.idx #[j, i, m] 0) cy * (1 - s) + tin.vertex (Rs.idx #[j, i, m] 1) cy * s +
      tin.vertex (Rs.idx #[j, i, m] 2) cy * 0 = y := by
    rw [(idx j i m).1, (idx j i m).2.1, hy]; ring
  rw [← e1, ← e2] at h1
  rw [← f1, ← f2] at h2
  obtain ⟨rfl, rfl, rfl⟩ := barycentric_unique _ _ _ _ _ _ _ _ _ _ _ (by ring) h1
  obtain ⟨rfl, rfl, rfl⟩ := barycentric_unique _ _ _ _ _ _ _ _ _ _ _ (by ring) h2
  constructor <;> ring

end ProjModel.Gen.projections.models.tinshift
