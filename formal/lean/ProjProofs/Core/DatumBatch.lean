import ProjProofs.LemmasC
import ProjModel.Gen.engine.datum_ops.s02
import ProjModel.Gen.engine.legacy.s01

/-! # Batches of the datum steps: the point by point way, skipping the points that already failed -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine

open LotC

/-- The loop shared by the batches without precomputation. -/
theorem datum_map_loop (g : Coord ℝ → Coord ℝ) (coords : Array (Coord ℝ)) (failed : Array (Option TransformError))
    (n : Int) (hn : 0 ≤ n) (hc : n = coords.size) :
    let out := Id.run (forIn (Rs.rangeI 0 n) coords fun i s =>
      if (Rs.idx failed i).isNone = true then pure (ForInStep.yield (Rs.setIdx s i (g (Rs.idx s i))))
      else pure (ForInStep.yield s))
    out.size = coords.size ∧ ∀ j : Int, 0 ≤ j → j < n →
      Rs.idx out j = if (Rs.idx failed j).isNone = true then g (Rs.idx coords j) else Rs.idx coords j := by
  refine range_inv 0 n hn coords _
    (fun k s => s.size = coords.size ∧ ∀ j : Int, 0 ≤ j → j < n →
      Rs.idx s j = if j < k ∧ (Rs.idx failed j).isNone = true then g (Rs.idx coords j) else Rs.idx coords j)
    (fun out => out.size = coords.size ∧ ∀ j : Int, 0 ≤ j → j < n →
      Rs.idx out j = if (Rs.idx failed j).isNone = true then g (Rs.idx coords j) else Rs.idx coords j)
    ?_ ?_ ?_
  · exact ⟨rfl, fun j h0 _ => by rw [if_neg]; rintro ⟨h, -⟩; omega⟩
  · rintro s ⟨hs, h⟩
    exact ⟨hs, fun j h0 h1 => by rw [h j h0 h1]; simp only [h1, true_and]⟩
  · rintro i s h0 h1 ⟨hs, h⟩
    have hi : i.toNat < s.size := by omega
    refine Or.inr ?_
    by_cases hf : (Rs.idx failed i).isNone = true
    · refine ⟨_, by simp only [hf, if_true]; rfl, by simpa using hs, fun j j0 j1 => ?_⟩
      rw [idx_setIdx s i j _ h0 j0 hi]
      by_cases e : j = i
      · subst e
        rw [h j j0 j1]
        simp [hf]
      · have e' : ¬ i = j := fun c => e c.symm
        simp only [e, e', if_false]
        rw [h j j0 j1]
        have : (j < i + 1) = (j < i) := propext (by omega)
        simp only [this]
    · refine ⟨_, by rw [if_neg hf]; rfl, hs, fun j j0 j1 => ?_⟩
      rw [h j j0 j1]
      by_cases e : j = i
      · subst e; simp [hf]
      · have : (j < i + 1) = (j < i) := propext (by omega)
        simp only [this]

/-- A Helmert that depends on the epoch runs a batch as the single points: the same answer for every point
that had not failed, the others untouched, and no new failure. -/
theorem datum_ops.EpochShift.forward_batch_pointwise (self : datum_ops.EpochShift ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size) (hf : self.fixed = none) :
    let out := self.forward_batch coords failed
    out.2 = failed ∧ out.1.size = coords.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      Rs.idx out.1 j = if (Rs.idx failed j).isNone = true then self.apply (Rs.idx coords j) .Forward
        else Rs.idx coords j := by
  have m : Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size) = coords.size := by
    rw [← hl]; simp [Rs.imin]
  have l := datum_map_loop (fun c => self.apply c .Forward) coords failed coords.size (Int.natCast_nonneg _) rfl
  unfold datum_ops.EpochShift.forward_batch
  simp only [hf, m]
  exact ⟨rfl, l⟩

theorem datum_ops.EpochShift.inverse_batch_pointwise (self : datum_ops.EpochShift ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size) (hf : self.fixed = none) :
    let out := self.inverse_batch coords failed
    out.2 = failed ∧ out.1.size = coords.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      Rs.idx out.1 j = if (Rs.idx failed j).isNone = true then self.apply (Rs.idx coords j) .Inverse
        else Rs.idx coords j := by
  have m : Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size) = coords.size := by
    rw [← hl]; simp [Rs.imin]
  have l := datum_map_loop (fun c => self.apply c .Inverse) coords failed coords.size (Int.natCast_nonneg _) rfl
  unfold datum_ops.EpochShift.inverse_batch
  simp only [hf, m]
  exact ⟨rfl, l⟩

end ProjModel.Gen.engine
