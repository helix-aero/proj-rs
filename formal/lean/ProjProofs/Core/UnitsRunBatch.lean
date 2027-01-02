import ProjProofs.LemmasC
import ProjModel.Gen.engine.plan.s02
import ProjModel.Gen.projections.axisswap.s02

/-! # An affine entry of the plan run on a batch, and the two keys of `axisswap` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.engine.plan

open LotC

/-- A loop that rewrites the places `0..n` one after the other rewrites each of them once. -/
theorem forIn_rewrite_points {β : Type} [Inhabited β] (g : ℤ → β → β) (a : Array β) (n : ℕ) (hn : n ≤ a.size) :
    let r := Id.run (forIn ((List.range n).map (fun k : ℕ => (k : ℤ))) a
      (fun k c => pure (ForInStep.yield (Rs.setIdx c k (g k (Rs.idx c k))))))
    r.size = a.size ∧ ∀ k : ℕ, k < a.size → Rs.idx r k = if k < n then g k (Rs.idx a k) else Rs.idx a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    simp only [List.forIn_pure_yield_eq_foldl, List.map_id', Id.run_pure] at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    obtain ⟨hs, hv⟩ := ih
    generalize ((List.range n).map (fun k : ℕ => (k : ℤ))).foldl
      (fun c k => Rs.setIdx c k (g k (Rs.idx c k))) a = r at hs hv ⊢
    refine ⟨by simp [Rs.setIdx, hs], fun k hk => ?_⟩
    rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by simp; omega)]
    by_cases e : (n : ℤ) = (k : ℤ)
    · have : n = k := by omega
      subst this
      rw [if_pos rfl, hv n hk, if_neg (lt_irrefl _), if_pos (by omega)]
    · rw [if_neg e, hv k hk]
      have : n ≠ k := by omega
      by_cases h : k < n
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

theorem setIdx_self {β : Type} [Inhabited β] (a : Array β) (k : ℕ) : Rs.setIdx a k (Rs.idx a k) = a := by
  apply Array.ext
  · simp [Rs.setIdx]
  · intro i h1 h2
    simp only [Rs.setIdx, Rs.idx, Int.toNat_natCast]
    rw [Array.getElem_setIfInBounds]
    by_cases e : k = i
    · subst e; simp [Array.getD, h2]
    · simp [e]
    all_goals exact h2

/-- On a batch, an affine entry maps each point that has not failed, as the point by point run does, and touches
nothing else. -/
theorem run_batch_affine (a : Affine ℝ) (c : Array (Gen.engine.Coord ℝ)) (failed : Array (Option Gen.engine.TransformError))
    (h : failed.size = c.size) :
    (run_batch #[.Affine a] c failed).2 = failed ∧ (run_batch #[.Affine a] c failed).1.size = c.size ∧
      ∀ k : ℕ, k < c.size → Rs.idx (run_batch #[.Affine a] c failed).1 k =
        if (Rs.idx failed k).isNone then a.apply (Rs.idx c k) else Rs.idx c k := by
  have body : ∀ (k : ℤ) (e : Array (Gen.engine.Coord ℝ)) (n : ℕ), k = n →
      (if (Rs.idx failed k).isNone = true then Rs.setIdx e k (a.apply (Rs.idx e k)) else e) =
        Rs.setIdx e k (if (Rs.idx failed k).isNone = true then a.apply (Rs.idx e k) else Rs.idx e k) := by
    rintro k e n rfl
    split_ifs
    · rfl
    · rw [setIdx_self]
  have hr : Rs.rangeI 0 (Rs.imin (Int.ofNat c.size) (Int.ofNat failed.size)) =
      ((List.range c.size).map (fun k : ℕ => (k : ℤ))).toArray := by
    have : Rs.imin (Int.ofNat c.size) (Int.ofNat failed.size) = (c.size : ℤ) := by simp [h, Rs.imin]
    rw [this]
    apply Array.toList_inj.mp
    simp [Rs.rangeI]
  have e : run_batch #[.Affine a] c failed =
      (Id.run (forIn ((List.range c.size).map (fun k : ℕ => (k : ℤ))) c (fun k e => pure (ForInStep.yield
        (Rs.setIdx e k (if (Rs.idx failed k).isNone = true then a.apply (Rs.idx e k) else Rs.idx e k))))), failed) := by
    have loop : ∀ (l : List ℕ) (e : Array (Gen.engine.Coord ℝ)),
        (forIn (m := Id) (l.map (fun k : ℕ => (k : ℤ))) e (fun k e =>
          if (Rs.idx failed k).isNone = true then pure (ForInStep.yield (Rs.setIdx e k (a.apply (Rs.idx e k))))
          else pure (ForInStep.yield e))) =
        forIn (m := Id) (l.map (fun k : ℕ => (k : ℤ))) e (fun k e => pure (ForInStep.yield
          (Rs.setIdx e k (if (Rs.idx failed k).isNone = true then a.apply (Rs.idx e k) else Rs.idx e k)))) := by
      intro l
      induction l with
      | nil => intro e; rfl
      | cons n l ih =>
        intro e
        simp only [List.map_cons, List.forIn_cons]
        rw [← body n e n rfl]
        split_ifs <;> exact ih _
    unfold run_batch
    simp only [← Array.forIn_toList (xs := #[Exec.Affine a]), List.forIn_cons, List.forIn_nil, Option.bind_none, hr,
      List.forIn_toArray]
    rw [← loop]
    rfl
  have g := forIn_rewrite_points (fun k p => if (Rs.idx failed k).isNone = true then a.apply p else p) c c.size
    (le_refl _)
  rw [e]
  refine ⟨rfl, g.1, fun k hk => ?_⟩
  rw [g.2 k hk, if_pos hk]

end ProjModel.Gen.engine.plan
