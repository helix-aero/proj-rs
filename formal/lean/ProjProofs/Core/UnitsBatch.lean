import ProjProofs.LemmasC
import ProjModel.Gen.engine.plan.s02

/-! # The stack of a batch: each point gets back its own saved component -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.engine.plan

open LotC

/-- A loop that rewrites the places `0..n` one after the other rewrites each of them once. -/
theorem forIn_rewrite {β : Type} [Inhabited β] (g : ℤ → β → β) (a : Array β) (n : ℕ) (hn : n ≤ a.size) :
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

/-- The selection of one component. -/
def only (i : Fin 4) : Array Bool := #[decide (i = 0), decide (i = 1), decide (i = 2), decide (i = 3)]

/-- A batch `push` then `pop` of one component, with no failed point: the stacks are as before and point `k` of the
second batch gets the component that point `k` of the first one had. -/
theorem batch_push_pop (α : Type) [Num α] (i : Fin 4) (c d : Array (Gen.engine.Coord α)) (h : d.size = c.size)
    (s0 s1 s2 s3 : Array α) :
    let failed : Array (Option Gen.engine.TransformError) := Array.replicate c.size none
    let pushed := BatchStack.apply ⟨#[s0, s1, s2, s3]⟩ ⟨only i, true⟩ c failed
    let popped := BatchStack.apply pushed.1 ⟨only i, false⟩ d failed
    pushed.2 = c ∧ popped.1.axes = #[s0, s1, s2, s3] ∧ popped.2.size = d.size ∧
      ∀ k : ℕ, k < d.size → Rs.idx popped.2 k = set_axis (Rs.idx d k) i.val (axis_of (Rs.idx c k) i.val) := by
  intro failed pushed popped
  have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by simp [Rs.rangeI, Array.range_succ]
  have hp : pushed = (⟨Rs.setIdx #[s0, s1, s2, s3] i.val
      ((Rs.idx #[s0, s1, s2, s3] i.val) ++ c.map (fun p => axis_of p i.val))⟩, c) := by
    simp only [pushed, BatchStack.apply]
    have : (Int.ofNat (#[s0, s1, s2, s3] : Array (Array α)).size) = 4 := rfl
    simp only [this, ← Array.forIn_toList, r4, List.forIn_cons, List.forIn_nil]
    fin_cases i <;> simp [only, Rs.idx, Rs.setIdx, id_bind]
  have hr : Rs.rangeI 0 (Rs.imin (Rs.imin (Int.ofNat d.size) (Int.ofNat failed.size)) (Int.ofNat c.size)) =
      ((List.range c.size).map (fun k : ℕ => (k : ℤ))).toArray := by
    have : Rs.imin (Rs.imin (Int.ofNat d.size) (Int.ofNat failed.size)) (Int.ofNat c.size) = (c.size : ℤ) := by
      simp [failed, h, Rs.imin]
    rw [this]
    apply Array.toList_inj.mp
    simp [Rs.rangeI]
  have nofail : ∀ k : ℤ, (Rs.idx failed k).isNone = true := by
    intro k
    simp only [Rs.idx, failed, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl
  have loop := forIn_rewrite (fun k p => set_axis p i.val (Rs.idx (c.map (fun p => axis_of p i.val)) k)) d c.size
    (by omega)
  have hq : popped = (⟨#[s0, s1, s2, s3]⟩, Id.run (forIn ((List.range c.size).map (fun k : ℕ => (k : ℤ))) d
      (fun k e => pure (ForInStep.yield (Rs.setIdx e k
        (set_axis (Rs.idx e k) i.val (Rs.idx (c.map (fun p => axis_of p i.val)) k))))))) := by
    simp only [popped, hp, BatchStack.apply]
    have : (Int.ofNat (Rs.setIdx (#[s0, s1, s2, s3] : Array (Array α)) i.val
        ((Rs.idx #[s0, s1, s2, s3] i.val) ++ c.map (fun p => axis_of p i.val))).size) = 4 := by
      simp [Rs.setIdx]
    simp only [this, ← Array.forIn_toList (xs := Rs.rangeI 0 4), r4, List.forIn_cons, List.forIn_nil]
    have cs : (c.map (fun p => axis_of p i.val)).size = c.size := by simp
    generalize c.map (fun p => axis_of p i.val) = col at cs hr ⊢
    have l1 : ∀ a : Array α, Rs.slice (a ++ col) (a.size : ℤ) ((a.size : ℤ) + c.size) = col := by
      intro a
      have e : ((a.size : ℤ) + c.size).toNat = a.size + col.size := by omega
      simp only [Rs.slice, e]; simp
    have l2 : ∀ a : Array α, Rs.slice (a ++ col) 0 (a.size : ℤ) ++
        Rs.slice (a ++ col) ((a.size : ℤ) + c.size) ((a.size : ℤ) + c.size) = a := by
      intro a
      have e : ((a.size : ℤ) + c.size).toNat = a.size + col.size := by omega
      simp only [Rs.slice, e]; simp
    have hr2 : Rs.rangeI 0 (Rs.imin (Rs.imin (c.size : ℤ) (failed.size : ℤ)) (c.size : ℤ)) =
        ((List.range c.size).map (fun k : ℕ => (k : ℤ))).toArray := by
      simpa [h] using hr
    have nf : ∀ k : ℕ, failed[k]?.getD default = none := by
      intro k
      simp only [failed, Array.getElem?_replicate]
      split_ifs <;> rfl
    fin_cases i <;>
      simp [only, Rs.idx, Rs.setIdx, id_bind, h, cs, add_sub_cancel_right, l1, l2, hr2, nf, List.forIn_toArray,
        List.forIn_map]
  have e : popped.2 = Id.run (forIn ((List.range c.size).map (fun k : ℕ => (k : ℤ))) d
      (fun k e => pure (ForInStep.yield (Rs.setIdx e k
        (set_axis (Rs.idx e k) i.val (Rs.idx (c.map (fun p => axis_of p i.val)) k)))))) := by rw [hq]
  refine ⟨by rw [hp], by rw [hq], ?_, ?_⟩
  · rw [e]; exact loop.1
  · intro k hk
    rw [e, loop.2 k hk, if_pos (by omega)]
    congr 1
    have hk' : k < c.size := by omega
    simp [Rs.idx, hk']

end ProjModel.Gen.engine.plan
