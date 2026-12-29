import ProjProofs.LemmasC
import ProjProofs.Core.UnitsBatch
import ProjProofs.Core.BoundsBatch
import ProjModel.Gen.engine.plan.s02
import ProjModel.Gen.projections.conversions.s02

/-! # `push` / step / `pop` over a whole slice: failures do not shift the saved values -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.ChainJ6SB

open ProjModel.Gen ProjModel.Gen.engine ProjModel.Gen.engine.plan ProjModel.Gen.projections.conversions LotC

private theorem r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by simp [Rs.rangeI, Array.range_succ]

private theorem setIdx_same {β : Type} [Inhabited β] (a : Array β) (k : ℕ) : Rs.setIdx a k (Rs.idx a k) = a := by
  apply Array.ext
  · simp [Rs.setIdx]
  · intro i h1 h2
    simp only [Rs.setIdx, Rs.idx, Int.toNat_natCast]
    rw [Array.getElem_setIfInBounds]
    by_cases e : k = i
    · subst e; simp [Array.getD, h2]
    · simp [e]
    all_goals exact h2

private theorem push_apply (i : Fin 4) (c : Array (Coord ℝ)) (f : Array (Option TransformError))
    (s0 s1 s2 s3 : Array ℝ) :
    BatchStack.apply ⟨#[s0, s1, s2, s3]⟩ ⟨only i, true⟩ c f =
      (⟨Rs.setIdx #[s0, s1, s2, s3] i.val
        ((Rs.idx #[s0, s1, s2, s3] i.val) ++ c.map (fun p => axis_of p i.val))⟩, c) := by
  simp only [BatchStack.apply]
  have : (Int.ofNat (#[s0, s1, s2, s3] : Array (Array ℝ)).size) = 4 := rfl
  simp only [this, ← Array.forIn_toList, r4, List.forIn_cons, List.forIn_nil]
  fin_cases i <;> simp [only, Rs.idx, Rs.setIdx, id_bind]

/-- A `pop` after the matching `push` of a slice of the same length, whatever failed in between. -/
private theorem pop_apply (i : Fin 4) (c d : Array (Coord ℝ)) (h : d.size = c.size)
    (f : Array (Option TransformError)) (hf : f.size = c.size) (s0 s1 s2 s3 : Array ℝ) :
    let popped := BatchStack.apply ⟨Rs.setIdx #[s0, s1, s2, s3] i.val
      ((Rs.idx #[s0, s1, s2, s3] i.val) ++ c.map (fun p => axis_of p i.val))⟩ ⟨only i, false⟩ d f
    popped.2.size = d.size ∧ ∀ k : ℕ, k < d.size → Rs.idx popped.2 k =
      if (Rs.idx f k).isNone then set_axis (Rs.idx d k) i.val (axis_of (Rs.idx c k) i.val) else Rs.idx d k := by
  intro popped
  have hr : Rs.rangeI 0 (Rs.imin (Rs.imin (c.size : ℤ) (f.size : ℤ)) (c.size : ℤ)) =
      ((List.range c.size).map (fun k : ℕ => (k : ℤ))).toArray := by
    have : Rs.imin (Rs.imin (c.size : ℤ) (f.size : ℤ)) (c.size : ℤ) = (c.size : ℤ) := by simp [hf, Rs.imin]
    rw [this]
    apply Array.toList_inj.mp
    simp [Rs.rangeI]
  have loop := forIn_rewrite (fun k p => if (Rs.idx f k).isNone = true then
    set_axis p i.val (Rs.idx (c.map (fun p => axis_of p i.val)) k) else p) d c.size (by omega)
  have body : ∀ (col : Array ℝ) (l : List ℕ) (e : Array (Coord ℝ)),
      (forIn (m := Id) (l.map (fun k : ℕ => (k : ℤ))) e (fun k e =>
        if (Rs.idx f k).isNone = true then
          pure (ForInStep.yield (Rs.setIdx e k (set_axis (Rs.idx e k) i.val (Rs.idx col k))))
        else pure (ForInStep.yield e))) =
      forIn (m := Id) (l.map (fun k : ℕ => (k : ℤ))) e (fun k e => pure (ForInStep.yield
        (Rs.setIdx e k (if (Rs.idx f k).isNone = true then
          set_axis (Rs.idx e k) i.val (Rs.idx col k) else Rs.idx e k)))) := by
    intro col l
    induction l with
    | nil => intro e; rfl
    | cons n l ih =>
      intro e
      simp only [List.map_cons, List.forIn_cons]
      have : (if (Rs.idx f (n : ℤ)).isNone = true then
            (pure (ForInStep.yield (Rs.setIdx e n (set_axis (Rs.idx e n) i.val (Rs.idx col n)))) :
              Id (ForInStep (Array (Coord ℝ))))
          else pure (ForInStep.yield e)) =
          pure (ForInStep.yield (Rs.setIdx e n (if (Rs.idx f (n : ℤ)).isNone = true then
            set_axis (Rs.idx e n) i.val (Rs.idx col n) else Rs.idx e n))) := by
        split_ifs
        · rfl
        · rw [setIdx_same]
      rw [this]
      exact ih _
  have hq : popped.2 = Id.run (forIn ((List.range c.size).map (fun k : ℕ => (k : ℤ))) d
      (fun k e => pure (ForInStep.yield (Rs.setIdx e k (if (Rs.idx f k).isNone = true then
        set_axis (Rs.idx e k) i.val (Rs.idx (c.map (fun p => axis_of p i.val)) k) else Rs.idx e k))))) := by
    rw [← body]
    simp only [popped, BatchStack.apply]
    have : (Int.ofNat (Rs.setIdx (#[s0, s1, s2, s3] : Array (Array ℝ)) i.val
        ((Rs.idx #[s0, s1, s2, s3] i.val) ++ c.map (fun p => axis_of p i.val))).size) = 4 := by
      simp [Rs.setIdx]
    simp only [this, ← Array.forIn_toList (xs := Rs.rangeI 0 4), r4, List.forIn_cons, List.forIn_nil]
    have cs : (c.map (fun p => axis_of p i.val)).size = c.size := by simp
    generalize c.map (fun p => axis_of p i.val) = col at cs ⊢
    have l1 : ∀ a : Array ℝ, Rs.slice (a ++ col) (a.size : ℤ) ((a.size : ℤ) + c.size) = col := by
      intro a
      have e : ((a.size : ℤ) + c.size).toNat = a.size + col.size := by omega
      simp only [Rs.slice, e]; simp
    have l2 : ∀ a : Array ℝ, Rs.slice (a ++ col) 0 (a.size : ℤ) ++
        Rs.slice (a ++ col) ((a.size : ℤ) + c.size) ((a.size : ℤ) + c.size) = a := by
      intro a
      have e : ((a.size : ℤ) + c.size).toNat = a.size + col.size := by omega
      simp only [Rs.slice, e]; simp
    fin_cases i <;>
      simp [only, Rs.idx, Rs.setIdx, id_bind, h, cs, add_sub_cancel_right, l1, l2, hr, List.forIn_toArray,
        List.forIn_map]
  refine ⟨by rw [hq]; exact loop.1, fun k hk => ?_⟩
  rw [hq, loop.2 k hk, if_pos (by omega)]
  have hk' : k < c.size := by omega
  split_ifs
  · congr 1
    simp [Rs.idx, hk']
  · rfl

/-- `push +v_i` / `S` / `pop +v_i` over a slice, for a step `S` with the default batch method: every live point that
`S` accepts gets `S` of it with component `i` of the input put back, even when other points of the slice fail; a
refused one records its error; a point that had failed stays as it was. -/
theorem push_step_pop_batch (i : Fin 4) (S : Step ℝ) (hb : S.forward_batch = S.forward_batch')
    (hs : S.stack_op false = none) (c : Array (Coord ℝ)) (f : Array (Option TransformError)) (h : f.size = c.size)
    (k : ℕ) (hk : k < c.size) :
    let out := run_batch #[.Forward (PushPop.mk (only i) .Push).toStep, .Forward S,
      .Forward (PushPop.mk (only i) .Pop).toStep] c f
    (∀ e, Rs.idx f k = some e → Rs.idx out.1 k = Rs.idx c k ∧ Rs.idx out.2 k = some e) ∧
    (Rs.idx f k = none → match S.forward (Rs.idx c k) with
      | .ok d => Rs.idx out.1 k = set_axis d i.val (axis_of (Rs.idx c k) i.val) ∧ Rs.idx out.2 k = none
      | .error e => Rs.idx out.1 k = Rs.idx c k ∧ Rs.idx out.2 k = some e) := by
  intro out
  have pb := BoundsB.step_forward_batch S c f h.symm
  obtain ⟨w1, w2, w3⟩ := pb
  obtain ⟨d', hd'⟩ : ∃ x, x = (S.forward_batch' c f).1 := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ x, x = (S.forward_batch' c f).2 := ⟨_, rfl⟩
  rw [← hd'] at w1 w3
  rw [← hf'] at w2 w3
  obtain ⟨p1, p2⟩ := pop_apply i c d' w1 f' (w2.trans h) #[] #[] #[] #[]
  have eo : out = ((BatchStack.apply ⟨Rs.setIdx #[#[], #[], #[], #[]] i.val
      ((Rs.idx (#[#[], #[], #[], #[]] : Array (Array ℝ)) i.val) ++ c.map (fun p => axis_of p i.val))⟩
      ⟨only i, false⟩ d' f').2, f') := by
    have so1 : (PushPop.mk (only i) .Push).toStep.stack_op (α := ℝ) false = some ⟨only i, true⟩ := rfl
    have so2 : (PushPop.mk (only i) .Pop).toStep.stack_op (α := ℝ) false = some ⟨only i, false⟩ := rfl
    have e4 : (Array.replicate 4 default : Array (Array ℝ)) = #[#[], #[], #[], #[]] := rfl
    simp only [out, run_batch, id_bind, ← Array.forIn_toList (xs := #[_, _, _]), List.forIn_cons, List.forIn_nil,
      Option.bind_some, so1, so2, hs, hb, e4, push_apply]
    rw [hd', hf']
    rfl
  have ek := p2 k (by omega)
  have t := w3 k (by positivity) (by exact_mod_cast hk)
  rw [eo]
  dsimp only
  constructor
  · intro e he
    rw [he] at t
    unfold ProjModel.Gen.engine.Treated at t
    simp only at t
    obtain ⟨t1, t2⟩ := t
    refine ⟨?_, t2⟩
    rw [ek, t2]
    exact t1
  · intro he
    rw [he] at t
    unfold ProjModel.Gen.engine.Treated at t
    cases hS : S.forward (Rs.idx c k) with
    | ok d =>
      simp only [hS] at t ⊢
      obtain ⟨t1, t2⟩ := t
      refine ⟨?_, t2⟩
      rw [ek, t2, t1]
      rfl
    | error e =>
      simp only [hS] at t ⊢
      obtain ⟨t1, t2⟩ := t
      refine ⟨?_, t2⟩
      rw [ek, t2]
      exact t1

end ProjModel.ChainJ6SB
