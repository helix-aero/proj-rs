import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: the ends written in the steps of a chain -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Fix

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

theorem via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

variable {α : Type} [Num α]

/-- A step that is a conversion without a source and without a target. -/
def Bare (a : ConcatenatedStep α) : Prop :=
  ∃ c, a.operation' = .Conversion c ∧ c.source_crs.isNone = true ∧ c.target_crs.isNone = true

/-- The step that runs the other way. -/
def turned (a : ConcatenatedStep α) : ConcatenatedStep α := { a with operation := a.operation.inverse }

/-- A step is left as it was, or it had no ends and it received two; it is turned when it was forward and undoes the projection of the CRS it
starts from. -/
def Kept (a b : ConcatenatedStep α) : Prop :=
  b = a ∨ (Bare a ∧ ∃ s t, b = set_effective_endpoints a s t ∨
    (¬ (a.reverse = true) ∧ undoes_projection a.operation' s = true ∧ b = set_effective_endpoints (turned a) s t))

/-- The steps after the loop reached the place `i`. -/
def At (steps : Array (ConcatenatedStep α)) (i : Int) (s : Array (ConcatenatedStep α)) : Prop :=
  s.size = steps.size ∧ (∀ j : Int, i ≤ j → 1 ≤ j → Rs.idx s j = Rs.idx steps j) ∧ ∀ j : Int, 0 ≤ j → Kept (Rs.idx steps j) (Rs.idx s j)

theorem At.next {steps s : Array (ConcatenatedStep α)} {i : Int} (h : At steps i s) : At steps (i + 1) s :=
  ⟨h.1, fun j a b => h.2.1 j (by omega) b, h.2.2⟩

theorem At.write {steps s : Array (ConcatenatedStep α)} {i : Int} (h : At steps i s) (h1 : 1 ≤ i) (h2 : i < Int.ofNat steps.size)
    (z : ConcatenatedStep α) (b : Kept (Rs.idx s i) z) : At steps (i + 1) (Rs.setIdx s i z) := by
  have e := h.2.1 i (Int.le_refl _) h1
  have hs := h.1
  have h2 : i < (steps.size : Int) := h2
  refine ⟨by simpa using hs, fun j a c => ?_, fun j a => ?_⟩
  · rw [LotC.idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega)]
    exact h.2.1 j (by omega) c
  · rw [LotC.idx_setIdx _ _ _ _ (by omega) (by omega) (by omega)]
    split
    · subst_vars
      rw [e] at b
      exact b
    · exact h.2.2 j a

/-- `assign_missing_conversion_crs` gives back as many steps, in the same places; a step changes only when it is a conversion without a source and
without a target, and only by receiving the two, turned when it was forward and undoes the projection of the CRS it starts from. A transformation, or a conversion that has an end, is never touched. -/
theorem n1_assign_missing_conversion_crs (steps : Array (ConcatenatedStep α)) (source target : Crs α) :
    (assign_missing_conversion_crs steps source target).size = steps.size
      ∧ ∀ j : Int, 0 ≤ j → Kept (Rs.idx steps j) (Rs.idx (assign_missing_conversion_crs steps source target) j) := by
  let G := fun r : Array (ConcatenatedStep α) => r.size = steps.size ∧ ∀ j : Int, 0 ≤ j → Kept (Rs.idx steps j) (Rs.idx r j)
  change G _
  by_cases z : steps.size = 0
  · have : steps = #[] := Array.eq_empty_of_size_eq_zero z
    subst this
    have e : assign_missing_conversion_crs #[] source target = #[] := by simp [assign_missing_conversion_crs, Rs.rangeI, show Array.range 0 = #[] from rfl]; rfl
    rw [e]
    exact ⟨rfl, fun j _ => Or.inl rfl⟩
  have start : At steps 1 steps := ⟨rfl, fun _ _ _ => rfl, fun _ _ => Or.inl rfl⟩
  unfold assign_missing_conversion_crs
  extract_lets steps0 len blank loop first
  have loop_ok : ∀ u s, At steps 1 s → G (Id.run (loop u s)) := by
    intro u s hs
    dsimp -zeta only [loop]
    refine via _ _ G (At steps len) (LotC.range_inv 1 len (by change (1 : Int) ≤ (steps.size : Int); omega) _ _ (At steps) (At steps len) hs (fun _ h => h) ?_)
      (fun s h => ⟨h.1, h.2.2⟩)
    intro i s h1 h2 hs
    have go : ∃ s', (pure (ForInStep.yield s) : Id (ForInStep (Array (ConcatenatedStep α)))) = .yield s' ∧ At steps (i + 1) s' := ⟨s, rfl, hs.next⟩
    refine Or.inr ?_
    extract_lets s0 kind prev next src flipped body
    have hk : (Rs.idx s i).operation' = kind := rfl
    clear_value kind prev next
    have body_ok : Bare (Rs.idx s i) → ∀ u m, ∃ s', body u m = .yield s' ∧ At steps (i + 1) s' := by
      intro b u m
      have put : ∀ x y, ∃ s', (pure (ForInStep.yield (Rs.setIdx s i (set_effective_endpoints (Rs.idx s i) x y))) : Id (ForInStep (Array (ConcatenatedStep α)))) = .yield s'
          ∧ At steps (i + 1) s' := fun x y => ⟨_, rfl, hs.write h1 h2 _ (Or.inr ⟨b, x, y, Or.inl rfl⟩)⟩
      have flip : ∀ x y, ¬ ((Rs.idx s0 i).reverse = true) ∧ undoes_projection (Rs.idx s0 i).operation' x = true →
          ∃ s', (pure (ForInStep.yield (Rs.setIdx flipped i (set_effective_endpoints (Rs.idx flipped i) x y))) :
            Id (ForInStep (Array (ConcatenatedStep α)))) = .yield s' ∧ At steps (i + 1) s' := by
        intro x y c
        have e : Rs.idx flipped i = turned (Rs.idx s i) := by
          have h2' : i < (s.size : Int) := by rw [hs.1]; exact h2
          show Rs.idx (Rs.setIdx s i (turned (Rs.idx s i))) i = _
          rw [LotC.idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), ite_eq_left rfl]
        have e2 : ∀ z, Rs.setIdx flipped i z = Rs.setIdx s i z := by
          intro z
          show Rs.setIdx (Rs.setIdx s i (turned (Rs.idx s i))) i z = _
          simp [Rs.setIdx]
        rw [e, e2]
        exact ⟨_, rfl, hs.write h1 h2 _ (Or.inr ⟨b, x, y, Or.inr ⟨c.1, c.2, rfl⟩⟩)⟩
      clear_value flipped
      dsimp only [body]
      repeat' first | exact put _ _ | exact go | exact flip _ _ (by assumption) | split
    clear_value body
    split
    · rename_i c
      split
      · rename_i n
        exact body_ok ⟨c, hk, n.1, n.2⟩ _ _
      · exact go
    · exact go
  clear_value loop
  split
  swap
  · exact loop_ok _ _ start
  split
  swap
  · exact loop_ok _ _ start
  rename_i b
  have b : Bare (Rs.idx steps 0) := by
    dsimp only [first] at b
    split at b
    · rename_i c e
      split at b
      · rename_i n
        exact ⟨c, e, n.1, n.2⟩
      · cases b
    · cases b
  split
  swap
  · exact loop_ok _ _ start
  refine loop_ok _ _ ⟨LotC.setIdx_size _ _ _, fun j a c => ?_, fun j a => ?_⟩
  · rw [LotC.idx_setIdx _ _ _ _ (by omega) (by omega) (by change 0 < steps.size; omega), ite_eq_right (by omega)]
  · rw [LotC.idx_setIdx _ _ _ _ (by omega) (by omega) (by change 0 < steps.size; omega)]
    split
    · subst_vars
      exact Or.inr ⟨b, _, _, Or.inl rfl⟩
    · exact Or.inl rfl

end ProjModel.N1Fix
