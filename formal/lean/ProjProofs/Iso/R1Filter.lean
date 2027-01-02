import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: which operations the filter on the area keeps -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R1Filter

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private theorem r1via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

variable {α : Type} [Num α]

/-- An operation whose extent holds the area, or only meets it when a partial intersection is enough. -/
def R1Reaches (criterion : SpatialCriterion) (area : ObjectDomain α) (o : CoordinateOperation α) : Prop :=
  ∃ extent, operation_extent o = some extent ∧ match criterion with
    | .StrictContainment => extent_contains extent area = true
    | .PartialIntersection => extent_intersects extent area = true

/-- An operation within the accuracy asked for, and without a ballpark step when these are forbidden. -/
def R1Allowed (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Prop :=
  (r ()).part1.iso19111_factory_accuracy_allowed o context.desired_accuracy = true
    ∧ ¬ (context.ballpark = .Forbid ∧ o.has_ballpark_transformation = true)

private def R1Inv (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α)
    (area : ObjectDomain α) (k : ℕ) (s : Array Int × Bool × Bool × Bool × Bool) : Prop :=
  (∀ i ∈ s.1, ∃ n : ℕ, n < k ∧ i = n ∧ R1Reaches context.spatial_criterion area (Rs.idx operations i))
    ∧ (∀ n : ℕ, n < k → n < operations.size → R1Allowed r context (Rs.idx operations n) → R1Reaches context.spatial_criterion area (Rs.idx operations n) → (n : Int) ∈ s.1)
    ∧ (s.2.1 = true → ∀ i ∈ s.1, (Rs.idx operations i).has_ballpark_transformation = true)

private theorem r1skip {r : Unit → Gen.crs.ignf_definition.Cycle α} {operations : Array (CoordinateOperation α)} {context : CoordinateOperationContext α}
    {area : ObjectDomain α} {k : ℕ} {s s' : Array Int × Bool × Bool × Bool × Bool} (h : R1Inv r operations context area k s) (e : s'.1 = s.1) (b : s'.2.1 = s.2.1)
    (no : R1Allowed r context (Rs.idx operations k) → ¬ R1Reaches context.spatial_criterion area (Rs.idx operations k)) :
    R1Inv r operations context area (k + 1) s' := by
  refine ⟨fun i hi => ?_, fun n hn hs a re => ?_, fun t i hi => ?_⟩
  · rw [e] at hi
    obtain ⟨n, hn, p⟩ := h.1 i hi
    exact ⟨n, by omega, p⟩
  · rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact h.2.1 n hn hs a re
    · exact absurd re (no a)
  · rw [e] at hi; rw [b] at t; exact h.2.2 t i hi

private theorem r1push {r : Unit → Gen.crs.ignf_definition.Cycle α} {operations : Array (CoordinateOperation α)} {context : CoordinateOperationContext α}
    {area : ObjectDomain α} {k : ℕ} {s s' : Array Int × Bool × Bool × Bool × Bool} (h : R1Inv r operations context area k s) (e : s'.1 = s.1.push k)
    (b : s'.2.1 = (s.2.1 && (Rs.idx operations k).has_ballpark_transformation)) (yes : R1Reaches context.spatial_criterion area (Rs.idx operations k)) :
    R1Inv r operations context area (k + 1) s' := by
  refine ⟨fun i hi => ?_, fun n hn hs a re => ?_, fun t i hi => ?_⟩
  · rw [e] at hi
    rcases Array.mem_push.mp hi with hi | rfl
    · obtain ⟨n, hn, p⟩ := h.1 i hi
      exact ⟨n, by omega, p⟩
    · exact ⟨k, by omega, rfl, yes⟩
  · rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact Array.mem_push.mpr (Or.inl (h.2.1 n hn hs a re))
    · exact Array.mem_push.mpr (Or.inr rfl)
  · rw [e] at hi; rw [b, Bool.and_eq_true] at t
    rcases Array.mem_push.mp hi with hi | rfl
    · exact h.2.2 t.1 i hi
    · exact t.2

private def R1Right (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α)
    (area : ObjectDomain α) (kept : Array Int) : Prop :=
  (∀ n : ℕ, n < operations.size → R1Allowed r context (Rs.idx operations n) → R1Reaches context.spatial_criterion area (Rs.idx operations n) → (n : Int) ∈ kept)
    ∧ ((∀ i ∈ kept, R1Reaches context.spatial_criterion area (Rs.idx operations i))
      ∨ ∀ i ∈ kept, R1Reaches context.spatial_criterion area (Rs.idx operations i) → (Rs.idx operations i).has_ballpark_transformation = true)

private theorem r1once (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α)
    (extents : SortExtents α) (area : ObjectDomain α) (ha : extents.area = some area) (ht : ∀ a, context.area_of_interest = some a → a.description = none) :
    R1Right r operations context area (filtered_indices.once r operations context extents).1 := by
  unfold filtered_indices.once
  dsimp only
  refine r1via _ _ (fun s : Array Int × Bool => R1Right r operations context area s.1) (fun described : Option String => described = none) ?_ (fun described hd => ?_)
  · refine LotC.array_inv _ _ _ (fun _ s => s = none) (fun s => s = none) rfl (fun _ h => h) ?_
    rintro i hi s rfl
    refine Or.inr ⟨none, ?_, rfl⟩
    cases h : context.area_of_interest with
    | none => dsimp only; split <;> rfl
    | some a =>
      dsimp only
      cases operation_extent operations[i] with
      | none => rfl
      | some e => dsimp only; rw [ite_eq_right (by rw [ht a h]; simp)]; rfl
  subst hd
  refine r1via _ _ (fun s : Array Int × Bool => R1Right r operations context area s.1) (R1Inv r operations context area operations.size) ?_ ?_
  · refine LotC.array_inv _ _ _ (R1Inv r operations context area) _ ?_ (fun s h => by simpa using h) ?_
    · exact ⟨fun i hi => absurd hi (Array.not_mem_empty i), fun n hn => absurd hn (by omega), fun _ i hi => absurd hi (Array.not_mem_empty i)⟩
    · intro k hk s hs
      have hk' : k < operations.size := by simpa using hk
      have here : Rs.idx operations (k : Int) = operations[k] := by simp [Rs.idx, Array.getD, hk']
      refine Or.inr ?_
      rw [Array.getElem_mapIdx]
      dsimp only
      rw [← here]
      generalize ho : Rs.idx operations (k : Int) = o
      rw [ha]
      by_cases a : (r ()).part1.iso19111_factory_accuracy_allowed o context.desired_accuracy = true
      swap
      · rw [ite_eq_left a]; exact ⟨_, rfl, r1skip hs rfl rfl (fun h => absurd (ho ▸ h.1) a)⟩
      rw [ite_eq_right (by simpa using a)]
      by_cases b : context.ballpark = .Forbid ∧ o.has_ballpark_transformation = true
      · rw [ite_eq_left b]; exact ⟨_, rfl, r1skip hs rfl rfl (fun h => absurd b (ho ▸ h.2))⟩
      rw [ite_eq_right b]
      dsimp only
      cases he : operation_extent o with
      | none => exact ⟨_, rfl, r1skip hs rfl rfl (fun _ ⟨e, h, _⟩ => by rw [ho, he] at h; cases h)⟩
      | some e =>
        dsimp only
        cases hc : context.spatial_criterion with
        | StrictContainment =>
          by_cases c : extent_contains e area = true
          · have yes : R1Reaches context.spatial_criterion area (Rs.idx operations k) := ⟨e, by rw [ho]; exact he, by rw [hc]; exact c⟩
            simp only [c, not_true_eq_false, ite_false, true_and]
            split <;> exact ⟨_, rfl, r1push hs rfl (by rw [ho]) yes⟩
          · have no : R1Allowed r context (Rs.idx operations k) → ¬ R1Reaches context.spatial_criterion area (Rs.idx operations k) := by
              rintro _ ⟨e', h, m⟩
              rw [ho, he] at h; cases h
              rw [hc] at m; exact c m
            simp only [c, not_false_eq_true, ite_true, false_and, ite_false]
            exact ⟨_, rfl, r1skip hs rfl rfl no⟩
        | PartialIntersection =>
          by_cases c : extent_intersects e area = true
          · have yes : R1Reaches context.spatial_criterion area (Rs.idx operations k) := ⟨e, by rw [ho]; exact he, by rw [hc]; exact c⟩
            simp only [c, not_true_eq_false, ite_false]
            split <;> exact ⟨_, rfl, r1push hs rfl (by rw [ho]) yes⟩
          · have no : R1Allowed r context (Rs.idx operations k) → ¬ R1Reaches context.spatial_criterion area (Rs.idx operations k) := by
              rintro _ ⟨e', h, m⟩
              rw [ho, he] at h; cases h
              rw [hc] at m; exact c m
            simp only [c, not_false_eq_true, ite_true]
            split <;> exact ⟨_, rfl, r1skip hs rfl rfl no⟩
  · intro s hs
    split
    · rename_i fall
      refine ⟨fun n hn a re => Array.mem_append.mpr (Or.inl (hs.2.1 n hn hn a re)), Or.inr fun i hi re => ?_⟩
      have inside : i ∈ s.1 := by
        rcases Array.mem_append.mp hi with hi | hi
        · exact hi
        · obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hi
          obtain ⟨hx, hb⟩ := Array.mem_filter.mp hx
          obtain ⟨hx, hacc⟩ := Array.mem_filter.mp hx
          obtain ⟨n, hn, rfl⟩ := Array.mem_mapIdx.mp hx
          have at' : Rs.idx operations (n : Int) = operations[n] := by simp [Rs.idx, Array.getD, hn]
          refine hs.2.1 n hn hn ⟨by rw [at']; exact hacc, ?_⟩ re
          rw [at']
          rintro ⟨f, g⟩
          simp [f, g] at hb
      rcases fall with ⟨e, _⟩ | ⟨e, _⟩
      · rw [Array.isEmpty_iff] at e
        rw [e] at inside; exact absurd inside (Array.not_mem_empty i)
      · exact hs.2.2 e i inside
    · refine ⟨fun n hn a re => hs.2.1 n hn hn a re, Or.inl fun i hi => ?_⟩
      obtain ⟨n, _, _, re⟩ := hs.1 i hi
      exact re

/-- When the operations are sorted for an area, no operation that covers it is lost: each one that the accuracy and the ballpark choice allow stays.
And one that does not cover it is only shown for want of better: either every operation kept covers the area, or those that do are all
ballpark ones. To cover is to contain the area, or to meet it when the context asks no more. The area of interest has no name here. -/
theorem r1_filtered_indices_area (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α) (extents : SortExtents α)
    (area : ObjectDomain α) (ha : extents.area = some area) (ht : ∀ a, context.area_of_interest = some a → a.description = none) :
    let kept := (filtered_indices operations context extents).1
    (∀ n : ℕ, n < operations.size → R1Allowed (Gen.crs.ignf_definition.deep Rs.loopFuel) context (Rs.idx operations n)
        → R1Reaches context.spatial_criterion area (Rs.idx operations n) → (n : Int) ∈ kept)
      ∧ ((∀ i ∈ kept, R1Reaches context.spatial_criterion area (Rs.idx operations i))
        ∨ ∀ i ∈ kept, R1Reaches context.spatial_criterion area (Rs.idx operations i) → (Rs.idx operations i).has_ballpark_transformation = true) :=
  r1once (Gen.crs.ignf_definition.deep Rs.loopFuel) operations context extents area ha ht

end ProjModel.R1Filter
