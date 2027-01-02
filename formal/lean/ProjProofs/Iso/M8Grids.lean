import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.identify.s09
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.select.s08

/-! # Grids of an operation, one more candidate, the better of two routes -/

namespace ProjModel.M8Grids

open ProjModel Gen.iso19111 Gen.iso19111.model

theorem list_ok {β σ ε : Type} (P : σ → Prop) (f : β → σ → Except ε (ForInStep σ)) :
    ∀ (l : List β) (s r : σ), P s → (∀ x ∈ l, ∀ s t, P s → f x s = .ok t → ∃ s', t = .yield s' ∧ P s') →
      forIn l s f = .ok r → P r
  | [], s, r, h, _, e => by cases e; exact h
  | x :: l, s, r, h, k, e => by
    rw [List.forIn_cons] at e
    cases q : f x s with
    | error _ => rw [q] at e; cases e
    | ok t =>
      rw [q] at e
      obtain ⟨s', rfl, h'⟩ := k x (List.mem_cons_self ..) s t h q
      exact list_ok P f l s' r h' (fun y hy => k y (List.mem_cons_of_mem _ hy)) e

theorem bind_ok {β σ ε : Type} (x : Except ε σ) (k : σ → Except ε β) (r : β) (h : (x >>= k) = .ok r) :
    ∃ s, x = .ok s ∧ k s = .ok r := by
  cases x with
  | error _ => cases h
  | ok s => exact ⟨s, rfl, h⟩

variable {α : Type} [Num α]

/-- The grids found so far: their names were asked for, and no name comes twice. -/
def Fine (names : Array String) (l : Array factory.GridDescription) : Prop :=
  (∀ g ∈ l, g.short_name ∈ names) ∧ l.toList.Pairwise fun a b => a.short_name ≠ b.short_name

/-- `grid_descriptions`: each grid described was asked for, and none is described twice. -/
theorem m8_grid_descriptions (db : factory.DatabaseContext α) (names : Array String) (k : factory.GridAvailabilityUse) (e : String)
    (l : Array factory.GridDescription) (h : select.grid_descriptions db names k e = .ok l) :
    (∀ g ∈ l, g.short_name ∈ names) ∧ l.toList.Pairwise fun a b => a.short_name ≠ b.short_name := by
  unfold select.grid_descriptions at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨m, q, h⟩ := bind_ok _ _ _ h
  · have fine : Fine names m := by
      refine list_ok (Fine names) _ names.toList #[] m ⟨by simp, by simp⟩ ?_ q
      intro n hn s t hs ht
      cases w : factory.DatabaseContext.grid_lookup db n k with
      | error _ => rw [w] at ht; cases ht
      | ok v =>
        rw [w] at ht
        change (if _ then _ else _) = _ at ht
        split at ht
        · rename_i c
          cases ht
          refine ⟨_, rfl, ?_, ?_⟩
          · intro g hg
            rcases Array.mem_push.mp hg with hg | rfl
            · exact hs.1 g hg
            · simpa using hn
          · rw [Array.toList_push, List.pairwise_append]
            refine ⟨hs.2, by simp, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb
            subst hb
            intro eq
            apply c
            rw [Array.any_eq_true']
            exact ⟨a, by simpa using ha, by simpa using eq⟩
        · cases ht; exact ⟨_, rfl, hs⟩
    cases h
    unfold Rs.sortBy
    have p := List.mergeSort_perm m.toList fun x y => Rs.cmpS x.short_name y.short_name != .gt
    refine ⟨fun g hg => fine.1 g ?_, ?_⟩
    · have := p.mem_iff.mp (by simpa using hg)
      simpa using this
    · exact (p.pairwise_iff (fun {a b} h => Ne.symm h)).mpr fine.2

/-- `add_projected_candidate`: the candidate goes last with the confidence returned, after the earlier answers or alone. -/
theorem m8_add_projected_candidate (s : ProjectedCRS α) (db : factory.DatabaseContext α) (l : Array (ProjectedCRS α × ℤ))
    (c : ProjectedCRS α) (f : identify.CandidateFlags) :
    ∃ m, (m = l ∨ m = #[]) ∧ (identify.add_projected_candidate s db l c f).2 = m.push (c, (identify.add_projected_candidate s db l c f).1) := by
  unfold identify.add_projected_candidate
  simp only []
  split
  · split
    · split <;> exact ⟨_, Or.inr rfl, rfl⟩
    · split <;> exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩

/-- `two_steps`: either the answers and the best mark given come back unchanged, or the new mark improves on it. -/
theorem m8_two_steps (a b : Array (CoordinateOperation α)) (x : factory.CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (m : α × ℤ) :
    compound.two_steps a b x l m = (l, m)
      ∨ compound.improves (compound.two_steps a b x l m).2.1 (compound.two_steps a b x l m).2.2 m = true := by
  unfold compound.two_steps
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold compound.two_steps.once
  simp only [Id.run, bind, pure]
  generalize (forIn (m := Id) (Rs.rangeI 0 (1 + 1)) _ _ : Array (CoordinateOperation α) × α × ℤ) = z
  split
  · rename_i h; exact Or.inr h
  · exact Or.inl rfl

end ProjModel.M8Grids
