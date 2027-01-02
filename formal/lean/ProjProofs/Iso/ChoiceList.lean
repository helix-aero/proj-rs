import ProjProofs.Iso.Alternatives
import ProjModel.Gen.iso19111.select.s08

/-! # The choice stays in the list: a new list of alternatives, and the single candidate of an engineering pair -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

/-- On a list whose grids of boxes are not built yet, the index `suggest` gives is inside the list, its candidate covers
the point, was not excluded, and is instantiable when that is asked. -/
theorem suggest_in_list (self : Alternatives ℝ) (h1 : self.forward_index = none) (h2 : self.inverse_index = none)
    (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability) (way : Gen.proj.Direction) (i : ℤ)
    (h : self.suggest point ex inst way = some i) :
    0 ≤ i ∧ i < self.items.size ∧
      Alternatives.covers (boxOf way (Rs.idx self.items i)).1 (boxOf way (Rs.idx self.items i)).2 point (self.axes way) = true ∧
      ex.contains (some i) = false ∧ (inst = .InstantiableOnly → (Rs.idx self.items i).instantiable = true) := by
  rw [suggest_eq_scan self h1 h2] at h
  obtain ⟨a, b, c, d⟩ := pick_spec _ _ _ _ _ _ _ h
  have := (Gen.iso19111.alternatives_index.mem_rangeI _ _ _).mp (Array.mem_toList_iff.mpr a)
  exact ⟨this.1, this.2, b, c, d⟩

theorem bounds_beq_iff (a b : Bounds ℝ) : Bounds.beq a b = true ↔ a = b := by
  have e : ∀ x y : ℝ, Num.eq x y ↔ x = y := fun _ _ => Iff.rfl
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp [Bounds.beq, e, and_assoc]

/-- Two lists compared as equal have, place by place, the same name, boxes, accuracy and PROJ string. -/
theorem is_equivalent_to_spec (a b : Alternatives ℝ) (h : a.is_equivalent_to b = true) :
    a.items.size = b.items.size ∧ ∀ k, (ha : k < a.items.size) → (hb : k < b.items.size) →
      a.items[k].name = b.items[k].name ∧ a.items[k].bounds = b.items[k].bounds ∧
      a.items[k].target_bounds = b.items[k].target_bounds ∧ a.items[k].accuracy = b.items[k].accuracy ∧
      a.items[k].definition = b.items[k].definition := by
  have e : ∀ x y : ℝ, Num.eq x y ↔ x = y := fun _ _ => Iff.rfl
  unfold Alternatives.is_equivalent_to at h
  rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at h
  obtain ⟨hs, h⟩ := h
  refine ⟨by simpa using hs, fun k ha hb => ?_⟩
  have := h k (by simp; omega)
  rw [Array.getElem_zip] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, bounds_beq_iff, e] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

end ProjModel.Gen.iso19111.alternatives

namespace ProjModel.Gen.iso19111.select

open LotC

/-- For a pair with an engineering CRS at most one candidate is kept, it is one of the ranked ones, and there is one
when the ranked list is not empty. -/
theorem first_instantiable_spec (ranked : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ))
    (policy : Gen.iso19111.alternatives.BestPolicy) (db : Gen.iso19111.factory.DatabaseContext ℝ) :
    (first_instantiable ranked policy db).size ≤ 1 ∧ (∀ p ∈ first_instantiable ranked policy db, p ∈ ranked) ∧
      (ranked ≠ #[] → first_instantiable ranked policy db ≠ #[]) := by
  unfold first_instantiable
  dsimp only
  simp only [id_run, id_pure, id_bind]
  generalize hk : Option.join _ = kept
  have bound : ∀ x, kept = some x → x.toNat < ranked.size ∨ x = 0 := by
    intro x hx
    rw [← hk] at hx
    split at hx
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp (by simpa using hx)
      obtain ⟨h, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hn
      exact Or.inl (by simpa using h)
    · cases hx
  have start : (kept.getD 0).toNat < ranked.size ∨ (kept.getD 0).toNat = 0 := by
    cases hx : kept with
    | none => exact Or.inr rfl
    | some x =>
      rcases bound x hx with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simp [h])
  generalize kept.getD 0 = k at start ⊢
  have e : (Rs.slice (Rs.slice ranked 0 0 ++ Rs.slice ranked k (Int.ofNat ranked.size)) 0 1).toList
      = (ranked.toList.drop k.toNat).take 1 := by
    simp [Rs.slice, Array.toList_extract, List.extract_eq_drop_take]
    all_goals omega
  refine ⟨?_, fun p hp => ?_, fun ne c => ?_⟩
  · rw [← Array.length_toList, e, List.length_take]
    exact Nat.min_le_left _ _
  · rw [← Array.mem_toList_iff, e] at hp
    exact Array.mem_toList_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  · have s : 0 < ranked.size := Array.size_pos_iff.mpr ne
    have lt : k.toNat < ranked.size := by rcases start with h | h <;> omega
    have := congrArg Array.toList c
    rw [e] at this
    have := congrArg List.length this
    simp at this
    omega

end ProjModel.Gen.iso19111.select
