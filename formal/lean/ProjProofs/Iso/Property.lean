import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.property.s02
import ProjModel.Gen.iso19111.search_cache.s02

/-! # `iso19111::property` and `iso19111::search_cache`: what is stored is what is read

The cache is behind a `Mutex`: its writes are not in the model, only its reads have theorems. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.property

open LotC

theorem find_push (a : Array (String × PropertyValue)) (key k : String) (v : PropertyValue) (h : ∀ i : ℤ, 0 ≤ i → i < a.size → (Rs.idx a i).1 ≠ key) :
    (a.push (key, v)).find? (fun e => decide (e.1 = k)) = if key = k then some (key, v) else a.find? (fun e => decide (e.1 = k)) := by
  rw [Array.find?_push]
  by_cases c : key = k
  · have : a.find? (fun e => decide (e.1 = k)) = none := by
      rw [Array.find?_eq_none]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
      have := h i (by omega) (by omega)
      rw [idx_eq _ _ (by simpa using hi)] at this
      simpa [← c] using this
    simp [c, this]
  · simp [c]

theorem find_set (a : Array (String × PropertyValue)) (key k : String) (v : PropertyValue) (i : ℤ) (i0 : 0 ≤ i) (i1 : i < a.size)
    (h : ∀ j : ℤ, 0 ≤ j → j < i → (Rs.idx a j).1 ≠ key) (e : (Rs.idx a i).1 = key) :
    (Rs.setIdx a i ((Rs.idx a i).1, v)).find? (fun e => decide (e.1 = k)) = if key = k then some (key, v) else a.find? (fun e => decide (e.1 = k)) := by
  have n : i.toNat < a.toList.length := by simp; omega
  rw [e, ← Array.find?_toList, ← Array.find?_toList]
  unfold Rs.setIdx
  rw [Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop, if_pos n]
  conv_rhs => rw [← List.take_append_drop i.toNat a.toList, List.drop_eq_getElem_cons n]
  have f : (a.toList[i.toNat]).1 = key := by rw [← e, idx_eq _ _ (by omega)]; simp
  rw [List.find?_append, List.find?_append, List.find?_cons, List.find?_cons, f]
  by_cases c : key = k
  · have : (a.toList.take i.toNat).find? (fun e => decide (e.1 = k)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      have := h j (by omega) (by omega)
      rw [idx_eq _ _ (by simp at hj; simp; omega)] at this
      simpa [← c] using this
    simp [c, this]
  · simp [c]

/-- `set` then `get`: the new value under its key, the old ones under the others, whether the key was there or not. -/
theorem PropertyMap.get_set (m : PropertyMap) (key k : String) (v : PropertyValue) :
    PropertyMap.get (α := ℝ) (PropertyMap.set (α := ℝ) m key v).1 k = if key = k then some v else PropertyMap.get (α := ℝ) m k := by
  unfold PropertyMap.set
  simp only [id_bind]
  generalize hr : Id.run (forIn (Rs.rangeI 0 (Int.ofNat m.entries.size)) _ _) = r
  have key : (∃ q, r.1 = some q ∧ PropertyMap.get (α := ℝ) q.1 k = if key = k then some v else PropertyMap.get (α := ℝ) m k) ∨
      (r = (none, m) ∧ ∀ j : ℤ, 0 ≤ j → j < m.entries.size → (Rs.idx m.entries j).1 ≠ key) := by
    rw [← hr]
    refine range_inv 0 (Int.ofNat m.entries.size) (by simp) _ _
      (fun i r => r = (none, m) ∧ ∀ j : ℤ, 0 ≤ j → j < i → (Rs.idx m.entries j).1 ≠ key)
      (fun r : Option (PropertyMap × PropertyMap) × PropertyMap => (∃ q, r.1 = some q ∧ PropertyMap.get (α := ℝ) q.1 k = if key = k then some v else PropertyMap.get (α := ℝ) m k) ∨
        (r = (none, m) ∧ ∀ j : ℤ, 0 ≤ j → j < m.entries.size → (Rs.idx m.entries j).1 ≠ key)) ⟨rfl, fun j a b => by omega⟩ (fun s h => Or.inr h) ?_
    rintro i _ i0 i1 ⟨rfl, h⟩
    by_cases c : (Rs.idx m.entries i).1 = key
    · refine Or.inl ⟨_, by simp only [c, if_true]; rfl, Or.inl ⟨_, rfl, ?_⟩⟩
      have := find_set m.entries key k v i i0 i1 h c
      rw [c] at this
      simp only [PropertyMap.get, this]
      split_ifs <;> rfl
    · refine Or.inr ⟨_, by simp only [c, if_false]; rfl, rfl, fun j a b => ?_⟩
      by_cases d : j = i
      · rw [d]; exact c
      · exact h j a (by omega)
  rcases key with ⟨q, q1, q2⟩ | ⟨rfl, h⟩
  · rw [q1]; exact q2
  · simp only [id_run, id_pure, PropertyMap.get, find_push _ _ _ _ h]
    split_ifs <;> rfl

/-- An empty map changes nothing. -/
theorem set_identified_properties_empty (i : Gen.iso19111.model.Identified ℝ) : set_identified_properties i (PropertyMap.new (α := ℝ)) = .ok i := by
  rfl

end ProjModel.Gen.iso19111.property

namespace ProjModel.Gen.iso19111.search_cache

/-- Out of a search the cache gives nothing, whatever it holds. -/
theorem SearchCache.inactive (c : SearchCache ℝ) (h : c.searching ≤ 0) (key : String × String) (sql : String) (params : Array String) :
    c.crs key = none ∧ c.rows sql params = none ∧ c.ticket = ⟨none⟩ := by
  have a : c.active = false := by simp [SearchCache.active, OFF, h]
  refine ⟨?_, ?_, ?_⟩
  · simp [SearchCache.crs, a]
  · simp [SearchCache.rows, a]
  · simp [SearchCache.ticket, a]

/-- A CRS that the cache gives was stored under the key asked for. -/
theorem SearchCache.crs_key (c : SearchCache ℝ) (key : String × String) (crs : Gen.iso19111.model.Crs ℝ) (h : c.crs key = some crs) :
    (key, crs) ∈ c.state.crs := by
  unfold SearchCache.crs at h
  simp only [LotC.id_run, LotC.id_pure, LotC.id_bind, ite_self] at h
  split_ifs at h
  obtain ⟨⟨k, x⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  have e := Array.find?_some h1
  have m := Array.mem_of_find?_eq_some h1
  simp only [decide_eq_true_eq] at e
  subst e
  exact m

end ProjModel.Gen.iso19111.search_cache
