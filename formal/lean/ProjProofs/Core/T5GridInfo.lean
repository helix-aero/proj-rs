import ProjProofs.Reals
import ProjModel.Gen.grid_info.s01

/-! # The records of the grids looked up: most recently used last, 138 pruned to 128, tickets -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.T5GridInfo

open ProjModel.Gen.grid_info

variable {α : Type} [Num α]

private theorem t5_insert_eq (es : Array (GridKey × Gen.iso19111.factory.GridLookup)) (n : ℤ) (t : LookupTicket) (k : GridKey)
    (l : Gen.iso19111.factory.GridLookup) :
    GridInfoCache.insert (α := α) ⟨es, n⟩ t k l =
      if records_untouched (α := α) = true ∨ n ≠ t.f0 then ⟨es, n⟩ else
        match (es.findIdx? (fun e => decide (e.1 = k))).map Int.ofNat with
        | some a => ⟨(es.eraseIdxIfInBounds a.toNat).push (k, l), n⟩
        | none => if Int.ofNat (es.push (k, l)).size > 138 then
            ⟨Rs.slice (es.push (k, l)) (Int.ofNat (es.push (k, l)).size - 128) (Int.ofNat (es.push (k, l)).size), n⟩
          else ⟨es.push (k, l), n⟩ := by
  unfold GridInfoCache.insert
  split
  · rename_i h
    exact (ite_eq_left (c := records_untouched (α := α) = true ∨ n ≠ t.f0) h).trans rfl
  · rename_i h
    refine (ite_eq_right (c := records_untouched (α := α) = true ∨ n ≠ t.f0) h).trans ?_
    split
    · rename_i a h
      have h' : (es.findIdx? (fun e => decide (e.1 = k))).map Int.ofNat = some a := h
      rw [h']; rfl
    · rename_i x h
      have h' : (es.findIdx? (fun e => decide (e.1 = k))).map Int.ofNat = none := by
        cases q : (es.findIdx? (fun e => decide (e.1 = k))).map Int.ofNat with
        | none => rfl
        | some a => exact absurd q (h a)
      rw [h']
      dsimp only
      split
      · rename_i h
        exact ((ite_eq_left (c := Int.ofNat (es.push (k, l)).size > 138) h).trans rfl).symm
      · rename_i h
        exact ((ite_eq_right (c := Int.ofNat (es.push (k, l)).size > 138) h).trans rfl).symm

/-- The records after an insert. With a ticket taken before another invalidation, nothing changes. With a good one: a key already there
loses its old record and gets the new one at the end, the most recent place; a new key goes at the end, and when 138 records were
there already the oldest are dropped so that 128 are left. -/
theorem t5_insert (c : GridInfoCache) (ticket : LookupTicket) (key : GridKey) (lookup : Gen.iso19111.factory.GridLookup) :
    (ticket.f0 ≠ c.invalidations → c.insert (α := α) ticket key lookup = c) ∧
    (ticket.f0 = c.invalidations →
      (c.insert (α := α) ticket key lookup).invalidations = c.invalidations ∧
      ((∃ e ∈ c.entries.toList, e.1 = key) → (c.insert (α := α) ticket key lookup).entries.toList =
        c.entries.toList.eraseP (fun e => decide (e.1 = key)) ++ [(key, lookup)]) ∧
      ((∀ e ∈ c.entries.toList, e.1 ≠ key) → (c.insert (α := α) ticket key lookup).entries.toList =
        if c.entries.size ≤ 137 then c.entries.toList ++ [(key, lookup)]
        else (c.entries.toList ++ [(key, lookup)]).drop (c.entries.size - 127))) := by
  obtain ⟨es, n⟩ := c
  have u : ¬ records_untouched (α := α) = true := by
    have : records_untouched (α := α) = false := rfl
    simp [this]
  rw [t5_insert_eq]
  constructor
  · intro h
    exact ite_eq_left (Or.inr (Ne.symm h))
  · intro h
    simp only at h
    rw [ite_eq_right (by rintro (x | x); exacts [u x, x h.symm])]
    have ep := List.eraseP_eq_eraseIdx (xs := es.toList) (p := fun e => decide (e.1 = key))
    have hf : es.findIdx? (fun e => decide (e.1 = key)) = es.toList.findIdx? (fun e => decide (e.1 = key)) := by cases es; simp
    rw [hf]
    cases hi : es.toList.findIdx? (fun e => decide (e.1 = key)) with
    | some i =>
      refine ⟨rfl, fun _ => ?_, fun no => ?_⟩
      · rw [ep, hi]
        have : i < es.size := by
          have := (List.findIdx?_eq_some_iff_getElem.1 hi).1; simpa using this
        simp [Array.eraseIdxIfInBounds, this]
      · obtain ⟨hl, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
        exact absurd (of_decide_eq_true hp) (no _ (List.getElem_mem hl))
    | none =>
      have hno := List.findIdx?_eq_none_iff.1 hi
      refine ⟨?_, fun ⟨e, he, hk⟩ => ?_, fun _ => ?_⟩
      · dsimp only [Option.map_none]
        split <;> rfl
      · have := hno e he; simp [hk] at this
      · dsimp only [Option.map_none]
        by_cases hs : es.size ≤ 137
        · rw [ite_eq_right (by simp; omega), ite_eq_left hs]
          simp
        · rw [ite_eq_left (by simp; omega), ite_eq_right hs]
          have a : (Int.ofNat (es.push (key, lookup)).size - 128).toNat = es.size - 127 := by simp; omega
          unfold Rs.slice
          rw [a]
          simp

/-- What inserting keeps, for ever: no key twice and 138 records at most. And with a good ticket the record just put is the one the cache
answers for its key, before and after the pruning. -/
theorem t5_insert_keeps (c : GridInfoCache) (ticket : LookupTicket) (key : GridKey) (lookup : Gen.iso19111.factory.GridLookup)
    (once : (c.entries.toList.map (·.1)).Nodup) (few : c.entries.size ≤ 138) :
    ((c.insert (α := α) ticket key lookup).entries.toList.map (·.1)).Nodup ∧ (c.insert (α := α) ticket key lookup).entries.size ≤ 138 ∧
      (ticket.f0 = c.invalidations → (key, lookup) ∈ (c.insert (α := α) ticket key lookup).entries.toList ∧
        ∀ e ∈ (c.insert (α := α) ticket key lookup).entries.toList, e.1 = key → e = (key, lookup)) := by
  obtain ⟨old, new⟩ := t5_insert (α := α) c ticket key lookup
  by_cases h : ticket.f0 = c.invalidations
  · obtain ⟨_, there, absent⟩ := new h
    rw [← Array.length_toList] at few ⊢
    rw [← Array.length_toList] at absent
    by_cases hk : ∃ e ∈ c.entries.toList, e.1 = key
    · rw [there hk]
      obtain ⟨e, he, ek⟩ := hk
      have hlen : (c.entries.toList.eraseP (fun e => decide (e.1 = key))).length = c.entries.toList.length - 1 :=
        List.length_eraseP_of_mem he (by simp [ek])
      have pos : 0 < c.entries.toList.length := List.length_pos_of_mem he
      have gone : ∀ x ∈ c.entries.toList.eraseP (fun e => decide (e.1 = key)), x.1 ≠ key := by
        generalize c.entries.toList = l at once
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at once
          by_cases ha : a.1 = key
          · rw [List.eraseP_cons_of_pos (by simp [ha])]
            intro x hx e; exact once.1 x hx (e.trans ha.symm)
          · rw [List.eraseP_cons_of_neg (by simp [ha])]
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ha
            · exact ih once.2 x hx
      refine ⟨?_, by simp [hlen]; simp at few pos; omega, fun _ => ⟨by simp, fun x hx xk => ?_⟩⟩
      · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
        refine ⟨once.sublist (List.eraseP_sublist.map _), by simp, ?_⟩
        intro a ha b hb e
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact gone x hx (e.trans (List.mem_singleton.1 hb))
      · rcases List.mem_append.1 hx with hx | hx
        · exact absurd xk (gone x hx)
        · exact List.mem_singleton.1 hx
    · have no : ∀ e ∈ c.entries.toList, e.1 ≠ key := fun e he k => hk ⟨e, he, k⟩
      have nd : ((c.entries.toList ++ [(key, lookup)]).map (·.1)).Nodup := by
        rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
        refine ⟨once, by simp, ?_⟩
        intro a ha b hb e
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact no x hx (e.trans (List.mem_singleton.1 hb))
      have last : ∀ x ∈ c.entries.toList ++ [(key, lookup)], x.1 = key → x = (key, lookup) := by
        intro x hx xk
        rcases List.mem_append.1 hx with hx | hx
        · exact absurd xk (no x hx)
        · exact List.mem_singleton.1 hx
      rw [absent no]
      by_cases hs : c.entries.toList.length ≤ 137
      · rw [ite_eq_left hs]
        exact ⟨nd, by rw [List.length_append]; simp only [List.length_singleton]; omega, fun _ => ⟨by simp, last⟩⟩
      · rw [ite_eq_right hs]
        refine ⟨nd.sublist ((List.drop_sublist _ _).map _), ?_, fun _ => ⟨?_, fun x hx => last x (List.mem_of_mem_drop hx)⟩⟩
        · rw [List.length_drop, List.length_append]; simp only [List.length_singleton]; omega
        · rw [List.drop_append_of_le_length (by omega)]; simp
  · rw [old h]
    exact ⟨once, few, fun k => absurd k h⟩

/-- Invalidating a grid drops all its records and no other, keeps the others in their order, and counts one more (modulo `2^64`). -/
theorem t5_invalidate (c : GridInfoCache) (name : String) :
    (c.invalidate (α := α) name).entries.toList = c.entries.toList.filter (fun e => decide (e.1.name ≠ name)) ∧
      (c.invalidate (α := α) name).invalidations = (c.invalidations + 1) % 2 ^ 64 ∧
      (∀ e, e ∈ (c.invalidate (α := α) name).entries.toList ↔ e ∈ c.entries.toList ∧ e.1.name ≠ name) := by
  have h : (c.invalidate (α := α) name).entries.toList = c.entries.toList.filter (fun e => decide (e.1.name ≠ name)) := by
    change (c.entries.filter (fun e => decide (e.1.name ≠ name))).toList = _
    simp
  exact ⟨h, rfl, fun e => by rw [h, List.mem_filter]; simp⟩

/-- A ticket is worth nothing once a grid was invalidated: after 1 to `2^64 - 1` invalidations, of any grids, an insert with a ticket taken before
them changes nothing. -/
theorem t5_old_ticket (c : GridInfoCache) (names : List String) (key : GridKey) (lookup : Gen.iso19111.factory.GridLookup)
    (some_name : names ≠ []) (few : names.length < 2 ^ 64) :
    (names.foldl (fun d name => d.invalidate (α := α) name) c).insert (α := α) (c.ticket (α := α)) key lookup =
      names.foldl (fun d name => d.invalidate (α := α) name) c := by
  have count : ∀ (l : List String) (d : GridInfoCache), l ≠ [] →
      (l.foldl (fun d name => d.invalidate (α := α) name) d).invalidations = (d.invalidations + l.length) % 2 ^ 64 := by
    intro l
    induction l with
    | nil => intro d h; exact absurd rfl h
    | cons a l ih =>
      intro d _
      rw [List.foldl_cons]
      by_cases hl : l = []
      · subst hl; exact (t5_invalidate (α := α) d a).2.1
      · rw [ih _ hl, (t5_invalidate (α := α) d a).2.1, List.length_cons]
        push_cast
        omega
  refine (t5_insert (α := α) _ _ key lookup).1 ?_
  rw [count names c some_name]
  change c.invalidations ≠ _
  have : 0 < names.length := List.length_pos_iff.2 some_name
  omega

end ProjModel.T5GridInfo
