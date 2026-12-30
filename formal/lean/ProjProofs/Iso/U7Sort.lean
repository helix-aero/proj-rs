import ProjProofs.Iso.RcSortLoop

/-! # `iso19111::select`: the candidates taken from their places in the order of `std::sort` -/

namespace ProjModel.Gen.iso19111.select

open ProjModel

/-- When the order names every candidate once, taking each one from its place gives the candidates in this order: the rest of the model, which copies them, does the same. -/
theorem u7_sort_written_order {α : Type} [Num α] (c : Array (model.CoordinateOperation α × Characteristics α))
    (h : (introsort.sorted_indices (α := α) (Int.ofNat c.size) fun l r => precedes (Rs.idx c l).2 (Rs.idx c r).2).toList.Perm
      (Rs.rangeI 0 (Int.ofNat c.size)).toList) : sort_written c = sort c := by
  unfold sort_written sort
  generalize introsort.sorted_indices (α := α) (Int.ofNat c.size) (fun l r => precedes (Rs.idx c l).2 (Rs.idx c r).2) = order at h
  have inside : ∀ i ∈ order.toList, 0 ≤ i ∧ i.toNat < c.size := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 (h.mem_iff.1 hi))
    have := Array.mem_range.1 hk
    simp only [Int.ofNat_eq_natCast] at this ⊢
    omega
  have once : order.toList.Nodup := by
    rw [h.nodup_iff]
    simp only [Rs.rangeI, Array.toList_map, Array.toList_range]
    exact List.Nodup.map (fun a b e => by simpa using e) List.nodup_range
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  generalize order.toList = l at inside once
  have key : ∀ (l : List ℤ) (taken : Array Bool) (out : Array (model.CoordinateOperation α × Characteristics α)),
      (∀ i ∈ l, 0 ≤ i ∧ i.toNat < c.size) → l.Nodup → taken.size = c.size → (∀ i ∈ l, Rs.idx taken i = false) →
      (Id.run (forIn l (taken, out) fun index s =>
        if ¬ Rs.idx s.1 index = true then (pure (ForInStep.yield (Rs.setIdx s.1 index true, s.2.push (Rs.idx c index))) : Id _)
        else pure (ForInStep.yield (s.1, s.2)))).2 =
      Id.run (forIn l out fun index s => (pure (ForInStep.yield (s.push (Rs.idx c index))) : Id _)) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i l ih =>
      intro taken out h1 h2 h3 h4
      rw [List.forIn_cons, List.forIn_cons]
      have free : ¬ Rs.idx taken i = true := by rw [h4 i List.mem_cons_self]; exact Bool.false_ne_true
      rw [ite_eq_left free]
      refine ih _ _ (fun j hj => h1 j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 h2).2 (by simp [h3]) ?_
      intro j hj
      have b := h1 j (List.mem_cons_of_mem _ hj)
      have a := h1 i List.mem_cons_self
      rw [LotC.idx_setIdx _ _ _ _ a.1 b.1 (by rw [h3]; exact a.2)]
      have ne : ¬ j = i := fun e => (List.nodup_cons.1 h2).1 (e ▸ hj)
      first | rw [ite_eq_right ne] | rw [ite_eq_right (fun e => ne e.symm)]
      exact h4 j (List.mem_cons_of_mem _ hj)
  have := key l (Array.replicate (Int.toNat (Int.ofNat c.size)) false) #[] inside once (by simp) (by
    intro i hi
    have b := inside i hi
    rw [LotC.idx_eq _ _ (by simpa using b.2)]
    simp)
  exact this

/-- On less than a million candidates whose names are each of one side of the pairs of `ntf_preference`: the function gives the order of the rest of the model, with
the same candidates, each as many times. -/
theorem u7_sort_written (c : Array (model.CoordinateOperation ℝ × Characteristics ℝ)) (small : c.size < 1000000)
    (names : ∀ x ∈ c.toList, OneOfPair x.2.name) : sort_written c = sort c ∧ (sort_written c).toList.Perm c.toList := by
  have e := u7_sort_written_order c
    (introsort.sorted_indices_perm _ _ (sort_less_asymm c names) (by simp) (by simpa using by exact_mod_cast small)).1
  exact ⟨e, e ▸ (sort_keeps_all c small names).1⟩

end ProjModel.Gen.iso19111.select
