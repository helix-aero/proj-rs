import ProjProofs.Iso.AlternativesIndex
import ProjModel.Gen.iso19111.alternatives.s03

/-! # `iso19111::alternatives`: the choice of the operation for a point

The choice through the grid is the one of the whole list, which `pj_get_suggested_operation` of PROJ 9.9.1 scans. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

/-- The box and its degree order that `pick` tests for the item `item`. -/
noncomputable def boxOf (way : Gen.proj.Direction) (item : Item ℝ) : Bounds ℝ × DegreeOrder :=
  match way with
  | .Forward => (item.bounds, ⟨item.lon_lat_degree, item.lat_lon_degree⟩)
  | .Inverse => (item.target_bounds, ⟨item.target_lon_lat_degree, item.target_lat_lon_degree⟩)

theorem forIn_filter {σ : Type} (l : Array ℤ) (init : σ) (f : ℤ → σ → Id (ForInStep σ)) (p : ℤ → Bool) (h : ∀ i s, p i = false → f i s = ForInStep.yield s) :
    Id.run (forIn l init f) = Id.run (forIn (l.filter p) init f) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList, Array.toList_filter]
  generalize l.toList = l
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    by_cases c : p a = true
    · rw [List.filter_cons_of_pos c, List.forIn_cons, List.forIn_cons]
      cases e : f a init with
      | done t => rfl
      | yield t => exact ih t
    · rw [List.filter_cons_of_neg c, List.forIn_cons, h a init (by simpa using c)]
      exact ih init

/-- Candidates that do not cover the point do not count: `pick` gives the same choice without them. -/
theorem pick_filter (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) : self.pick l point ex inst way = self.pick (l.filter fun i =>
      Alternatives.covers (boxOf way (Rs.idx self.items i)).1 (boxOf way (Rs.idx self.items i)).2 point (self.axes way)) point ex inst way := by
  unfold Alternatives.pick
  simp only [id_bind]
  refine congrArg (fun r => Id.run (pure (Prod.fst r))) (forIn_filter _ _ _ _ ?_)
  rintro i ⟨a, b⟩ h
  by_cases c : ex.contains (some i) = true
  · rw [if_pos c]; rfl
  · rw [if_neg c, if_pos]
    · rfl
    · cases way <;> simpa [boxOf] using h

/-- What `pick` gives is one of the candidates, covers the point, was not excluded, and can be built when that is asked. -/
theorem pick_spec (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) (i : ℤ) (h : self.pick l point ex inst way = some i) :
    i ∈ l ∧ Alternatives.covers (boxOf way (Rs.idx self.items i)).1 (boxOf way (Rs.idx self.items i)).2 point (self.axes way) = true ∧
      ex.contains (some i) = false ∧ (inst = .InstantiableOnly → (Rs.idx self.items i).instantiable = true) := by
  unfold Alternatives.pick at h
  simp only [id_bind] at h
  generalize hr : Id.run (forIn l _ _) = r at h
  have key : ∀ i, r.1 = some i → i ∈ l ∧ Alternatives.covers (boxOf way (Rs.idx self.items i)).1 (boxOf way (Rs.idx self.items i)).2 point (self.axes way) = true ∧
      ex.contains (some i) = false ∧ (inst = .InstantiableOnly → (Rs.idx self.items i).instantiable = true) := by
    rw [← hr]
    refine array_inv l _ _ (fun _ (r : Option ℤ × ℝ) => ∀ i, r.1 = some i → i ∈ l ∧
        Alternatives.covers (boxOf way (Rs.idx self.items i)).1 (boxOf way (Rs.idx self.items i)).2 point (self.axes way) = true ∧
        ex.contains (some i) = false ∧ (inst = .InstantiableOnly → (Rs.idx self.items i).instantiable = true))
      (fun r : Option ℤ × ℝ => ∀ i, r.1 = some i → i ∈ l ∧
        Alternatives.covers (boxOf way (Rs.idx self.items i)).1 (boxOf way (Rs.idx self.items i)).2 point (self.axes way) = true ∧
        ex.contains (some i) = false ∧ (inst = .InstantiableOnly → (Rs.idx self.items i).instantiable = true)) (fun i hi => by cases hi) (fun _ h => h) ?_
    rintro n hn ⟨best, acc⟩ hp
    refine Or.inr ?_
    by_cases c1 : ex.contains (some l[n]) = true
    · exact ⟨_, by rw [if_pos c1]; rfl, hp⟩
    rw [if_neg c1]
    by_cases c2 : Alternatives.covers (boxOf way (Rs.idx self.items l[n])).1 (boxOf way (Rs.idx self.items l[n])).2 point (self.axes way) = true
    swap
    · exact ⟨_, by rw [if_pos (by cases way <;> exact c2)]; rfl, hp⟩
    rw [if_neg (by cases way <;> exact not_not.mpr c2)]
    split_ifs with c3
    · exact ⟨_, rfl, hp⟩
    · refine ⟨_, rfl, fun j hj => ?_⟩
      cases hj
      refine ⟨by simp, c2, by simpa using c1, fun q => ?_⟩
      by_contra d
      exact c3 (Or.inr ⟨q, d⟩)
  exact key i h

/-- A point that a box covers, in a reading in degrees where no longitude has to come back, is in the box. -/
theorem covers_inside (b : Bounds ℝ) (o : DegreeOrder) (x y : ℝ) (axes : SourceAxes ℝ) (g : axes = .Plain)
    (h1 : o.lon_lat = true → normalize_longitude x = x) (h2 : o.lat_lon = true → normalize_longitude y = y)
    (h : Alternatives.covers b o (some (x, y)) axes = true) : b.min_x ≤ x ∧ x ≤ b.max_x ∧ b.min_y ≤ y ∧ y ≤ b.max_y := by
  subst g
  unfold Alternatives.covers inside at h
  simp only [Bool.false_eq_true, if_false, id_run, id_pure, num_ge, num_le, Bool.and_eq_true, decide_eq_true_eq] at h
  split_ifs at h with c d
  · exact ⟨c.1.1.1, c.1.1.2, c.1.2, c.2⟩
  · rw [h1 d.1.1.1.1] at d
    exact ⟨d.1.2, d.2, d.1.1.1.2, d.1.1.2⟩
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    simp only [decide_eq_true_eq] at h
    rw [h2 h.1.1.1.1] at h
    exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The grid changes nothing: `suggest` gives the choice of the scan of the whole list, for every point, every list and every exclusion. The grids of
the object are not built yet (`none`), as `Alternatives::new` makes it: they are built on the first call, from the same list. -/
theorem suggest_eq_scan (self : Alternatives ℝ) (h1 : self.forward_index = none) (h2 : self.inverse_index = none) (point : Option (ℝ × ℝ))
    (ex : Array (Option ℤ)) (inst : Instantiability) (way : Gen.proj.Direction) :
    self.suggest point ex inst way = self.pick (Rs.rangeI 0 (Int.ofNat self.items.size)) point ex inst way := by
  unfold Alternatives.suggest
  cases hn : self.nearby point way with
  | none => rfl
  | some r =>
    simp only
    unfold Alternatives.nearby at hn
    cases point with
    | none => cases hn
    | some q =>
    obtain ⟨x, y⟩ := q
    cases g : self.axes way with
    | Geocentric a => simp [g] at hn
    | Plain =>
    have hc : (Gen.iso19111.alternatives_index.BoxIndex.build (self.items.map (boxOf way))).candidates x y = some r := by
      simp only [g, h1, h2, Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_some] at hn
      by_cases six : Int.ofNat self.items.size ≥ 6
      · cases way <;> simp only [six, decide_true, if_true, Option.getD_none, Option.bind_some] at hn <;> exact hn
      · cases way <;> simp only [six, decide_false, Bool.false_eq_true, if_false, Option.getD_none, Option.bind_none] at hn <;> cases hn
    obtain ⟨c1, c2, c3⟩ := Gen.iso19111.alternatives_index.candidates_complete _ x y r hc
    simp only [Array.size_map] at c1 c3
    rw [pick_filter self r, pick_filter self (Rs.rangeI 0 _)]
    congr 1
    apply Array.toList_inj.mp
    rw [Array.toList_filter, Array.toList_filter]
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (c2.filter _) ((Gen.iso19111.alternatives_index.rangeI_pairwise _ _).filter _) (fun i => ?_)
    simp only [List.mem_filter, Gen.iso19111.alternatives_index.mem_rangeI]
    refine and_congr_left fun cov => ⟨fun hi => c3 i hi, fun hi => ?_⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
    have hk : k < self.items.size := by have := hi.2; simp at this; exact this
    have e : Rs.idx self.items (k : ℤ) = self.items[k] := by rw [idx_eq _ _ (by simpa using hk)]; simp
    have nm := Gen.iso19111.alternatives_index.candidates_normal _ x y r hc k (by simpa using hk)
    have cc := c1 k hk
    simp only [Array.getElem_map] at nm cc
    rw [e, g] at cov
    obtain ⟨b1, b2, b3, b4⟩ := covers_inside _ _ x y _ rfl nm.1 nm.2 cov
    exact cc b1 b2 b3 b4

end ProjModel.Gen.iso19111.alternatives
