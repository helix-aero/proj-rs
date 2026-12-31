import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.alternatives.s16

/-! # `iso19111::alternatives`: the operation of a point is the best one whose area holds it -/

set_option linter.unusedSimpArgs false

namespace ProjModel.X5Best

open ProjModel Gen.iso19111.alternatives LotC

/-- The box, with the order of its degrees, that a candidate has on the side the point comes from. -/
noncomputable def x5_box (way : Gen.proj.Direction) (item : Item ℝ) : Bounds ℝ × DegreeOrder :=
  match way with
  | .Forward => (item.bounds, ⟨item.lon_lat_degree, item.lat_lon_degree⟩)
  | .Inverse => (item.target_bounds, ⟨item.target_lon_lat_degree, item.target_lat_lon_degree⟩)

/-- The candidate `k` can serve the point: its area holds it, it was not excluded, and it can be built when that is asked. -/
def X5Serves (self : Alternatives ℝ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) (k : ℤ) : Prop :=
  Alternatives.covers (x5_box way (Rs.idx self.items k)).1 (x5_box way (Rs.idx self.items k)).2 point (self.axes way) = true ∧
    ex.contains (some k) = false ∧ (inst = .InstantiableOnly → (Rs.idx self.items k).instantiable = true)

/-- A candidate of the ordinary kind: its accuracy is known, its area too, and it has neither the mark of the sea nor that of priority. -/
def X5Plain (item : Item ℝ) : Prop :=
  0 ≤ item.accuracy ∧ item.offshore = false ∧ item.unknown_area = false ∧ item.priority = false

/-- The order in which a person would choose: the better accuracy, then the smaller area. -/
def X5Better (a b : Item ℝ) : Prop := a.accuracy < b.accuracy ∨ a.accuracy = b.accuracy ∧ a.pseudo_area < b.pseudo_area

private theorem x5_not_better {a b : Item ℝ} (h : ¬ X5Better a b) : b.accuracy < a.accuracy ∨ b.accuracy = a.accuracy ∧ b.pseudo_area ≤ a.pseudo_area := by
  unfold X5Better at h
  rw [not_or, not_and, not_lt, not_lt] at h
  rcases lt_or_eq_of_le h.1 with c | c
  · exact Or.inl c
  · exact Or.inr ⟨c, h.2 c.symm⟩

private theorem x5_mixed {a b c : Item ℝ} (h1 : X5Better a b) (h2 : ¬ X5Better c b) : X5Better a c := by
  have q := x5_not_better h2
  unfold X5Better at h1 ⊢
  rcases h1 with p | ⟨p, p'⟩ <;> rcases q with q | ⟨q, q'⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- What is known after the first `n` candidates. -/
private def X5Inv (self : Alternatives ℝ) (l : Array ℤ) (S : ℤ → Prop) (n : ℕ) (r : Option ℤ × ℝ) : Prop :=
  (r.1 = none → ∀ k, (h : k < l.size) → k < n → ¬ S l[k]) ∧
  ∀ i, r.1 = some i → r.2 = (Rs.idx self.items i).accuracy ∧ S i ∧ ∃ m, ∃ h : m < l.size, m < n ∧ l[m] = i ∧
    ∀ k, (h : k < l.size) → k < n → S l[k] →
      ¬ X5Better (Rs.idx self.items l[k]) (Rs.idx self.items i) ∧ (k < m → X5Better (Rs.idx self.items i) (Rs.idx self.items l[k]))

private theorem x5_pick_inv (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) (plain : ∀ k ∈ l, X5Serves self point ex inst way k → X5Plain (Rs.idx self.items k)) :
    ∃ r, r.1 = self.pick l point ex inst way ∧ X5Inv self l (X5Serves self point ex inst way) l.size r := by
  unfold Alternatives.pick
  simp only [id_bind]
  generalize hr : Id.run (forIn l _ _) = r
  refine ⟨r, rfl, ?_⟩
  rw [← hr]
  refine array_inv l _ _ (fun n (r : Option ℤ × ℝ) => X5Inv self l (X5Serves self point ex inst way) n r)
    (fun r : Option ℤ × ℝ => X5Inv self l (X5Serves self point ex inst way) l.size r) ?_ (fun _ h => h) ?_
  · exact ⟨fun _ k _ h => by omega, fun i h => by cases h⟩
  rintro n hn ⟨best, acc⟩ hp
  refine Or.inr ?_
  have split : ∀ k, k < n + 1 → k < n ∨ k = n := fun k hk => by omega
  have keep : (¬ X5Serves self point ex inst way l[n] ∨ ∃ i, best = some i ∧ ¬ X5Better (Rs.idx self.items l[n]) (Rs.idx self.items i)) →
      X5Inv self l (X5Serves self point ex inst way) (n + 1) (best, acc) := by
    intro c
    constructor
    · intro e k hk hkn
      rcases split k hkn with h | rfl
      · exact hp.1 e k hk h
      · rcases c with c | ⟨i, c, _⟩
        · exact c
        · dsimp only at e; rw [e] at c; cases c
    · intro i e
      obtain ⟨a, s, m, hm, mn, em, b⟩ := hp.2 i e
      refine ⟨a, s, m, hm, by omega, em, fun k hk hkn sk => ?_⟩
      rcases split k hkn with h | rfl
      · exact b k hk h sk
      · rcases c with c | ⟨j, c, d⟩
        · exact absurd sk c
        · dsimp only at e; rw [e] at c; cases c
          exact ⟨d, fun h => by omega⟩
  by_cases c1 : ex.contains (some l[n]) = true
  · exact ⟨_, by rw [ite_eq_left c1]; rfl, keep (Or.inl fun e => by rw [e.2.1] at c1; cases c1)⟩
  rw [ite_eq_right c1]
  by_cases c2 : Alternatives.covers (x5_box way (Rs.idx self.items l[n])).1 (x5_box way (Rs.idx self.items l[n])).2 point (self.axes way) = true
  swap
  · exact ⟨_, by rw [ite_eq_left (by cases way <;> exact c2)]; rfl, keep (Or.inl fun e => c2 e.1)⟩
  rw [ite_eq_right (by cases way <;> exact not_not.mpr c2)]
  split_ifs with c3
  · refine ⟨_, rfl, keep ?_⟩
    by_cases sn : X5Serves self point ex inst way l[n]
    swap
    · exact Or.inl sn
    refine Or.inr ?_
    rcases c3 with c3 | ⟨q, d⟩
    swap
    · exact absurd (sn.2.2 q) d
    cases best with
    | none => exact absurd rfl c3
    | some j =>
      refine ⟨j, rfl, fun hb => c3 ?_⟩
      obtain ⟨a, s, m, hm, mn, em, b⟩ := hp.2 j rfl
      have pn := plain l[n] (Array.getElem_mem hn) sn
      have pj := plain j (by rw [← em]; exact Array.getElem_mem hm) s
      dsimp only at a
      rw [a]
      rcases hb with hb | ⟨hb, hs⟩
      · simp [pn.1, pn.2.1, hb, zero_lit]
      · simp [pn.1, pn.2.1, pn.2.2.1, pj.2.2.2, hb, hs, zero_lit]
  · have sn : X5Serves self point ex inst way l[n] := ⟨c2, by simpa using c1, fun q => by_contra fun d => c3 (Or.inr ⟨q, d⟩)⟩
    refine ⟨_, rfl, fun e => (by cases e), fun i e => ?_⟩
    cases e
    refine ⟨rfl, sn, n, hn, by omega, rfl, ?_⟩
    cases best with
    | none =>
      intro k hk hkn sk
      rcases split k hkn with h | rfl
      · exact absurd sk (hp.1 rfl k hk h)
      · exact ⟨fun h => by unfold X5Better at h; simp at h, fun h => by omega⟩
    | some j =>
      obtain ⟨a, s, m, hm, mn, em, b⟩ := hp.2 j rfl
      have ac := not_not.mp (fun a => c3 (Or.inl a))
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ac
      dsimp only at a
      have better : X5Better (Rs.idx self.items l[n]) (Rs.idx self.items j) := by
        rcases ac.1 with c | c
        · exact Or.inl (by rw [← a]; simpa using c.2)
        · exact Or.inr ⟨by rw [← a]; simpa using c.1.1.1, by simpa using c.1.1.2⟩
      intro k hk hkn sk
      rcases split k hkn with h | rfl
      · have bk := b k hk h sk
        have := x5_mixed better bk.1
        refine ⟨fun h => ?_, fun _ => this⟩
        unfold X5Better at h this
        rcases h with h | ⟨h, h'⟩ <;> rcases this with t | ⟨t, t'⟩ <;> linarith
      · exact ⟨fun h => by unfold X5Better at h; simp at h, fun h => by omega⟩

/-- The choice is the best of the set: among the candidates whose area holds the point, none is more accurate, none as accurate has a smaller area, and the one chosen is the
first of the list among its equals. There is a choice as soon as one candidate can serve. -/
theorem x5_pick_is_best (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) (plain : ∀ k ∈ l, X5Serves self point ex inst way k → X5Plain (Rs.idx self.items k)) :
    (∀ i, self.pick l point ex inst way = some i ↔ X5Serves self point ex inst way i ∧ ∃ m, ∃ hm : m < l.size, l[m] = i ∧
      ∀ k, (hk : k < l.size) → X5Serves self point ex inst way l[k] →
        ¬ X5Better (Rs.idx self.items l[k]) (Rs.idx self.items i) ∧ (k < m → X5Better (Rs.idx self.items i) (Rs.idx self.items l[k]))) ∧
      (self.pick l point ex inst way = none ↔ ∀ k ∈ l, ¬ X5Serves self point ex inst way k) := by
  obtain ⟨r, e, inv⟩ := x5_pick_inv self l point ex inst way plain
  rw [← e]
  constructor
  · intro i
    constructor
    · intro h
      obtain ⟨_, s, m, hm, _, em, b⟩ := inv.2 i h
      exact ⟨s, m, hm, em, fun k hk sk => b k hk hk sk⟩
    · rintro ⟨s, m, hm, em, b⟩
      cases g : r.1 with
      | none => exact absurd (by rw [em]; exact s) (inv.1 g m hm hm)
      | some j =>
        obtain ⟨_, s', m', hm', _, em', b'⟩ := inv.2 j g
        have x := b m' hm' (by rw [em']; exact s')
        have y := b' m hm hm (by rw [em]; exact s)
        rw [em'] at x
        rw [em] at y
        rcases lt_trichotomy m m' with c | c | c
        · exact absurd (y.2 c) x.1
        · subst c; rw [← em, ← em']
        · exact absurd (x.2 c) y.1
  · constructor
    · intro g k hk
      obtain ⟨n, hn, rfl⟩ := Array.mem_iff_getElem.mp hk
      exact inv.1 g n hn hn
    · intro h
      cases g : r.1 with
      | none => rfl
      | some j =>
        obtain ⟨_, s, m, hm, _, em, _⟩ := inv.2 j g
        exact absurd s (h j (by rw [← em]; exact Array.getElem_mem hm))

/-- The place of the candidates in the list does not matter: two lists with the same candidates give the same choice, when no two that can serve have the same accuracy and
the same area. -/
theorem x5_pick_any_order (self : Alternatives ℝ) (l l' : Array ℤ) (same : ∀ k, k ∈ l ↔ k ∈ l') (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ))
    (inst : Instantiability) (way : Gen.proj.Direction) (plain : ∀ k ∈ l, X5Serves self point ex inst way k → X5Plain (Rs.idx self.items k))
    (apart : ∀ i ∈ l, ∀ j ∈ l, X5Serves self point ex inst way i → X5Serves self point ex inst way j →
      (Rs.idx self.items i).accuracy = (Rs.idx self.items j).accuracy → (Rs.idx self.items i).pseudo_area = (Rs.idx self.items j).pseudo_area → i = j) :
    self.pick l point ex inst way = self.pick l' point ex inst way := by
  have b := x5_pick_is_best self l point ex inst way plain
  have b' := x5_pick_is_best self l' point ex inst way (fun k hk => plain k ((same k).2 hk))
  cases g : self.pick l point ex inst way with
  | none => exact (b'.2.2 fun k hk => b.2.1 g k ((same k).2 hk)).symm
  | some i =>
    cases g' : self.pick l' point ex inst way with
    | none =>
      obtain ⟨s, m, hm, em, _⟩ := (b.1 i).1 g
      exact absurd s (b'.2.1 g' i ((same i).1 (by rw [← em]; exact Array.getElem_mem hm)))
    | some j =>
      obtain ⟨s, m, hm, em, d⟩ := (b.1 i).1 g
      obtain ⟨s', m', hm', em', d'⟩ := (b'.1 j).1 g'
      have il : i ∈ l := by rw [← em]; exact Array.getElem_mem hm
      have jl : j ∈ l := (same j).2 (by rw [← em']; exact Array.getElem_mem hm')
      obtain ⟨n, hn, en⟩ := Array.mem_iff_getElem.mp jl
      obtain ⟨n', hn', en'⟩ := Array.mem_iff_getElem.mp ((same i).1 il)
      have x := x5_not_better (d n hn (by rw [en]; exact s')).1
      have y := x5_not_better (d' n' hn' (by rw [en']; exact s)).1
      rw [en] at x
      rw [en'] at y
      have acc : (Rs.idx self.items i).accuracy = (Rs.idx self.items j).accuracy := by
        rcases x with x | x <;> rcases y with y | y <;> linarith
      have ar : (Rs.idx self.items i).pseudo_area = (Rs.idx self.items j).pseudo_area := by
        rcases x with x | x <;> rcases y with y | y <;> linarith
      rw [apart i il j jl s s' acc ar]

private theorem x5_range : Rs.rangeI 0 ((2 : Int) + 1) = ((0 : ℤ) :: (Rs.rangeI 1 (2 + 1)).toList).toArray := by
  rw [LotC.rangeI_cons 0 (2 + 1) (by norm_num)]
  simp

/-- What the user gets at a point: the answer of the best operation whose area holds the point. For a list of fewer than six candidates (a longer one is read through
a grid of boxes). -/
theorem x5_point_gets_best (a : Alternatives ℝ) (few : a.items.size < 6) (h1 : a.forward_index = none) (h2 : a.inverse_index = none)
    (x : Gen.engine.Coord ℝ) (w : Gen.proj.Direction) (log : Array LogLine)
    (i : ℤ) (i0 : 0 ≤ i) (i1 : i < a.items.size) (op : Gen.engine.Operation ℝ) (y : Gen.engine.Coord ℝ)
    (holds : ∀ k : ℤ, 0 ≤ k → k < a.items.size → (Rs.idx a.items k).instantiable = true ∧ X5Plain (Rs.idx a.items k))
    (area : Alternatives.covers (x5_box w (Rs.idx a.items i)).1 (x5_box w (Rs.idx a.items i)).2 (a.box_point x w) (a.axes w) = true)
    (best : ∀ k : ℤ, 0 ≤ k → k < a.items.size → k ≠ i →
      Alternatives.covers (x5_box w (Rs.idx a.items k)).1 (x5_box w (Rs.idx a.items k)).2 (a.box_point x w) (a.axes w) = true →
      X5Better (Rs.idx a.items i) (Rs.idx a.items k))
    (built : (Rs.idx a.items i).pipeline a.grids = some op) (answers : apply op x w = .ok y) :
    (a.transform_from x w log).1.1 = .ok y := by
  have scan : ∀ inst, a.suggest (a.box_point x w) #[none, none] inst w = some i := by
    intro inst
    have near : a.nearby (a.box_point x w) w = none := by
      unfold Alternatives.nearby
      cases a.box_point x w with
      | none => rfl
      | some q =>
        obtain ⟨u, v⟩ := q
        have six : ¬ (Int.ofNat a.items.size ≥ 6) := by simp only [Int.ofNat_eq_natCast]; omega
        cases a.axes w with
        | Geocentric _ => simp
        | Plain => cases w <;> simp only [h1, h2, six, decide_false, Bool.false_eq_true, ite_false, Option.getD_none, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
    unfold Alternatives.suggest
    rw [near]
    have mem : ∀ k : ℤ, k ∈ Rs.rangeI 0 (Int.ofNat a.items.size) → 0 ≤ k ∧ k < a.items.size := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Array.mem_iff_getElem.mp hk
      rw [rangeI_get]
      rw [rangeI_size] at hn
      simp only [Int.ofNat_eq_natCast] at hn
      omega
    refine ((x5_pick_is_best a _ _ _ inst w (fun k hk _ => (holds k (mem k hk).1 (mem k hk).2).2)).1 i).2 ⟨⟨area, by simp, fun _ => (holds i i0 i1).1⟩, i.toNat, ?_, ?_, ?_⟩
    · rw [rangeI_size]; simp only [Int.ofNat_eq_natCast]; omega
    · rw [rangeI_get]; omega
    · intro k hk sk
      have := mem _ (Array.getElem_mem hk)
      by_cases c : (Rs.rangeI 0 (Int.ofNat a.items.size))[k] = i
      · rw [c]
        refine ⟨fun h => by unfold X5Better at h; simp at h, fun h => ?_⟩
        rw [rangeI_get] at c
        omega
      · have b := best _ this.1 this.2 c sk.1
        refine ⟨fun h => ?_, fun _ => b⟩
        unfold X5Better at h b
        rcases h with h | ⟨h, h'⟩ <;> rcases b with t | ⟨t, t'⟩ <;> linarith
  unfold Alternatives.transform_from
  rw [x5_range]
  generalize (Rs.rangeI 1 (2 + 1)).toList = l
  simp only [List.forIn_toArray, List.forIn_cons, scan, built, answers, gt_iff_lt, lt_self_iff_false, ↓reduceIte]
  split <;> rfl

/-- There and back: when one operation is the best one both for the point and for its image, and undoes there what it did, the point comes back. -/
theorem x5_there_and_back (a : Alternatives ℝ) (few : a.items.size < 6) (h1 : a.forward_index = none) (h2 : a.inverse_index = none)
    (x y : Gen.engine.Coord ℝ) (log log' : Array LogLine) (i : ℤ) (i0 : 0 ≤ i) (i1 : i < a.items.size) (op : Gen.engine.Operation ℝ)
    (holds : ∀ k : ℤ, 0 ≤ k → k < a.items.size → (Rs.idx a.items k).instantiable = true ∧ X5Plain (Rs.idx a.items k))
    (area : ∀ w p, (w, p) = (.Forward, x) ∨ (w, p) = (.Inverse, y) →
      Alternatives.covers (x5_box w (Rs.idx a.items i)).1 (x5_box w (Rs.idx a.items i)).2 (a.box_point p w) (a.axes w) = true ∧
      ∀ k : ℤ, 0 ≤ k → k < a.items.size → k ≠ i →
        Alternatives.covers (x5_box w (Rs.idx a.items k)).1 (x5_box w (Rs.idx a.items k)).2 (a.box_point p w) (a.axes w) = true →
        X5Better (Rs.idx a.items i) (Rs.idx a.items k))
    (built : (Rs.idx a.items i).pipeline a.grids = some op) (goes : op.forward x = .ok y) (undone : op.inverse y = .ok x) :
    (a.transform_from x .Forward log).1.1 = .ok y ∧ (a.transform_from y .Inverse log').1.1 = .ok x :=
  ⟨x5_point_gets_best a few h1 h2 x .Forward log i i0 i1 op y holds (area _ _ (.inl rfl)).1 (area _ _ (.inl rfl)).2 built goes,
    x5_point_gets_best a few h1 h2 y .Inverse log' i i0 i1 op x holds (area _ _ (.inr rfl)).1 (area _ _ (.inr rfl)).2 built undone⟩

/-- A candidate with its two areas exchanged. -/
noncomputable def x5_turned_item (item : Item ℝ) : Item ℝ :=
  { item with bounds := item.target_bounds, lon_lat_degree := item.target_lon_lat_degree, lat_lon_degree := item.target_lat_lon_degree,
              target_bounds := item.bounds, target_lon_lat_degree := item.lon_lat_degree, target_lat_lon_degree := item.lat_lon_degree }

/-- The list from B to A: the same candidates in the same order, each with its two areas exchanged. -/
noncomputable def x5_turned (a : Alternatives ℝ) : Alternatives ℝ :=
  { a with items := a.items.map x5_turned_item, source_axes := a.target_axes, target_axes := a.source_axes, forward_index := a.inverse_index, inverse_index := a.forward_index }

private theorem x5_idx_turned (a : Alternatives ℝ) (k : ℤ) : Rs.idx (x5_turned a).items k = x5_turned_item (Rs.idx a.items k) := by
  show Rs.idx (a.items.map x5_turned_item) k = _
  unfold Rs.idx
  by_cases h : k.toNat < a.items.size
  · simp [h]
  · simp [h]; rfl

/-- From B to A by the inverse of the list A to B, or by the list B to A: for every point and a list of any length, grid of boxes included, the choice is the same candidate. -/
theorem x5_back_is_the_other_list (a : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (ex : Array (Option ℤ)) (inst : Instantiability) :
    a.suggest (a.box_point coord .Inverse) ex inst .Inverse = (x5_turned a).suggest ((x5_turned a).box_point coord .Forward) ex inst .Forward ∧
    a.suggest (a.box_point coord .Forward) ex inst .Forward = (x5_turned a).suggest ((x5_turned a).box_point coord .Inverse) ex inst .Inverse := by
  have pick1 : ∀ l p, a.pick l p ex inst .Inverse = (x5_turned a).pick l p ex inst .Forward := by
    intro l p; unfold Alternatives.pick; simp only [x5_idx_turned]; rfl
  have pick2 : ∀ l p, a.pick l p ex inst .Forward = (x5_turned a).pick l p ex inst .Inverse := by
    intro l p; unfold Alternatives.pick; simp only [x5_idx_turned]; rfl
  have size : (x5_turned a).items.size = a.items.size := Array.size_map ..
  have near1 : ∀ p, a.nearby p .Inverse = (x5_turned a).nearby p .Forward := by
    intro p; unfold Alternatives.nearby; rw [size]
    simp only [x5_turned, Array.map_map]; rfl
  have near2 : ∀ p, a.nearby p .Forward = (x5_turned a).nearby p .Inverse := by
    intro p; unfold Alternatives.nearby; rw [size]
    simp only [x5_turned, Array.map_map]; rfl
  constructor
  · unfold Alternatives.suggest
    rw [near1, size]; simp only [pick1]; rfl
  · unfold Alternatives.suggest
    rw [near2, size]; simp only [pick2]; rfl

end ProjModel.X5Best
