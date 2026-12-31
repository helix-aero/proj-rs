import ProjProofs.LemmasC
import ProjProofs.Iso.BoundingBox

/-! # `iso19111::model::BoundingBox`: `overlap` and `intersects`, which call themselves

Both give the same answer as their own body called three deep, whatever the two boxes: the recursion always ends. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model.BoundingBox

open LotC

/-- The common latitudes, with these longitudes. -/
noncomputable def band (a b : BoundingBox ℝ) (w e : ℝ) : BoundingBox ℝ := ⟨w, max a.south b.south, e, min a.north b.north⟩

/-- `overlap` of a box that does not cross the antimeridian and of `ow..oe`, that does not either. -/
noncomputable def flat (a b : BoundingBox ℝ) (ow oe : ℝ) : Option (BoundingBox ℝ) :=
  if max a.west ow < min a.east oe then some (band a b (max a.west ow) (min a.east oe)) else none

/-- The wider of the two, the second when they are as wide. -/
noncomputable def wider : Option (BoundingBox ℝ) → Option (BoundingBox ℝ) → Option (BoundingBox ℝ)
  | none, y => y
  | x, none => x
  | some x, some y => some (if x.east - x.west > y.east - y.west then x else y)

/-- `overlap` of a box that does not cross the antimeridian and of one that does. -/
noncomputable def cut (a b : BoundingBox ℝ) : Option (BoundingBox ℝ) :=
  if b.west > 180 ∨ b.east < -180 then none else wider (flat a b b.west 180) (flat a b (-180) b.east)

/-- `overlap` of two boxes that cross the antimeridian: their common part around it, else the one away from it. -/
noncomputable def around (a b : BoundingBox ℝ) : Option (BoundingBox ℝ) :=
  if max a.west b.west < 180 ∨ min a.east b.east > -180 then some (band a b (max a.west b.west) (min a.east b.east)) else
  if min a.west b.west < max a.east b.east then some (band a b (min a.west b.west) (max a.east b.east)) else none

/-- The box crosses the antimeridian with some width on one side of it. -/
def Cross (b : BoundingBox ℝ) : Prop := b.west > b.east ∧ (b.west < 180 ∨ b.east > -180)

noncomputable instance (b : BoundingBox ℝ) : Decidable (Cross b) := Classical.propDecidable _

theorem crosses_iff (b : BoundingBox ℝ) : b.crosses_antimeridian = true ↔ Cross b := by
  have l : (180.0 : ℝ) = 180 := by norm_num
  unfold crosses_antimeridian Cross
  simp only [num_lt, num_gt, num_neg, l, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem band_comm (a b : BoundingBox ℝ) (w e : ℝ) : band a b w e = band b a w e := by
  unfold band; rw [max_comm a.south, min_comm a.north]

theorem flat_comm (a b : BoundingBox ℝ) : flat a b b.west b.east = flat b a a.west a.east := by
  unfold flat; rw [band_comm, max_comm a.west, min_comm a.east]

theorem around_comm (a b : BoundingBox ℝ) : around a b = around b a := by
  unfold around; rw [band_comm, band_comm a b, max_comm a.west, min_comm a.east, min_comm a.west, max_comm a.east]

theorem overlap_once (rec' : BoundingBox ℝ → BoundingBox ℝ → Option (BoundingBox ℝ)) (a b : BoundingBox ℝ) :
    overlap.once rec' a b = if a.north < b.south ∨ a.south > b.north then none else
      if (a.west = -180 ∧ a.east = 180) ∧ Cross b then some (band a b b.west b.east) else
      if (b.west = -180 ∧ b.east = 180) ∧ Cross a then some (band a b a.west a.east) else
      if a.west ≤ a.east then
        if b.west ≤ b.east then flat a b b.west b.east else
        if b.west > 180 ∨ b.east < -180 then none else
          wider (rec' a ⟨b.west, b.south, 180, b.north⟩) (rec' a ⟨-180, b.south, b.east, b.north⟩)
      else if b.west ≤ b.east then rec' b a else around a b := by
  have l : (180.0 : ℝ) = 180 := by norm_num
  unfold overlap.once flat around band
  simp only [id_run, id_pure, num_eq, num_lt, num_gt, num_le, num_neg, num_max, num_min, num_sub, num_isNan, Bool.false_eq_true, false_or, l, BoundingBox.new, decide_eq_true_eq, crosses_iff,
    Bool.or_eq_true]
  split_ifs <;> try rfl
  cases rec' a ⟨b.west, b.south, 180, b.north⟩ <;> cases rec' a ⟨-180, b.south, b.east, b.north⟩ <;> rfl

theorem intersects_once (rec' : BoundingBox ℝ → BoundingBox ℝ → Bool) (a b : BoundingBox ℝ) :
    intersects.once rec' a b = if a.north < b.south ∨ a.south > b.north then false else
      if (a.west = -180 ∧ a.east = 180) ∧ Cross b then true else
      if (b.west = -180 ∧ b.east = 180) ∧ Cross a then true else
      if a.west ≤ a.east then
        if b.west ≤ b.east then decide (max a.west b.west < min a.east b.east) else
        if b.west > 180 ∨ b.east < -180 then false else
          rec' a ⟨b.west, b.south, 180, b.north⟩ || rec' a ⟨-180, b.south, b.east, b.north⟩
      else if b.west ≤ b.east then rec' b a else (around a b).isSome := by
  have l : (180.0 : ℝ) = 180 := by norm_num
  have e : (around a b).isSome = (decide (max a.west b.west < 180) || decide (min a.east b.east > -180) || decide (min a.west b.west < max a.east b.east)) := by
    unfold around; split_ifs with h1 h2
    · rcases h1 with h1 | h1 <;> simp [h1]
    · simp [h2]
    · rw [not_or] at h1; simp only [h1.1, h1.2, h2]; rfl
  rw [e]
  unfold intersects.once
  simp only [id_run, id_pure, num_eq, num_lt, num_gt, num_le, num_neg, num_max, num_min, num_sub, num_isNan, Bool.false_eq_true, false_or, l, crosses_iff]

/-- What `overlap` answers, without recursion. -/
noncomputable def meet (a b : BoundingBox ℝ) : Option (BoundingBox ℝ) :=
  if a.north < b.south ∨ a.south > b.north then none else
  if (a.west = -180 ∧ a.east = 180) ∧ Cross b then some (band a b b.west b.east) else
  if (b.west = -180 ∧ b.east = 180) ∧ Cross a then some (band a b a.west a.east) else
  if a.west ≤ a.east then if b.west ≤ b.east then flat a b b.west b.east else cut a b
  else if b.west ≤ b.east then cut b a else around a b

theorem meet_comm (a b : BoundingBox ℝ) : meet a b = meet b a := by
  have o : (a.north < b.south ∨ a.south > b.north) ↔ (b.north < a.south ∨ b.south > a.north) := or_comm
  unfold meet
  simp only [o, band_comm b a, flat_comm b a, around_comm b a]
  split_ifs with _ h1 h2 <;> first | rfl | linarith | (have := h1.2.1; have := h2.2.1; linarith)

/-- The body of `overlap` three deep, whatever is called further down. -/
theorem overlap_three (n : ℕ) (a b : BoundingBox ℝ) : overlap.deep (n + 3) a b = meet a b := by
  have h1 (n : ℕ) (a b : BoundingBox ℝ) (ha : a.west ≤ a.east) (hb : b.west ≤ b.east) (o : ¬ (a.north < b.south ∨ a.south > b.north)) :
      overlap.deep (n + 1) a b = flat a b b.west b.east := by
    show overlap.once _ a b = _
    rw [overlap_once, if_neg o, if_neg (by rintro ⟨-, h, -⟩; linarith), if_neg (by rintro ⟨-, h, -⟩; linarith), if_pos ha, if_pos hb]
  have h2 (n : ℕ) (a b : BoundingBox ℝ) (ha : a.west ≤ a.east) : overlap.deep (n + 2) a b = meet a b := by
    show overlap.once _ a b = _
    rw [overlap_once]
    unfold meet cut
    split_ifs with o _ _ hb hc
    all_goals try rfl
    simp only [not_or, not_lt] at hc
    rw [h1 n a ⟨b.west, b.south, 180, b.north⟩ ha hc.1 o, h1 n a ⟨-180, b.south, b.east, b.north⟩ ha hc.2 o]
    rfl
  show overlap.once _ a b = _
  by_cases ha : a.west ≤ a.east
  · exact h2 (n + 1) a b ha
  · rw [overlap_once]
    unfold meet
    split_ifs with o w1 w2 hb
    all_goals try rfl
    rw [h2 n b a hb, meet_comm]
    unfold meet
    rw [if_neg o, if_neg w1, if_neg w2, if_neg ha, if_pos hb]

theorem overlap_meet (a b : BoundingBox ℝ) : a.overlap b = meet a b := overlap_three 999998 a b

theorem meet_some (a b : BoundingBox ℝ) : (meet a b).isSome = if a.north < b.south ∨ a.south > b.north then false else
      if (a.west = -180 ∧ a.east = 180) ∧ Cross b then true else
      if (b.west = -180 ∧ b.east = 180) ∧ Cross a then true else
      if a.west ≤ a.east then if b.west ≤ b.east then (flat a b b.west b.east).isSome else (cut a b).isSome
      else if b.west ≤ b.east then (cut b a).isSome else (around a b).isSome := by
  unfold meet; split_ifs <;> rfl

theorem intersects_three (n : ℕ) (a b : BoundingBox ℝ) : intersects.deep (n + 3) a b = (meet a b).isSome := by
  have fl (a b : BoundingBox ℝ) (w e : ℝ) : (flat a b w e).isSome = decide (max a.west w < min a.east e) := by
    unfold flat; split_ifs with h <;> simp [h]
  have wd (x y : Option (BoundingBox ℝ)) : (wider x y).isSome = (x.isSome || y.isSome) := by cases x <;> cases y <;> rfl
  have h1 (n : ℕ) (a b : BoundingBox ℝ) (ha : a.west ≤ a.east) (hb : b.west ≤ b.east) (o : ¬ (a.north < b.south ∨ a.south > b.north)) :
      intersects.deep (n + 1) a b = decide (max a.west b.west < min a.east b.east) := by
    show intersects.once _ a b = _
    rw [intersects_once, if_neg o, if_neg (by rintro ⟨-, h, -⟩; linarith), if_neg (by rintro ⟨-, h, -⟩; linarith), if_pos ha, if_pos hb]
  have h2 (n : ℕ) (a b : BoundingBox ℝ) (ha : a.west ≤ a.east) : intersects.deep (n + 2) a b = (meet a b).isSome := by
    show intersects.once _ a b = _
    rw [intersects_once, meet_some]
    unfold cut
    split_ifs with o _ _ hb hc
    all_goals try rfl
    · rw [fl]
    simp only [not_or, not_lt] at hc
    rw [h1 n a ⟨b.west, b.south, 180, b.north⟩ ha hc.1 o, h1 n a ⟨-180, b.south, b.east, b.north⟩ ha hc.2 o, wd, fl, fl]
  show intersects.once _ a b = _
  by_cases ha : a.west ≤ a.east
  · exact h2 (n + 1) a b ha
  · rw [intersects_once, meet_some]
    split_ifs with o w1 w2 hb
    all_goals try rfl
    rw [h2 n b a hb, meet_comm, meet_some, if_neg o, if_neg w1, if_neg w2, if_neg ha, if_pos hb]

/-- The recursion of `overlap` and of `intersects` is never more than three calls deep, for any two boxes: what lies under is not reached. -/
theorem overlap_deep (n : ℕ) (a b : BoundingBox ℝ) : a.overlap b = overlap.deep (n + 3) a b := by rw [overlap_meet, overlap_three]
theorem intersects_deep (n : ℕ) (a b : BoundingBox ℝ) : a.intersects b = intersects.deep (n + 3) a b :=
  (intersects_three 999998 a b).trans (intersects_three n a b).symm

/-- `intersects` says yes exactly when `overlap` gives a box. -/
theorem intersects_iff_overlap (a b : BoundingBox ℝ) : a.intersects b = (a.overlap b).isSome := by
  rw [overlap_meet]; exact intersects_three 999998 a b

theorem overlap_comm (a b : BoundingBox ℝ) : a.overlap b = b.overlap a := by rw [overlap_meet, overlap_meet, meet_comm]
theorem intersects_comm (a b : BoundingBox ℝ) : a.intersects b = b.intersects a := by rw [intersects_iff_overlap, intersects_iff_overlap, overlap_comm]
theorem intersection_comm (a b : BoundingBox ℝ) : a.intersection b = b.intersection a := by unfold intersection; rw [overlap_comm]

/-! ## The boxes as sets of points -/

theorem holds_lt {b : BoundingBox ℝ} {lon lat : ℝ} (h : b.west < b.east) :
    Holds b lon lat ↔ b.south ≤ lat ∧ lat ≤ b.north ∧ b.west ≤ lon ∧ lon ≤ b.east := by unfold Holds; rw [if_pos h]

theorem holds_ge {b : BoundingBox ℝ} {lon lat : ℝ} (h : ¬ b.west < b.east) :
    Holds b lon lat ↔ b.south ≤ lat ∧ lat ≤ b.north ∧ (b.west ≤ lon ∨ lon ≤ b.east) := by unfold Holds; rw [if_neg h]

/-- What `wider` gives is one of the two. -/
theorem wider_mem {x y : Option (BoundingBox ℝ)} {r : BoundingBox ℝ} (h : wider x y = some r) : x = some r ∨ y = some r := by
  cases x <;> cases y <;> simp only [wider, Option.some.injEq, reduceCtorEq, or_false, false_or] at h ⊢
  · exact h
  · exact h
  · split_ifs at h
    · exact Or.inl h
    · exact Or.inr h

theorem flat_some {a b r : BoundingBox ℝ} {w e : ℝ} (h : flat a b w e = some r) :
    max a.west w < min a.east e ∧ r = band a b (max a.west w) (min a.east e) := by
  unfold flat at h; split_ifs at h with c
  exact ⟨c, (Option.some.inj h).symm⟩

/-- The box that `overlap` gives has valid bounds and all its points are in both boxes, antimeridian included. -/
theorem overlap_sound (a b r : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) (h : a.overlap b = some r) :
    Valid r ∧ ∀ lon lat, -180 ≤ lon → lon ≤ 180 → Holds r lon lat → Holds a lon lat ∧ Holds b lon lat := by
  have c (a b : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) (o : ¬ (a.north < b.south ∨ a.south > b.north)) (h1 : a.west ≤ a.east) (h2 : ¬ b.west ≤ b.east)
      (h : cut a b = some r) : Valid r ∧ ∀ lon lat, -180 ≤ lon → lon ≤ 180 → Holds r lon lat → Holds a lon lat ∧ Holds b lon lat := by
    obtain ⟨aw0, aw1, ae0, ae1, an, asn⟩ := ha
    obtain ⟨bw0, bw1, be0, be1, bn, bsn⟩ := hb
    simp only [not_or, not_lt, gt_iff_lt] at o
    unfold cut at h
    split_ifs at h
    rcases wider_mem h with h | h <;> obtain ⟨h3, rfl⟩ := flat_some h <;> have h3' := h3 <;> simp only [max_lt_iff, lt_min_iff] at h3 <;>
      refine ⟨⟨?_, ?_, ?_, ?_, h3'.ne, max_le (le_min asn o.2) (le_min o.1 bsn)⟩, fun lon lat l0 l1 p => ?_⟩
    all_goals try (simp only [band, le_max_iff, max_le_iff, le_min_iff, min_le_iff]; first | tauto | exact ⟨by linarith, by linarith⟩)
    all_goals
      rw [holds_lt h3'] at p
      simp only [band, max_le_iff, le_min_iff] at p
      obtain ⟨p1, p2, p3⟩ := p
      rw [holds_lt (lt_of_le_of_ne h1 an), holds_ge (fun c => h2 c.le)]
      refine ⟨⟨p1.1, p2.1, p3.1.1, p3.2.1⟩, p1.2, p2.2, ?_⟩
    · exact Or.inl p3.1.2
    · exact Or.inr p3.2.2
  rw [overlap_meet] at h
  unfold meet at h
  split_ifs at h with o w1 w2 h1 h2 h2
  all_goals first
    | exact c a b ha hb o h1 h2 h
    | (have := c b a hb ha (by rw [or_comm]; exact o) h2 h1 h
       exact ⟨this.1, fun lon lat l0 l1 p => (this.2 lon lat l0 l1 p).symm⟩)
    | skip
  all_goals
    obtain ⟨aw0, aw1, ae0, ae1, an, asn⟩ := ha
    obtain ⟨bw0, bw1, be0, be1, bn, bsn⟩ := hb
    simp only [not_or, not_lt, gt_iff_lt] at o
  · obtain ⟨⟨e1, e2⟩, e3, -⟩ := w1
    obtain rfl := Option.some.inj h
    refine ⟨⟨bw0, bw1, be0, be1, bn, max_le (le_min asn o.2) (le_min o.1 bsn)⟩, fun lon lat l0 l1 ⟨p1, p2, p3⟩ => ?_⟩
    simp only [band, max_le_iff, le_min_iff] at p1 p2 p3
    exact ⟨⟨p1.1, p2.1, by rw [if_pos (by linarith)]; constructor <;> linarith⟩, p1.2, p2.2, p3⟩
  · obtain ⟨⟨e1, e2⟩, e3, -⟩ := w2
    obtain rfl := Option.some.inj h
    refine ⟨⟨aw0, aw1, ae0, ae1, an, max_le (le_min asn o.2) (le_min o.1 bsn)⟩, fun lon lat l0 l1 ⟨p1, p2, p3⟩ => ?_⟩
    simp only [band, max_le_iff, le_min_iff] at p1 p2 p3
    exact ⟨⟨p1.1, p2.1, p3⟩, p1.2, p2.2, by rw [if_pos (by linarith)]; constructor <;> linarith⟩
  · obtain ⟨h3, rfl⟩ := flat_some h
    refine ⟨⟨le_max_of_le_left aw0, max_le aw1 bw1, le_min ae0 be0, min_le_of_left_le ae1, h3.ne, max_le (le_min asn o.2) (le_min o.1 bsn)⟩,
      fun lon lat l0 l1 p => ?_⟩
    rw [holds_lt h3] at p
    simp only [band, max_le_iff, le_min_iff] at p
    obtain ⟨p1, p2, p3⟩ := p
    rw [holds_lt (lt_of_le_of_ne h1 an), holds_lt (lt_of_le_of_ne h2 bn)]
    exact ⟨⟨p1.1, p2.1, p3.1.1, p3.2.1⟩, p1.2, p2.2, p3.1.2, p3.2.2⟩
  · unfold around at h
    split_ifs at h with s1 s2
    · obtain rfl := Option.some.inj h
      have h3 : min a.east b.east < max a.west b.west := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (not_le.mp h1) (le_max_left _ _))
      refine ⟨⟨le_max_of_le_left aw0, max_le aw1 bw1, le_min ae0 be0, min_le_of_left_le ae1, h3.ne', max_le (le_min asn o.2) (le_min o.1 bsn)⟩,
        fun lon lat l0 l1 p => ?_⟩
      rw [holds_ge (not_lt.mpr h3.le)] at p
      simp only [band, max_le_iff, le_min_iff] at p
      obtain ⟨p1, p2, p3⟩ := p
      rw [holds_ge (fun c => h1 c.le), holds_ge (fun c => h2 c.le)]
      exact ⟨⟨p1.1, p2.1, p3.imp And.left And.left⟩, p1.2, p2.2, p3.imp And.right And.right⟩
    · obtain rfl := Option.some.inj h
      simp only [not_or, not_lt, gt_iff_lt] at s1
      have m1 : a.west = 180 ∨ b.west = 180 := by
        rcases le_max_iff.1 s1.1 with c | c
        · exact Or.inl (le_antisymm aw1 c)
        · exact Or.inr (le_antisymm bw1 c)
      have m2 : a.east = -180 ∨ b.east = -180 := by
        rcases min_le_iff.1 s1.2 with c | c
        · exact Or.inl (le_antisymm c ae0)
        · exact Or.inr (le_antisymm c be0)
      refine ⟨⟨le_min aw0 bw0, min_le_of_left_le aw1, le_max_of_le_left ae0, max_le ae1 be1, s2.ne, max_le (le_min asn o.2) (le_min o.1 bsn)⟩,
        fun lon lat l0 l1 p => ?_⟩
      rw [holds_lt s2] at p
      simp only [band, max_le_iff, le_min_iff, min_le_iff, le_max_iff] at p
      obtain ⟨p1, p2, p3, p4⟩ := p
      rw [holds_ge (fun c => h1 c.le), holds_ge (fun c => h2 c.le)]
      have h1 := not_le.mp h1
      have h2 := not_le.mp h2
      have s2 := s2
      simp only [min_lt_iff, lt_max_iff] at s2
      refine ⟨⟨p1.1, p2.1, ?_⟩, p1.2, p2.2, ?_⟩ <;>
        rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rcases p3 with p3 | p3 <;> rcases p4 with p4 | p4 <;> rcases s2 with (s2 | s2) | (s2 | s2) <;>
        first | (left; linarith) | (right; linarith)

/-- When a box contains the other, `overlap` is the smaller one, unchanged, antimeridian included: the shortcuts of `extent_intersection` agree with it. The smaller
box has some width: one written `180..-180` has none. -/
theorem overlap_of_contains (a b : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) (hw : b.west < 180 ∨ b.east > -180) (h : a.contains b = true) : a.overlap b = some b := by
  obtain ⟨aw0, aw1, ae0, ae1, an, asn⟩ := ha
  obtain ⟨bw0, bw1, be0, be1, bn, bsn⟩ := hb
  rw [contains_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have lat (w e : ℝ) (hw : w = b.west) (he : e = b.east) : some (band a b w e) = some b := by
    unfold band; rw [max_eq_right h1, min_eq_right h2, hw, he]
  have o : ¬ (a.north < b.south ∨ a.south > b.north) := by rintro (o | o) <;> linarith
  rw [overlap_meet]
  unfold meet
  rw [if_neg o]
  split_ifs at h3 with c1 c2 c3 c4
  · by_cases cb : b.west ≤ b.east
    · rw [if_neg (by rintro ⟨-, c, -⟩; linarith), if_neg (by rintro ⟨-, c, -⟩; linarith [c1.1, c1.2]), if_pos (by linarith [c1.1, c1.2]), if_pos cb]
      have e1 : max a.west b.west = b.west := max_eq_right (by linarith [c1.1])
      have e2 : min a.east b.east = b.east := min_eq_right (by linarith [c1.2])
      unfold flat
      rw [e1, e2, if_pos (lt_of_le_of_ne cb bn)]
      exact lat _ _ rfl rfl
    · rw [if_pos ⟨c1, not_le.mp cb, hw⟩]
      exact lat _ _ rfl rfl
  · have e1 : max a.west b.west = b.west := max_eq_right h3.2.1
    have e2 : min a.east b.east = b.east := min_eq_right h3.2.2
    rw [if_neg (by rintro ⟨-, c, -⟩; linarith), if_neg (by rintro ⟨-, c, -⟩; linarith), if_pos c3.le, if_pos h3.1.le]
    unfold flat
    rw [e1, e2, if_pos h3.1]
    exact lat _ _ rfl rfl
  · have ca : ¬ a.west ≤ a.east := fun c => c3 (lt_of_le_of_ne c an)
    rw [if_neg (by rintro ⟨c, -⟩; exact c1 c), if_neg (by rintro ⟨c, -⟩; exact c2 c), if_neg ca, if_pos c4.le]
    unfold cut
    rw [if_neg (by rintro (c | c) <;> linarith)]
    unfold flat
    rcases h3 with h3 | h3
    · have e1 : max b.west a.west = b.west := max_eq_left h3
      have e2 : min b.east 180 = b.east := min_eq_left be1
      rw [e1, e2, if_pos c4, if_neg (by rw [not_lt]; exact le_trans (min_le_right _ _) (le_max_of_le_left (by linarith)))]
      show some (band b a _ _) = _
      rw [band_comm]; exact lat _ _ rfl rfl
    · have e1 : max b.west (-180) = b.west := max_eq_left bw0
      have e2 : min b.east a.east = b.east := min_eq_left h3
      rw [e1, e2, if_pos c4, if_neg (by rw [not_lt]; exact le_trans (min_le_left _ _) (le_max_of_le_right (by linarith)))]
      show some (band b a _ _) = _
      rw [band_comm]; exact lat _ _ rfl rfl
  · have ca : ¬ a.west ≤ a.east := fun c => c3 (lt_of_le_of_ne c an)
    have cb : ¬ b.west ≤ b.east := fun c => c4 (lt_of_le_of_ne c bn)
    rw [if_neg (by rintro ⟨c, -⟩; exact c1 c), if_neg (by rintro ⟨c, -⟩; exact c2 c), if_neg ca, if_neg cb]
    unfold around
    rw [max_eq_right h3.1, min_eq_right h3.2, if_pos hw]
    exact lat _ _ rfl rfl

theorem intersects_of_contains (a b : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) (hw : b.west < 180 ∨ b.east > -180) (h : a.contains b = true) : a.intersects b = true := by
  rw [intersects_iff_overlap, overlap_of_contains a b ha hb hw h]; rfl

/-- The longitude is inside the box, its two edges out. -/
def Inner (b : BoundingBox ℝ) (lon : ℝ) : Prop := if b.west < b.east then b.west < lon ∧ lon < b.east else b.west < lon ∨ lon < b.east

/-- `intersects` says yes exactly when the boxes share latitudes (an edge is enough) and longitudes inside of both (an edge is not), antimeridian
included, whatever the side of it their bounds are written on. -/
theorem intersects_iff_points (a b : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) :
    a.intersects b = true ↔ (∃ lat, (a.south ≤ lat ∧ lat ≤ a.north) ∧ b.south ≤ lat ∧ lat ≤ b.north) ∧
      ∃ lon, -180 < lon ∧ lon < 180 ∧ Inner a lon ∧ Inner b lon := by
  obtain ⟨aw0, aw1, ae0, ae1, an, asn⟩ := ha
  obtain ⟨bw0, bw1, be0, be1, bn, bsn⟩ := hb
  have mid (w e : ℝ) (h : w < e) : ∃ t, w < t ∧ t < e := exists_between h
  have lats : (∃ lat, (a.south ≤ lat ∧ lat ≤ a.north) ∧ b.south ≤ lat ∧ lat ≤ b.north) ↔ ¬ (a.north < b.south ∨ a.south > b.north) := by
    simp only [not_or, not_lt, gt_iff_lt]
    exact ⟨fun ⟨l, h1, h2⟩ => ⟨by linarith, by linarith⟩, fun h => ⟨max a.south b.south, ⟨le_max_left _ _, max_le asn h.1⟩, le_max_right _ _, max_le h.2 bsn⟩⟩
  rw [lats, intersects_iff_overlap, overlap_meet, meet_some]
  have fl (a b : BoundingBox ℝ) (w e : ℝ) : (flat a b w e).isSome = decide (max a.west w < min a.east e) := by
    unfold flat; split_ifs with h <;> simp [h]
  have wd (x y : Option (BoundingBox ℝ)) : (wider x y).isSome = (x.isSome || y.isSome) := by cases x <;> cases y <;> rfl
  have hcut (a b : BoundingBox ℝ) (aw0 : -180 ≤ a.west) (ae1 : a.east ≤ 180) (bw1 : b.west ≤ 180) (be0 : -180 ≤ b.east) (ha : a.west < a.east)
      (hb : b.east < b.west) :
      (cut a b).isSome = true ↔ ∃ lon, -180 < lon ∧ lon < 180 ∧ Inner a lon ∧ Inner b lon := by
    unfold cut Inner
    rw [if_neg (by rintro (c | c) <;> linarith), wd, fl, fl]
    simp only [if_pos ha, if_neg (not_lt.mpr hb.le), Bool.or_eq_true, decide_eq_true_eq, max_lt_iff, lt_min_iff]
    constructor
    · rintro (h | h)
      · obtain ⟨t, t0, t1⟩ := mid (max a.west b.west) (min a.east 180) (by simp only [max_lt_iff, lt_min_iff]; exact h)
        rw [max_lt_iff] at t0; rw [lt_min_iff] at t1
        exact ⟨t, by linarith [t0.1], t1.2, ⟨t0.1, t1.1⟩, Or.inl t0.2⟩
      · obtain ⟨t, t0, t1⟩ := mid (max a.west (-180)) (min a.east b.east) (by simp only [max_lt_iff, lt_min_iff]; exact h)
        rw [max_lt_iff] at t0; rw [lt_min_iff] at t1
        exact ⟨t, t0.2, by linarith [t1.1], ⟨t0.1, t1.1⟩, Or.inr t1.2⟩
    · rintro ⟨t, t0, t1, ⟨t2, t3⟩, t4 | t4⟩
      · left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  by_cases o : a.north < b.south ∨ a.south > b.north
  · simp [o]
  simp only [o, if_false, not_false_eq_true, true_and]
  by_cases ha : a.west ≤ a.east
  · have ha' := lt_of_le_of_ne ha an
    rw [if_neg (show ¬ ((b.west = -180 ∧ b.east = 180) ∧ Cross a) from fun c => not_lt.mpr ha c.2.1), if_pos ha]
    by_cases hb : b.west ≤ b.east
    · have hb' := lt_of_le_of_ne hb bn
      rw [if_neg (show ¬ ((a.west = -180 ∧ a.east = 180) ∧ Cross b) from fun c => not_lt.mpr hb c.2.1), if_pos hb, fl, decide_eq_true_eq]
      unfold Inner
      simp only [if_pos ha', if_pos hb']
      constructor
      · intro h
        obtain ⟨t, t0, t1⟩ := mid _ _ h
        rw [max_lt_iff] at t0; rw [lt_min_iff] at t1
        exact ⟨t, by linarith [t0.1], by linarith [t1.1], ⟨t0.1, t1.1⟩, t0.2, t1.2⟩
      · rintro ⟨t, -, -, h1, h2⟩
        exact lt_trans (max_lt h1.1 h2.1) (lt_min h1.2 h2.2)
    · have hb' := not_le.mp hb
      rw [if_neg hb]
      split_ifs with w
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases w.2.2 with c | c <;> obtain ⟨t, t0, t1⟩ := mid _ _ c <;> refine ⟨t, by linarith, by linarith, ?_, ?_⟩ <;> unfold Inner
        · rw [if_pos ha', w.1.1, w.1.2]; exact ⟨by linarith, t1⟩
        · rw [if_neg (by linarith)]; exact Or.inl t0
        · rw [if_pos ha', w.1.1, w.1.2]; exact ⟨t0, by linarith⟩
        · rw [if_neg (by linarith)]; exact Or.inr t1
      · exact hcut a b aw0 ae1 bw1 be0 ha' hb'
  · have ha' := not_le.mp ha
    simp only [if_neg ha]
    by_cases hb : b.west ≤ b.east
    · have hb' := lt_of_le_of_ne hb bn
      rw [if_neg (show ¬ ((a.west = -180 ∧ a.east = 180) ∧ Cross b) from fun c => not_lt.mpr hb c.2.1), if_pos hb]
      split_ifs with w
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases w.2.2 with c | c <;> obtain ⟨t, t0, t1⟩ := mid _ _ c <;> refine ⟨t, by linarith, by linarith, ?_, ?_⟩ <;> unfold Inner
        · rw [if_neg (by linarith)]; exact Or.inl t0
        · rw [if_pos hb', w.1.1, w.1.2]; exact ⟨by linarith, t1⟩
        · rw [if_neg (by linarith)]; exact Or.inr t1
        · rw [if_pos hb', w.1.1, w.1.2]; exact ⟨t0, by linarith⟩
      · rw [hcut b a bw0 be1 aw1 ae0 hb' ha']
        exact ⟨fun ⟨t, t0, t1, t2, t3⟩ => ⟨t, t0, t1, t3, t2⟩, fun ⟨t, t0, t1, t2, t3⟩ => ⟨t, t0, t1, t3, t2⟩⟩
    · have hb' := not_le.mp hb
      have full (x : BoundingBox ℝ) (h : x.east < x.west) : ¬ (x.west = -180 ∧ x.east = 180) := by rintro ⟨h1, h2⟩; linarith
      rw [if_neg (fun c => full a ha' c.1), if_neg (fun c => full b hb' c.1), if_neg hb]
      have hs : (around a b).isSome = true ↔ (max a.west b.west < 180 ∨ min a.east b.east > -180) ∨ min a.west b.west < max a.east b.east := by
        unfold around
        split_ifs with h1 h2
        · exact ⟨fun _ => Or.inl h1, fun _ => rfl⟩
        · exact ⟨fun _ => Or.inr h2, fun _ => rfl⟩
        · exact ⟨fun k => (Bool.false_ne_true k).elim, fun k => (k.elim h1 h2).elim⟩
      rw [hs]
      unfold Inner
      simp only [if_neg (not_lt.mpr ha'.le), if_neg (not_lt.mpr hb'.le)]
      constructor
      · rintro ((h | h) | h)
        · obtain ⟨t, t0, t1⟩ := mid _ _ h
          rw [max_lt_iff] at t0
          exact ⟨t, by linarith [t0.1], t1, Or.inl t0.1, Or.inl t0.2⟩
        · obtain ⟨t, t0, t1⟩ := mid _ _ h
          rw [lt_min_iff] at t1
          exact ⟨t, t0, by linarith [t1.1], Or.inr t1.1, Or.inr t1.2⟩
        · obtain ⟨t, t0, t1⟩ := mid _ _ h
          rw [min_lt_iff] at t0; rw [lt_max_iff] at t1
          rcases t0 with t0 | t0 <;> rcases t1 with t1 | t1
          · linarith
          · exact ⟨t, by linarith, by linarith, Or.inl t0, Or.inr t1⟩
          · exact ⟨t, by linarith, by linarith, Or.inr t1, Or.inl t0⟩
          · linarith
      · rintro ⟨t, t0, t1, h1, h2⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (Or.inl (max_lt (by linarith) (by linarith)))
        · exact Or.inr (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
        · exact Or.inr (lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (by linarith) (le_max_left _ _)))
        · exact Or.inl (Or.inr (lt_min (by linarith) (by linarith)))

/-- Two boxes that only touch along the antimeridian do not intersect, one written with an east bound of -180 and the other with a west bound of 180, or
the first with 180 and the second with -180. -/
theorem intersects_seam (w e s n : ℝ) (w0 : -180 ≤ w) (w1 : w < 180) (e0 : -180 < e) (e1 : e ≤ 180) (ew : e < w) (sn : s ≤ n) :
    (BoundingBox.mk w s (-180) n).overlap ⟨180, s, e, n⟩ = none ∧
      (BoundingBox.mk w s (-180) n).intersects ⟨180, s, e, n⟩ = false ∧ (BoundingBox.mk w s 180 n).intersects ⟨-180, s, e, n⟩ = false := by
  have va : Valid ⟨w, s, -180, n⟩ := ⟨w0, w1.le, by norm_num, by norm_num, by linarith, sn⟩
  have vb : Valid ⟨180, s, e, n⟩ := ⟨by norm_num, by norm_num, e0.le, e1, by linarith, sn⟩
  have h1 : (BoundingBox.mk w s (-180) n).intersects ⟨180, s, e, n⟩ = false := by
    rw [Bool.eq_false_iff, ne_eq, intersects_iff_points _ _ va vb]
    rintro ⟨-, t, t0, t1, h1, h2⟩
    unfold Inner at h1 h2
    rw [if_neg (by simp only; linarith)] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only at h1 h2 <;> linarith
  refine ⟨?_, h1, ?_⟩
  · rw [intersects_iff_overlap] at h1
    simpa using h1
  · rw [Bool.eq_false_iff, ne_eq, intersects_iff_points _ _ ⟨w0, w1.le, by norm_num, by norm_num, by linarith, sn⟩ ⟨by norm_num, by norm_num, e0.le, e1, by linarith, sn⟩]
    rintro ⟨-, t, t0, t1, h1, h2⟩
    unfold Inner at h1 h2
    rw [if_pos (by simp only; linarith)] at h1 h2
    simp only at h1 h2
    linarith [h1.1, h2.2]

end ProjModel.Gen.iso19111.model.BoundingBox
