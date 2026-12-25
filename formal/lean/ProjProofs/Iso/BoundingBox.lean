import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s00

/-! # `iso19111::model::BoundingBox`: inclusion and area

`overlap` and `intersects` call themselves: the model holds them as `partial`, so no theorem can open them. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model.BoundingBox

open LotC

/-- The point is in the box; a box whose west bound is east of its east bound goes over the antimeridian. -/
def Holds (b : BoundingBox ℝ) (lon lat : ℝ) : Prop :=
  b.south ≤ lat ∧ lat ≤ b.north ∧ if b.west < b.east then b.west ≤ lon ∧ lon ≤ b.east else b.west ≤ lon ∨ lon ≤ b.east

/-- Bounds in degrees, and a box that is not flat in longitude. -/
structure Valid (b : BoundingBox ℝ) : Prop where
  w0 : -180 ≤ b.west
  w1 : b.west ≤ 180
  e0 : -180 ≤ b.east
  e1 : b.east ≤ 180
  ne : b.west ≠ b.east
  sn : b.south ≤ b.north

theorem contains_eq (a b : BoundingBox ℝ) : a.contains b = true ↔ (a.south ≤ b.south ∧ b.north ≤ a.north) ∧
    (if a.west = -180 ∧ a.east = 180 then b.west ≠ b.east else if b.west = -180 ∧ b.east = 180 then False else
      if a.west < a.east then b.west < b.east ∧ a.west ≤ b.west ∧ b.east ≤ a.east else
      if b.west < b.east then a.west ≤ b.west ∨ b.east ≤ a.east else a.west ≤ b.west ∧ b.east ≤ a.east) := by
  unfold contains
  simp only [id_run, id_pure, num_le, num_ge, num_lt, num_eq, show (180.0 : ℝ) = 180 by norm_num, num_neg]
  by_cases h : a.south ≤ b.south ∧ b.north ≤ a.north
  · rw [if_neg (not_not.mpr h)]
    simp only [h, true_and]
    split_ifs <;> simp_all [and_assoc]
  · rw [if_pos h]; simp [h]

/-- `contains` says yes exactly when every point of the other box is in this one, over the antimeridian or not. -/
theorem contains_iff (a b : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) :
    a.contains b = true ↔ ∀ lon lat, -180 ≤ lon → lon ≤ 180 → Holds b lon lat → Holds a lon lat := by
  obtain ⟨aw0, aw1, ae0, ae1, an, asn⟩ := ha
  obtain ⟨bw0, bw1, be0, be1, bn, bsn⟩ := hb
  rw [contains_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ lon lat l0 l1 ⟨p1, p2, p3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    split_ifs at h3 p3 ⊢ with c1 c2 c3 c4 c5
    all_goals first
      | (constructor <;> linarith)
      | (rcases h3 with h | h <;> [left; right] <;> linarith [p3.1, p3.2])
      | (rcases p3 with p | p <;> [left; right] <;> linarith [h3.1, h3.2])
  · intro h
    have inB : Holds b b.west b.south ∧ Holds b b.west b.north ∧ Holds b b.east b.south := by
      refine ⟨⟨le_refl _, bsn, ?_⟩, ⟨bsn, le_refl _, ?_⟩, ⟨le_refl _, bsn, ?_⟩⟩ <;> split_ifs with c
      · exact ⟨le_refl _, c.le⟩
      · exact Or.inl (le_refl _)
      · exact ⟨le_refl _, c.le⟩
      · exact Or.inl (le_refl _)
      · exact ⟨c.le, le_refl _⟩
      · exact Or.inr (le_refl _)
    have q1 := h _ _ bw0 bw1 inB.1
    have q2 := h _ _ bw0 bw1 inB.2.1
    have q3 := h _ _ be0 be1 inB.2.2
    refine ⟨⟨q1.1, q2.2.1⟩, ?_⟩
    have r1 := q1.2.2
    have r3 := q3.2.2
    by_cases c1 : a.west = -180 ∧ a.east = 180
    · rw [if_pos c1]; exact bn
    rw [if_neg c1]
    by_cases ca : a.west < a.east
    · rw [if_pos ca] at r1 r3 ⊢
      by_cases cb : b.west < b.east
      · rw [if_neg (fun c => c1 ⟨by linarith [r1.1, c.1], by linarith [r3.2, c.2]⟩)]
        exact ⟨cb, r1.1, r3.2⟩
      · -- over the antimeridian: both ends of the map are in `b`, so `a` is the world
        exfalso
        have e1 := (h 180 b.south (by norm_num) (le_refl _) ⟨le_refl _, bsn, by rw [if_neg cb]; exact Or.inl bw1⟩).2.2
        have e2 := (h (-180) b.south (le_refl _) (by norm_num) ⟨le_refl _, bsn, by rw [if_neg cb]; exact Or.inr be0⟩).2.2
        rw [if_pos ca] at e1 e2
        exact c1 ⟨by linarith [e2.1], by linarith [e1.2]⟩
    · have ca' : a.east < a.west := lt_of_le_of_ne (not_lt.mp ca) (Ne.symm an)
      rw [if_neg ca] at r1 r3 ⊢
      by_cases cb : b.west < b.east
      · -- the middle of the gap of `a` is not in `b`
        have gap : ¬ (b.west ≤ (a.west + a.east) / 2 ∧ (a.west + a.east) / 2 ≤ b.east) := by
          intro g
          have := (h ((a.west + a.east) / 2) b.south (by linarith) (by linarith) ⟨le_refl _, bsn, by rw [if_pos cb]; exact g⟩).2.2
          rw [if_neg ca] at this
          rcases this with t | t <;> linarith
        rw [if_neg (fun c => gap ⟨by linarith [c.1], by linarith [c.2]⟩), if_pos cb]
        rcases r1 with r | r
        · exact Or.inl r
        · rcases r3 with s | s
          · exact absurd ⟨by linarith, by linarith⟩ gap
          · exact Or.inr s
      · have cb' : b.east < b.west := lt_of_le_of_ne (not_lt.mp cb) (Ne.symm bn)
        rw [if_neg (fun c => cb (by rw [c.1, c.2]; norm_num)), if_neg cb]
        have gap (t : ℝ) (t0 : a.east < t) (t1 : t < a.west) : ¬ (b.west ≤ t ∨ t ≤ b.east) := by
          intro g
          have := (h t b.south (by linarith) (by linarith) ⟨le_refl _, bsn, by rw [if_neg cb]; exact g⟩).2.2
          rw [if_neg ca] at this
          rcases this with u | u <;> linarith
        constructor
        · by_contra c
          have := gap ((max b.west a.east + a.west) / 2) (by have := le_max_right b.west a.east; linarith)
            (by have := max_lt (not_le.mp c) ca'; linarith)
          exact this (Or.inl (by have := le_max_left b.west a.east; linarith [not_le.mp c]))
        · by_contra c
          have := gap ((a.east + min b.east a.west) / 2) (by have := lt_min (not_le.mp c) ca'; linarith)
            (by have := min_le_right b.east a.west; linarith)
          exact this (Or.inr (by have := min_le_left b.east a.west; linarith [not_le.mp c]))

theorem contains_refl (a : BoundingBox ℝ) : a.contains a = true := by
  rw [contains_eq]
  refine ⟨⟨le_refl _, le_refl _⟩, ?_⟩
  split_ifs with h c
  · rw [h.1, h.2]; norm_num
  · exact ⟨c, le_refl _, le_refl _⟩
  · exact ⟨le_refl _, le_refl _⟩

theorem contains_trans (a b c : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) (hc : Valid c) (h1 : a.contains b = true)
    (h2 : b.contains c = true) : a.contains c = true := by
  rw [contains_iff _ _ ha hb] at h1
  rw [contains_iff _ _ hb hc] at h2
  rw [contains_iff _ _ ha hc]
  exact fun lon lat l0 l1 h => h1 lon lat l0 l1 (h2 lon lat l0 l1 h)

/-- A box in another one has the smaller area: the sort of the operations by area puts the wider extent first. -/
theorem pseudo_area_mono (a b : BoundingBox ℝ) (ha : Valid a) (hb : Valid b) (s0 : -90 ≤ a.south) (n1 : a.north ≤ 90)
    (h : a.contains b = true) : 0 ≤ b.pseudo_area ∧ b.pseudo_area ≤ a.pseudo_area := by
  obtain ⟨aw0, aw1, ae0, ae1, an, asn⟩ := ha
  obtain ⟨bw0, bw1, be0, be1, bn, bsn⟩ := hb
  rw [contains_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have wide (c : BoundingBox ℝ) : c.pseudo_area = ((if c.east < c.west then c.east + 360 else c.east) - c.west) *
      (Real.sin (c.north * (Real.pi / 180)) - Real.sin (c.south * (Real.pi / 180))) := by
    unfold pseudo_area
    simp only [id_run, id_pure, num_gt, num_add, num_sub, num_mul, num_sin, Rs.toRadians, num_div, num_pi]
    norm_num
    split_ifs <;> rfl
  have hp := Real.pi_pos
  have mono (x y : ℝ) (x0 : -90 ≤ x) (xy : x ≤ y) (y1 : y ≤ 90) : Real.sin (x * (Real.pi / 180)) ≤ Real.sin (y * (Real.pi / 180)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  have m1 := mono b.south b.north (by linarith) bsn (by linarith)
  have m2 := mono a.south b.south s0 h1 (by linarith)
  have m3 := mono b.north a.north (by linarith) h2 n1
  have w0 : 0 ≤ (if b.east < b.west then b.east + 360 else b.east) - b.west := by split_ifs <;> linarith
  have w1 : (if b.east < b.west then b.east + 360 else b.east) - b.west ≤ (if a.east < a.west then a.east + 360 else a.east) - a.west := by
    by_cases world : a.west = -180 ∧ a.east = 180
    · split_ifs <;> linarith [world.1, world.2]
    rw [if_neg world] at h3
    split_ifs at h3 ⊢ <;> first
      | linarith
      | exact absurd (le_antisymm (by linarith) (by linarith)) an
      | (rcases h3 with h | h <;> linarith)
  rw [wide, wide]
  exact ⟨mul_nonneg w0 (by linarith), mul_le_mul w1 (by linarith) (by linarith) (by linarith)⟩

/-- `create` keeps the bounds that it is given when the box is not flat, and refuses a south bound above the north one. -/
theorem create_spec (w s e n : ℝ) (hw : w ≠ e) (hs : s ≠ n) :
    (s < n → create w s e n = .ok ⟨w, s, e, n⟩) ∧ (n < s → ∃ m, create w s e n = .error m) := by
  unfold create
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, num_gt, num_eq, hw, hs, except_pure, except_throw, BoundingBox.new]
  exact ⟨fun h => by rw [if_neg (not_lt.mpr h.le)], fun h => ⟨_, by rw [if_pos h]; rfl⟩⟩

/-- When one extent holds the other, the common extent is the smaller of the two, unchanged. -/
theorem extent_intersection_of_contains (a b : BoundingBox ℝ) (h : a.contains b = true) :
    a.extent_intersection b = some b ∧ (b.contains a = true → a.extent_intersection b = some b ∧ b.extent_intersection a = some a) ∧
      (b.contains a = false → b.extent_intersection a = some b) := by
  have e (a b : BoundingBox ℝ) (h : a.contains b = true) : a.extent_intersection b = some b := by
    unfold extent_intersection; simp only [h, if_true]; rfl
  refine ⟨e a b h, fun h' => ⟨e a b h, e b a h'⟩, fun h' => ?_⟩
  unfold extent_intersection
  simp only [h, h', Bool.false_eq_true, if_false, if_true]; rfl

end ProjModel.Gen.iso19111.model.BoundingBox
