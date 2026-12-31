import ProjProofs.LemmasC
import ProjModel.Gen.projsync

/-! # `projsync --bbox`: the files found are those that share a place of the earth with the window -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Bbox

open Gen.projsync LotC

/-- The places strictly inside a box of longitudes, from `west` eastwards to `east`, and latitudes: a longitude counts whatever turn it is written with. -/
def x4_inside (west south east north : ℝ) : Set (ℝ × ℝ) := {p | (∃ k : ℤ, west < p.1 + 360 * k ∧ p.1 + 360 * k < east) ∧ south < p.2 ∧ p.2 < north}

/-- The same with the edges. -/
def x4_with_edges (west south east north : ℝ) : Set (ℝ × ℝ) := {p | (∃ k : ℤ, west ≤ p.1 + 360 * k ∧ p.1 + 360 * k ≤ east) ∧ south ≤ p.2 ∧ p.2 ≤ north}

/-- The eastern side of a window that the user gives from `west` to `east`: over the antimeridian when `east` is the smaller one. -/
noncomputable def x4_east (west east : ℝ) : ℝ := if east < west then east + 360 else east

theorem x4_new (west south east north : ℝ) (w : -180 < west ∧ west < 180) (e : -180 < east ∧ east < 180) : Bbox.new west south east north = ⟨west, south, x4_east west east, north⟩ := by
  unfold Bbox.new x4_east
  dsimp only
  have c1 : ¬ (west > 180.0 ∧ east > west) := by norm_num; intro h; linarith
  have c2 : ¬ (west < -180.0 ∧ east > west) := by norm_num; intro h; linarith
  rw [if_neg c1, if_neg c2]
  have a : |west| < 180 ∧ |east| < 180 := ⟨abs_lt.mpr w, abs_lt.mpr e⟩
  by_cases h : east < west
  · rw [if_pos h, if_pos]
    · simp only [num_add]; norm_num
    · simp only [num_abs, num_lt]; norm_num; exact ⟨a, h⟩
  · rw [if_neg h, if_neg (fun k => h k.2)]; rfl

/-- The answer for a file with a box, as a question about the three turns. -/
theorem x4_turns (q : Query ℝ) (b : Bbox ℝ) (hb : q.bbox = some b) (ha : q.all = false) (w s e n : ℝ) :
    bbox_matches (.Bounds w s e n) q = true ↔ ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧
      match q.spatial_test with
      | .Intersects => b.west < e + 360 * k ∧ w + 360 * k < b.east ∧ b.south < n ∧ s < b.north
      | .Contains => b.west ≤ w + 360 * k ∧ b.south ≤ s ∧ e + 360 * k ≤ b.east ∧ n ≤ b.north := by
  have three : ∀ P : ℤ → Prop, (∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ P k) ↔ P 0 ∨ P (-1) ∨ P 1 := by
    intro P
    constructor
    · rintro ⟨k, h0, h1, h⟩
      rcases (show k = 0 ∨ k = -1 ∨ k = 1 by omega) with rfl | rfl | rfl
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact ⟨0, by omega, by omega, h⟩
      · exact ⟨-1, by omega, by omega, h⟩
      · exact ⟨1, by omega, by omega, h⟩
  rw [three]
  unfold bbox_matches
  simp only [hb, ha, Option.isNone_some, Bool.false_eq_true, not_false_eq_true, and_false, if_false]
  cases q.spatial_test <;>
    simp [Id.run, zero_lit, num_lt, num_le, num_ge, num_add, and_assoc, show (-360.0 : ℝ) = -360 by norm_num, show (360.0 : ℝ) = 360 by norm_num]

theorem x4_window (west east : ℝ) (w : -180 < west ∧ west < 180) (e : -180 < east ∧ east < 180) (d : west ≠ east) : west < x4_east west east ∧ x4_east west east < 540 ∧ x4_east west east < west + 360 := by
  unfold x4_east
  split_ifs with h
  · exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨lt_of_le_of_ne (not_lt.mp h) d, by linarith, by linarith⟩

/-- `--bbox` with the default test: a file with a box is found exactly when some place of the earth is strictly inside both this box and the window, on either
side of the antimeridian and whatever the turn the longitudes of the file are written with. -/
theorem x4_intersects (q : Query ℝ) (west south east north w s e n : ℝ) (hb : q.bbox = some (Bbox.new west south east north)) (ha : q.all = false) (ht : q.spatial_test = .Intersects)
    (hw : -180 < west ∧ west < 180) (he : -180 < east ∧ east < 180) (d : west ≠ east) (hs : south < north) (gw : -180 ≤ w ∧ w ≤ 180) (ge : w < e ∧ e ≤ w + 360) (gs : s < n) :
    bbox_matches (.Bounds w s e n) q = true ↔ (x4_inside west south (x4_east west east) north ∩ x4_inside w s e n).Nonempty := by
  obtain ⟨b1, b2, b3⟩ := x4_window west east hw he d
  rw [x4_new west south east north hw he] at hb
  rw [x4_turns q _ hb ha, ht]
  dsimp only
  generalize x4_east west east = be at *
  constructor
  · rintro ⟨k, -, -, h1, h2, h3, h4⟩
    have ll : max west (w + 360 * k) < min be (e + 360 * k) := max_lt (lt_min b1 h1) (lt_min h2 (by linarith [ge.1]))
    have pp : max south s < min north n := max_lt (lt_min hs h3) (lt_min h4 gs)
    obtain ⟨x, x1, x2⟩ := exists_between ll
    obtain ⟨y, y1, y2⟩ := exists_between pp
    obtain ⟨x3, x4⟩ := max_lt_iff.mp x1
    obtain ⟨x5, x6⟩ := lt_min_iff.mp x2
    obtain ⟨y3, y4⟩ := max_lt_iff.mp y1
    obtain ⟨y5, y6⟩ := lt_min_iff.mp y2
    refine ⟨(x, y), ⟨⟨0, ?_, ?_⟩, y3, y5⟩, ⟨-k, ?_, ?_⟩, y4, y6⟩ <;> dsimp only <;> push_cast <;> linarith
  · rintro ⟨⟨x, y⟩, ⟨⟨a, a1, a2⟩, y1, y2⟩, ⟨b, c1, c2⟩, y3, y4⟩
    dsimp only at *
    have h1 : west < e + 360 * ((a - b : ℤ) : ℝ) := by push_cast; linarith
    have h2 : w + 360 * ((a - b : ℤ) : ℝ) < be := by push_cast; linarith
    have k0 : (-2 : ℝ) < ((a - b : ℤ) : ℝ) := by linarith [gw.2, ge.2, hw.1]
    have k1 : ((a - b : ℤ) : ℝ) < 2 := by linarith [gw.1]
    have k0 : (-2 : ℤ) < a - b := by exact_mod_cast k0
    have k1 : a - b < 2 := by exact_mod_cast k1
    exact ⟨a - b, by omega, by omega, h1, h2, by linarith, by linarith⟩

/-- `--spatial-test contains`: a file with a box is found exactly when every place of this box, edges included, is a place of the window. -/
theorem x4_contains (q : Query ℝ) (west south east north w s e n : ℝ) (hb : q.bbox = some (Bbox.new west south east north)) (ha : q.all = false) (ht : q.spatial_test = .Contains)
    (hw : -180 < west ∧ west < 180) (he : -180 < east ∧ east < 180) (d : west ≠ east) (gw : -180 ≤ w ∧ w ≤ 180) (ge : w ≤ e) (gs : s ≤ n) :
    bbox_matches (.Bounds w s e n) q = true ↔ x4_with_edges w s e n ⊆ x4_with_edges west south (x4_east west east) north := by
  obtain ⟨b1, b2, b3⟩ := x4_window west east hw he d
  rw [x4_new west south east north hw he] at hb
  rw [x4_turns q _ hb ha, ht]
  dsimp only
  generalize x4_east west east = be at *
  constructor
  · rintro ⟨k, -, -, h1, h2, h3, h4⟩ ⟨x, y⟩ ⟨⟨j, j1, j2⟩, y1, y2⟩
    dsimp only at *
    exact ⟨⟨j + k, by push_cast; linarith, by push_cast; linarith⟩, by dsimp only; linarith, by dsimp only; linarith⟩
  · intro sub
    obtain ⟨⟨k, k1, k2⟩, l1, -⟩ := sub (show (w, s) ∈ x4_with_edges w s e n from ⟨⟨0, by simp, by simpa using ge⟩, le_refl _, gs⟩)
    obtain ⟨-, -, l2⟩ := sub (show (w, n) ∈ x4_with_edges w s e n from ⟨⟨0, by simp, by simpa using ge⟩, gs, le_refl _⟩)
    dsimp only at *
    have k0 : (-1 : ℝ) < k := by linarith [gw.2, hw.1]
    have k3 : (k : ℝ) < 2 := by linarith [gw.1]
    have k0 : (-1 : ℤ) < k := by exact_mod_cast k0
    have k3 : k < 2 := by exact_mod_cast k3
    refine ⟨k, by omega, by omega, k1, l1, ?_, l2⟩
    by_contra c
    rw [not_le] at c
    obtain ⟨x, x1, x2⟩ := exists_between (lt_min c (show be < west + 360 by linarith))
    obtain ⟨x3, x4⟩ := lt_min_iff.mp x2
    obtain ⟨⟨j, j1, j2⟩, -, -⟩ := sub (show (x, s) ∈ x4_with_edges w s e n from ⟨⟨-k, by dsimp only; push_cast; linarith, by dsimp only; push_cast; linarith⟩, le_refl _, gs⟩)
    dsimp only at j1 j2
    have j3 : (j : ℝ) < 0 := by linarith
    have j3 : j ≤ -1 := by have : j < 0 := by exact_mod_cast j3
                           omega
    have j3 : (j : ℝ) ≤ -1 := by exact_mod_cast j3
    linarith

end ProjModel.X4Bbox
