import ProjProofs.Iso.Alternatives

/-! # `iso19111::alternatives`: longitudes and boxes of the choice -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

theorem remainder_spec (x : ℝ) : (∃ k : ℤ, remainder_longitude x = x - 360 * k) ∧
    (-180 ≤ x → remainder_longitude x ∈ Set.Ico (-180 : ℝ) 180) ∧
    (x < -180 → remainder_longitude x ∈ Set.Ioc (-540 : ℝ) (-180)) := by
  have e : remainder_longitude x = Num.rem (x + 180) 360 - 180 := by
    unfold remainder_longitude; norm_num
  obtain ⟨⟨k, hk⟩, hb, h0, h1⟩ := rem_spec (x + 180) 360 (by norm_num)
  rw [abs_lt] at hb
  refine ⟨⟨k, by rw [e, hk]; ring⟩, fun h => ?_, fun h => ?_⟩
  · have := h0 (by linarith)
    rw [e]; constructor <;> linarith [hb.2]
  · have := h1 (by linarith)
    rw [e]; constructor <;> linarith [hb.1]

theorem normalize_eq (x : ℝ) : normalize_longitude x =
    if 180 < x then (if 180 < x - 360 then remainder_longitude (x - 360) else x - 360)
    else if x < -180 then (if x + 360 < -180 then remainder_longitude (x + 360) else x + 360) else x := by
  unfold normalize_longitude
  simp only [id_run, id_pure, num_gt, num_lt, num_sub, num_add, num_neg,
    show (180.0 : ℝ) = 180 by norm_num, show (360.0 : ℝ) = 360 by norm_num]


/-- The normalised longitude is the same meridian: it differs by whole turns. -/
theorem normalize_turns (x : ℝ) : ∃ k : ℤ, normalize_longitude x = x - 360 * k := by
  rw [normalize_eq]
  split_ifs
  · obtain ⟨k, hk⟩ := (remainder_spec (x - 360)).1
    exact ⟨k + 1, by rw [hk]; push_cast; ring⟩
  · exact ⟨1, by norm_num⟩
  · obtain ⟨k, hk⟩ := (remainder_spec (x + 360)).1
    exact ⟨k - 1, by rw [hk]; push_cast; ring⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨0, by simp⟩

/-- From -540 degrees up, the answer is in [-180, 180]. -/
theorem normalize_range (x : ℝ) (h : -540 ≤ x) : -180 ≤ normalize_longitude x ∧ normalize_longitude x ≤ 180 := by
  rw [normalize_eq]
  split_ifs with a b c d
  · have := (remainder_spec (x - 360)).2.1 (by linarith)
    exact ⟨this.1, this.2.le⟩
  · exact ⟨by linarith, by linarith⟩
  · linarith
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- A longitude already in [-180, 180] is not moved: both antimeridians keep their sign. -/
theorem normalize_id (x : ℝ) (h1 : -180 ≤ x) (h2 : x ≤ 180) : normalize_longitude x = x := by
  rw [normalize_eq, if_neg (by linarith), if_neg (by linarith)]

/-- Below -540 degrees the answer can stay out of [-180, 180] (the code of PROJ does the same). -/
theorem normalize_far_west : normalize_longitude (-1000 : ℝ) = -280 := by
  have e : remainder_longitude (-640 : ℝ) = -280 := by
    have e : remainder_longitude (-640 : ℝ) = Num.rem (-460) 360 - 180 := by
      unfold remainder_longitude; norm_num
    have r : Num.rem (-460 : ℝ) 360 = -460 - 360 * Real'.trunc (-460 / 360) := rfl
    have t : Real'.trunc (-460 / 360 : ℝ) = -1 := by
      unfold Real'.trunc
      rw [if_neg (by norm_num)]
      have : ⌈(-460 / 360 : ℝ)⌉ = -1 := by rw [Int.ceil_eq_iff]; norm_num
      rw [this]; norm_num
    rw [e, r, t]; norm_num
  rw [normalize_eq, if_neg (by norm_num), if_pos (by norm_num), if_pos (by norm_num),
    show (-1000 : ℝ) + 360 = -640 by norm_num, e]

/-- With source coordinates read directly, a point is covered exactly when it is in the box, or in it after its
longitude is normalised, in an order of axes the box admits. -/
theorem covers_plain_iff (b : Bounds ℝ) (o : DegreeOrder) (x y : ℝ) :
    Alternatives.covers b o (some (x, y)) (.Plain : SourceAxes ℝ) = true ↔
      (b.min_x ≤ x ∧ x ≤ b.max_x ∧ b.min_y ≤ y ∧ y ≤ b.max_y) ∨
      (o.lon_lat = true ∧ b.min_y ≤ y ∧ y ≤ b.max_y ∧ b.min_x ≤ normalize_longitude x ∧ normalize_longitude x ≤ b.max_x) ∨
      (o.lat_lon = true ∧ b.min_x ≤ x ∧ x ≤ b.max_x ∧ b.min_y ≤ normalize_longitude y ∧ normalize_longitude y ≤ b.max_y) := by
  unfold Alternatives.covers inside
  simp only [Bool.false_eq_true, if_false, id_run, id_pure, num_ge, num_le, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with c d
  · simp only [true_iff]; exact Or.inl ⟨c.1.1.1, c.1.1.2, c.1.2, c.2⟩
  · simp only [true_iff]; exact Or.inr (Or.inl ⟨d.1.1.1.1, d.1.1.1.2, d.1.1.2, d.1.2, d.2⟩)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, num_ge, num_le]
    constructor
    · rintro ⟨⟨⟨⟨a, b'⟩, c'⟩, d'⟩, e⟩
      exact Or.inr (Or.inr ⟨a, b', c', d', e⟩)
    · rintro (⟨a, b', c', e⟩ | ⟨a, b', c', d', e⟩ | ⟨a, b', c', d', e⟩)
      · exact absurd ⟨⟨⟨a, b'⟩, c'⟩, e⟩ c
      · exact absurd ⟨⟨⟨⟨a, b'⟩, c'⟩, d'⟩, e⟩ d
      · exact ⟨⟨⟨⟨a, b'⟩, c'⟩, d'⟩, e⟩

/-- Without a point to test, a box is never covered when the coordinates are read directly. -/
theorem covers_plain_none (b : Bounds ℝ) (o : DegreeOrder) : Alternatives.covers b o none (.Plain : SourceAxes ℝ) = false := by
  unfold Alternatives.covers
  simp

/-- From geocentric coordinates, a point is covered exactly when the box is the whole world or holds its longitude and
latitude: no longitude is normalised, and a point that did not convert is only in the world box. -/
theorem covers_geocentric_iff (b : Bounds ℝ) (o : DegreeOrder) (p : Option (ℝ × ℝ)) (op : Gen.engine.Operation ℝ) :
    Alternatives.covers b o p (.Geocentric op) = true ↔
      (b.min_x = -180 ∧ b.min_y = -90 ∧ b.max_x = 180 ∧ b.max_y = 90) ∨
        ∃ x y, p = some (x, y) ∧ b.min_x ≤ x ∧ x ≤ b.max_x ∧ b.min_y ≤ y ∧ y ≤ b.max_y := by
  have h180 : (180.0 : ℝ) = 180 := by norm_num
  have h90 : (90.0 : ℝ) = 90 := by norm_num
  have eqn : ∀ a b : ℝ, Num.eq a b ↔ a = b := fun _ _ => Iff.rfl
  unfold Alternatives.covers inside
  rcases p with _ | ⟨x, y⟩ <;>
    simp [h180, h90, eqn, and_assoc]

/-- A new list of candidates has chosen none, carries no failure, and its warning is pending only under `Warn`. -/
theorem new_state (items : Array (Item ℝ)) (g : Option (Gen.network.GridContext ℝ)) (p : BestPolicy) (s t : SourceAxes ℝ)
    (f : FirstAxis) : (Alternatives.new items g p s t f).current_index = none ∧
      (Alternatives.new items g p s t f).current_item = none ∧
      (Alternatives.new items g p s t f).save_state.last_failure = none ∧
      ((Alternatives.new items g p s t f).warn = true ↔ p = .Warn) := by
  have h : (Alternatives.new items g p s t f).current_index = none := by
    unfold Alternatives.new Alternatives.current_index NO_CURRENT
    simp
  refine ⟨h, ?_, rfl, by simp [Alternatives.new]⟩
  unfold Alternatives.current_item
  rw [h]; rfl

end ProjModel.Gen.iso19111.alternatives
