import ProjProofs.LemmasC
import ProjModel.Gen.proj.s18

/-! # `Proj`: one point under its two names, and the bounds of a box in the plane -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U8Proj

open ProjModel LotC Gen.engine Gen.proj

variable {α : Type} [Num α]

/-- What the transform of an object answers for a point at height 0 and time 0; a CRS alone has none. -/
def u8_raw (self : Proj α) (x y : α) (way : Direction) : Option (Except TransformError (Coord α)) :=
  match self.body with
  | .Single => none
  | .Native op => some (match way with | .Forward => op.forward ⟨x, y, 0.0, 0.0⟩ | .Inverse => op.inverse ⟨x, y, 0.0, 0.0⟩)
  | .Iso pipeline => some (pipeline.map ⟨x, y, 0.0, 0.0⟩ way)

private theorem u8_point (self : Proj α) (x y : α) (way : Direction) (report : Report) :
    self.map_point x y way report = match u8_raw self x y way with
      | none => .error .NotATransform
      | some (.ok c) => .ok (c.x, c.y)
      | some (.error e) => .error (Proj.facade_error (α := α) e report) := by
  unfold Proj.map_point Proj.map_f64 Proj.map_xyz Proj.map_xyzt u8_raw
  cases self.body with
  | Single => rfl
  | Native op =>
    cases way
    · simp only [bind, Except.bind, pure, Except.pure]
      cases op.forward ⟨x, y, 0.0, 0.0⟩ <;> rfl
    · simp only [bind, Except.bind, pure, Except.pure]
      cases op.inverse ⟨x, y, 0.0, 0.0⟩ <;> rfl
  | Iso pipeline =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases pipeline.map ⟨x, y, 0.0, 0.0⟩ way <;> rfl

private theorem u8_facade (e : TransformError) :
    (Proj.facade_error (α := α) e .Projection = .Network ∧ Proj.facade_error (α := α) e .Conversion = .Network ∧ e = .NetworkUnavailable) ∨
    (e ≠ .NetworkUnavailable ∧ ∃ m, Proj.facade_error (α := α) e .Projection = .Projection m ∧ Proj.facade_error (α := α) e .Conversion = .Conversion m) := by
  unfold Proj.facade_error
  simp only [id_run, id_pure]
  by_cases h : e = .NetworkUnavailable
  · rw [ite_eq_left h, ite_eq_left h]; exact Or.inl ⟨rfl, rfl, h⟩
  · rw [ite_eq_right h, ite_eq_right h]; exact Or.inr ⟨h, _, rfl, rfl⟩

/-- `convert` and `project` give the same point: `convert` answers exactly when `project` forward does, with the same numbers. When the point is
refused, both say why in the same words, one as a conversion and the other as a projection; they say `NotATransform` exactly for a CRS alone, and
`Network` exactly when the transform lacked the network. -/
theorem u8_convert_project (self : Proj α) (p q : α × α) (m : String) :
    (self.convert p = .ok q ↔ self.project p false = .ok q) ∧
    (self.convert p = .error (.Conversion m) ↔ self.project p false = .error (.Projection m)) ∧
    (∀ inverse, self.project p inverse = .error .NotATransform ↔ self.body = .Single) ∧
    (∀ inverse, self.project p inverse = .error .Network ↔
      u8_raw self p.1 p.2 (if inverse = true then .Inverse else .Forward) = some (.error .NetworkUnavailable)) ∧
    (∀ inverse, self.project p inverse = .ok q ↔
      ∃ c, u8_raw self p.1 p.2 (if inverse = true then .Inverse else .Forward) = some (.ok c) ∧ q = (c.x, c.y)) := by
  have hc : self.convert p = self.map_point p.1 p.2 .Forward .Conversion := by
    unfold Proj.convert
    simp only [bind, Except.bind, pure, Except.pure]
    cases self.map_point p.1 p.2 .Forward .Conversion <;> rfl
  have hp : ∀ inverse, self.project p inverse = self.map_point p.1 p.2 (if inverse = true then .Inverse else .Forward) .Projection := by
    intro inverse
    unfold Proj.project
    simp only [bind, Except.bind, pure, Except.pure]
    cases self.map_point p.1 p.2 (if inverse = true then .Inverse else .Forward) .Projection <;> rfl
  have none_iff : ∀ way, u8_raw self p.1 p.2 way = none ↔ self.body = .Single := by
    intro way; unfold u8_raw
    cases self.body <;> simp
  refine ⟨?_, ?_, fun inverse => ?_, fun inverse => ?_, fun inverse => ?_⟩
  · rw [hc, hp, u8_point, u8_point]
    simp only [Bool.false_eq_true, ite_false]
    cases u8_raw self p.1 p.2 .Forward with
    | none => simp
    | some r => cases r <;> simp
  · rw [hc, hp, u8_point, u8_point]
    simp only [Bool.false_eq_true, ite_false]
    cases u8_raw self p.1 p.2 .Forward with
    | none => simp
    | some r =>
      cases r with
      | ok c => simp
      | error e => rcases u8_facade (α := α) e with ⟨a, b, _⟩ | ⟨_, m', a, b⟩ <;> simp [a, b]
  · rw [hp, u8_point, ← none_iff (if inverse = true then .Inverse else .Forward)]
    generalize u8_raw self p.1 p.2 _ = r
    cases r with
    | none => simp
    | some r =>
      cases r with
      | ok c => simp
      | error e => rcases u8_facade (α := α) e with ⟨a, _⟩ | ⟨_, m', a, _⟩ <;> simp [a]
  · rw [hp, u8_point]
    generalize u8_raw self p.1 p.2 _ = r
    cases r with
    | none => simp
    | some r =>
      cases r with
      | ok c => simp
      | error e =>
        rcases u8_facade (α := α) e with ⟨a, _, b⟩ | ⟨b, m', a, _⟩
        · exact iff_of_true (congrArg Except.error a) (by rw [b])
        · simp [a, b]
  · rw [hp, u8_point]
    generalize u8_raw self p.1 p.2 _ = r
    cases r with
    | none => simp
    | some r =>
      cases r with
      | ok c => simp [eq_comm]
      | error e => simp

/-- The bounds of a box in the plane, every refusal before the walk of the box, and the two answers known without it. A number of points outside
`0..=10000` is refused first, then a CRS alone; a transform that does nothing gives the box back as it is; degrees out need two points an edge at
least. So an answer means that none of these holds; it always has four numbers; and `transform_bounds` is the forward one. -/
theorem u8_transform_bounds (self : Proj α) (way : Direction) (left bottom right top : α) (n : ℤ) :
    (n < 0 ∨ 10000 < n → self.transform_bounds_in way left bottom right top n = .error (.Conversion "densify_pts must be between 0-10000.")) ∧
    (0 ≤ n → n ≤ 10000 → self.body = .Single →
      self.transform_bounds_in way left bottom right top n = .error (.Conversion "NULL transformation not allowed.")) ∧
    (0 ≤ n → n ≤ 10000 → self.body ≠ .Single → self.is_noop = true →
      self.transform_bounds_in way left bottom right top n = .ok #[left, bottom, right, top]) ∧
    (0 ≤ n → n < 2 → self.body ≠ .Single → self.is_noop = false → self.degree_output way = true →
      self.transform_bounds_in way left bottom right top n =
        .error (.Conversion "densify_pts must be at least 2 if the output is geographic.")) ∧
    (∀ out, self.transform_bounds_in way left bottom right top n = .ok out → out.size = 4 ∧ 0 ≤ n ∧ n ≤ 10000 ∧ self.body ≠ .Single ∧
      (self.is_noop = true ∨ self.degree_output way = false ∨ 2 ≤ n)) ∧
    self.transform_bounds left bottom right top n = self.transform_bounds_in .Forward left bottom right top n := by
  have e : self.transform_bounds_in way left bottom right top n =
      match self.bounds way #[left, bottom, 0.0] #[right, top, 0.0] n .Two with
      | .ok (lo, hi) => .ok #[Rs.idx lo 0, Rs.idx lo 1, Rs.idx hi 0, Rs.idx hi 1]
      | .error e => .error e := by
    unfold Proj.transform_bounds_in
    dsimp only [bind, Except.bind, pure, Except.pure]
    cases self.bounds way #[left, bottom, 0.0] #[right, top, 0.0] n .Two <;> rfl
  have range : (decide ((0 : ℤ) ≤ n) && decide (n ≤ (10000 : ℤ))) = true ↔ 0 ≤ n ∧ n ≤ 10000 := by simp
  have b1 : ¬ (0 ≤ n ∧ n ≤ 10000) → self.bounds way #[left, bottom, 0.0] #[right, top, 0.0] n .Two =
      .error (.Conversion "densify_pts must be between 0-10000.") := by
    intro h
    unfold Proj.bounds
    rw [ite_eq_left (fun k => h (range.1 k))]; rfl
  have b2 : 0 ≤ n ∧ n ≤ 10000 → self.body = .Single → self.bounds way #[left, bottom, 0.0] #[right, top, 0.0] n .Two =
      .error (.Conversion "NULL transformation not allowed.") := by
    intro h hb
    unfold Proj.bounds
    rw [ite_eq_right (not_not.2 (range.2 h))]
    rw [hb]; rfl
  have b3 : 0 ≤ n ∧ n ≤ 10000 → self.body ≠ .Single → self.is_noop = true → self.bounds way #[left, bottom, 0.0] #[right, top, 0.0] n .Two =
      .ok (#[left, bottom, 0.0], #[right, top, 0.0]) := by
    intro h hb hn
    unfold Proj.bounds
    rw [ite_eq_right (not_not.2 (range.2 h))]
    cases k : self.body with
    | Single => exact absurd k hb
    | Native op => dsimp only; rw [ite_eq_right Bool.false_ne_true, ite_eq_left hn]; rfl
    | Iso pipeline => dsimp only; rw [ite_eq_right Bool.false_ne_true, ite_eq_left hn]; rfl
  have b4 : 0 ≤ n ∧ n ≤ 10000 → n < 2 → self.body ≠ .Single → self.is_noop = false → self.degree_output way = true →
      self.bounds way #[left, bottom, 0.0] #[right, top, 0.0] n .Two =
        .error (.Conversion "densify_pts must be at least 2 if the output is geographic.") := by
    intro h h2 hb hn hd
    unfold Proj.bounds
    rw [ite_eq_right (not_not.2 (range.2 h))]
    cases k : self.body with
    | Single => exact absurd k hb
    | Native op =>
      dsimp only
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by rw [hn]; decide), ite_eq_left (show 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 by omega)]
      dsimp only [Except.mapError, bind, Except.bind]
      rw [ite_eq_left ⟨hd, h2⟩]; rfl
    | Iso pipeline =>
      dsimp only
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by rw [hn]; decide), ite_eq_left (show 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 by omega)]
      dsimp only [Except.mapError, bind, Except.bind]
      rw [ite_eq_left ⟨hd, h2⟩]; rfl
  refine ⟨fun h => ?_, fun h1 h2 hb => ?_, fun h1 h2 hb hn => ?_, fun h1 h2 hb hn hd => ?_, fun out h => ?_, rfl⟩
  · rw [e, b1 (by omega)]
  · rw [e, b2 ⟨h1, h2⟩ hb]
  · rw [e, b3 ⟨h1, h2⟩ hb hn]; rfl
  · rw [e, b4 ⟨h1, by omega⟩ h2 hb hn hd]
  · rw [e] at h
    have r : 0 ≤ n ∧ n ≤ 10000 := by
      by_contra k; rw [b1 k] at h; cases h
    have s : self.body ≠ .Single := by
      intro k; rw [b2 r k] at h; cases h
    refine ⟨?_, r.1, r.2, s, ?_⟩
    · cases k : self.bounds way #[left, bottom, 0.0] #[right, top, 0.0] n .Two with
      | error e => rw [k] at h; cases h
      | ok v => rw [k] at h; cases h; rfl
    · by_contra k
      rw [not_or, not_or] at k
      obtain ⟨k1, k2, k3⟩ := k
      rw [b4 r (by omega) s (by simpa using k1) (by simpa using k2)] at h
      cases h

end ProjModel.U8Proj
