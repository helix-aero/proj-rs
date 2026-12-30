import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projfam.s02

/-! # `iso19111::projfam`: the axes of a projected CRS read from a PROJ string -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projfam

open LotC ProjModel.Gen.iso19111.model

/-- **Polar axes** are given to `stere` and `laea` alone, when `lat_0` reads as a number within 1e-10 of 90 (north) or of -90 (south), over
the reals; and always then. -/
theorem n2_polar_axes (proj : String) (l : Array (String × String)) (p : Pole) :
    polar_axes (α := ℝ) proj l = some p ↔ (proj = "stere" ∨ proj = "laea") ∧
      ∃ v : ℝ, Rs.parseF (projstring.token (α := ℝ) l "lat_0") = (.ok v : Except Unit ℝ) ∧
        ((p = .North ∧ |v - 90| < 1e-10) ∨ (p = .South ∧ |v + 90| < 1e-10)) := by
  have hm : (match proj with | "stere" | "laea" => true | _ => false) = true ↔ proj = "stere" ∨ proj = "laea" := by
    split
    · simp
    · simp
    · rename_i a b
      simp only [Bool.false_eq_true, false_iff, not_or]
      exact ⟨a, b⟩
  unfold polar_axes
  by_cases q : proj = "stere" ∨ proj = "laea"
  · have q' := not_not.mpr (hm.mpr q)
    refine Iff.trans (Eq.congr_left (ite_eq_right q')) ?_
    cases e : (Rs.parseF (projstring.token (α := ℝ) l "lat_0") : Except Unit ℝ) with
    | error x => exact ⟨fun h => (by cases h), fun h => (by obtain ⟨_, v, h, _⟩ := h; cases h)⟩
    | ok v =>
      have c : (Num.abs (Num.abs v - (90.0 : ℝ)) ≥ (1.0e-10 : ℝ)) ↔ ¬ |(|v| - 90)| < 1e-10 := by
        rw [not_lt]
        simp only [num_abs]
        norm_num
      have north : 0 < v → |(|v| - 90)| = |v - 90| := fun h => by rw [abs_of_pos h]
      have south : v ≤ 0 → |(|v| - 90)| = |v + 90| := fun h => by
        rw [abs_of_nonpos h, show -v - 90 = -(v + 90) by ring, abs_neg]
      have n0 : |v - 90| < 1e-10 → 0 < v := fun h => by have := (abs_lt.mp h).1; norm_num at this; linarith
      have s0 : |v + 90| < 1e-10 → v ≤ 0 := fun h => by have := (abs_lt.mp h).2; norm_num at this; linarith
      by_cases k : |(|v| - 90)| < 1e-10
      · refine Iff.trans (Eq.congr_left (ite_eq_right fun h => c.mp h k)) ?_
        by_cases z : 0 < v
        · have z' : v > (0.0 : ℝ) := by norm_num; exact z
          rw [ite_eq_left z']
          constructor
          · intro h
            cases h
            exact ⟨q, v, rfl, Or.inl ⟨rfl, by rw [← north z]; exact k⟩⟩
          · rintro ⟨_, w, hw, h | h⟩
            · rw [h.1]
            · cases hw; exact absurd (s0 h.2) (not_le.mpr z)
        · have z' : ¬ v > (0.0 : ℝ) := by norm_num; exact not_lt.mp z
          rw [ite_eq_right z']
          constructor
          · intro h
            cases h
            exact ⟨q, v, rfl, Or.inr ⟨rfl, by rw [← south (not_lt.mp z)]; exact k⟩⟩
          · rintro ⟨_, w, hw, h | h⟩
            · cases hw; exact absurd (n0 h.2) z
            · rw [h.1]
      · refine Iff.trans (Eq.congr_left (ite_eq_left (c.mpr k))) ⟨fun h => (by cases h), ?_⟩
        rintro ⟨_, w, hw, h | h⟩
        · cases hw; exact absurd (by rw [north (n0 h.2)]; exact h.2) k
        · cases hw; exact absurd (by rw [south (s0 h.2)]; exact h.2) k
  · have q' := mt hm.mp q
    exact (Eq.congr_left (ite_eq_left q')).trans ⟨fun h => (by cases h), fun h => absurd h.1 q⟩

variable {α : Type} [Num α]

/-- **`projected_cs`**: an answer has either the axes the string names, or those of its pole, or else easting then northing. -/
theorem n2_projected_cs (proj : String) (l : Array (String × String)) (u : UnitOfMeasure α) (c : CartesianCS α)
    (h : projected_cs proj l u = .ok c) :
    axis_cartesian_cs proj l u (polar_axes (α := α) proj l) = .ok (some c) ∨
    axis_cartesian_cs proj l u (polar_axes (α := α) proj l) = .ok none ∧
      c = match polar_axes (α := α) proj l with
        | some .North => CartesianCS.create_north_pole_easting_south_northing_south u
        | some .South => CartesianCS.create_south_pole_easting_north_northing_north u
        | none => CartesianCS.create_easting_northing u := by
  unfold projected_cs at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some d => cases h; exact Or.inl ho
  | none => cases h; exact Or.inr ⟨ho, rfl⟩

/-- The direction of the axis that a letter of `+axis` names, and nothing for another letter. -/
def direction (east north : String) : Char → Option String
  | 'e' => some east
  | 'n' => some north
  | 'w' => some "west"
  | 's' => some "south"
  | _ => none

private theorem sequence_list {ε γ : Type} (l : List (Except ε γ)) (a o : Array γ)
    (h : l.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) (.ok a : Except ε (Array γ)) = .ok o) :
    ∃ b, o.toList = a.toList ++ b ∧ l = b.map .ok := by
  induction l generalizing a with
  | nil => cases h; exact ⟨[], by simp, rfl⟩
  | cons x l ih =>
    cases x with
    | ok v =>
      obtain ⟨b, h1, h2⟩ := ih (a.push v) h
      exact ⟨v :: b, by simp [h1], by simp [h2]⟩
    | error e =>
      have stuck : ∀ l : List (Except ε γ),
          l.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) (.error e : Except ε (Array γ)) = .error e := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih => exact ih
      cases (stuck l).symm.trans h

private theorem sequence_get {ε β γ : Type} (f : β → Except ε γ) (l : Array β) (o : Array γ) (h : Rs.sequence (l.map f) = .ok o) :
    o.size = l.size ∧ ∀ i (hi : i < l.size) (ho : i < o.size), f l[i] = .ok o[i] := by
  unfold Rs.sequence at h
  rw [← Array.foldl_toList] at h
  obtain ⟨b, h1, h2⟩ := sequence_list _ _ _ h
  have h1 : o.toList = b := by simpa using h1
  subst h1
  have h2 : l.toList.map f = o.toList.map .ok := by simpa using h2
  have n := congrArg List.length h2
  refine ⟨by simpa using n.symm, fun i hi ho => ?_⟩
  have g := congrArg (fun k => k[i]?) h2
  simpa [hi, ho] using g

/-- **`+axis`**: the axes read are one for each of the two first letters, or west then south for a Czech Krovak without `+axis`; each has the
direction of its letter, and another letter is refused. The third letter of `+axis` plays no part. -/
theorem n2_axis_cartesian_cs (proj : String) (l : Array (String × String)) (u : UnitOfMeasure α) (p : Option Pole) (c : CartesianCS α)
    (h : axis_cartesian_cs proj l u p = .ok (some c)) :
    ∃ letters : Array Char,
      ((letters = #['w', 's'] ∧ (projstring.token (α := α) l "axis").isEmpty = true) ∨
        (Rs.slen (projstring.token (α := α) l "axis") = 3 ∧ projstring.token (α := α) l "axis" ≠ "enu" ∧
          letters = Rs.slice (Rs.chars (projstring.token (α := α) l "axis")) 0 2)) ∧
      ∃ axes, CartesianCS.create axes = .ok c ∧ axes.size = letters.size ∧ ∀ i (hi : i < letters.size) (ho : i < axes.size),
        direction (east_north p u).1.direction (east_north p u).2.direction letters[i] = some axes[i].direction := by
  unfold axis_cartesian_cs at h
  extract_lets -underBinder axis czech t0 J at h
  have j : ∀ v w, J v w = .ok (some c) → ∃ axes, CartesianCS.create axes = .ok c ∧ axes.size = w.size ∧
      ∀ i (hi : i < w.size) (ho : i < axes.size),
        direction (east_north p u).1.direction (east_north p u).2.direction w[i] = some axes[i].direction := by
    intro v w e
    dsimp only [J] at e
    obtain ⟨axes, ha, e⟩ := bind_eq_ok e
    obtain ⟨n, k⟩ := sequence_get _ _ _ ha
    refine ⟨axes, ?_, n, fun i hi ho => ?_⟩
    · cases q : CartesianCS.create axes with
      | ok v => rw [q] at e; cases e; rfl
      | error v => rw [q] at e; cases e
    · have g := k i hi ho
      revert g
      generalize w[i] = x
      generalize axes[i] = y
      intro g
      split at g
      · cases g; rfl
      · cases g; rfl
      · cases g; rfl
      · cases g; rfl
      · cases g
  clear_value J
  split at h
  · rename_i q
    exact ⟨_, Or.inl ⟨rfl, q.2⟩, j _ _ h⟩
  · split at h
    · rename_i q
      exact ⟨_, Or.inr ⟨q.1, q.2, rfl⟩, j _ _ h⟩
    · cases h

end ProjModel.Gen.iso19111.projfam
