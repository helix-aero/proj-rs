import ProjProofs.Projections.Tinshift
import ProjModel.Gen.projections.models.tinshift.s01
import ProjModel.Gen.projections.models.tinshift.s02

/-! # `models/tinshift`: the public transform, vertex indices -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.tinshift

open LotC

/-- A point the triangle search does not find is refused as outside the domain. -/
theorem TinShift.forward_refuses (self : TinShift ℝ) (c : Gen.engine.Coord ℝ)
    (h : find_triangle self.tin c.x c.y true = none) : self.forward c = .error .OutsideDomain := by
  unfold TinShift.forward Tin.apply
  rw [h]
  rfl

/-- There and back through the step: when both searches end in the same triangle, the coordinate comes back exactly. -/
theorem TinShift.round_trip (self : TinShift ℝ) (c c' : Gen.engine.Coord ℝ) (l1 l2 l3 m1 m2 m3 : ℝ) (T : Array ℤ)
    (hh : self.tin.horizontal = true) (hb : self.tin.fallback = .None)
    (h1 : find_triangle self.tin c.x c.y true = some (l1, l2, l3, T)) (h2 : self.forward c = .ok c')
    (h3 : find_triangle self.tin c'.x c'.y false = some (m1, m2, m3, T)) : self.inverse c' = .ok c := by
  unfold TinShift.forward at h2
  cases ha : self.tin.apply c.x c.y c.z true with
  | none => simp [ha, Rs.okOr, bind, Except.bind] at h2
  | some q =>
    obtain ⟨x', y', z'⟩ := q
    simp only [ha, Rs.okOr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    have back := apply_round_trip self.tin c.x c.y c.z x' y' z' l1 l2 l3 m1 m2 m3 T hh hb h1 ha h3
    unfold TinShift.inverse
    simp only [back, Rs.okOr]
    rfl

/-- Without a horizontal part, `apply` leaves `x` and `y` as they are. -/
theorem Tin.apply_vertical_only (tin : Tin ℝ) (hh : tin.horizontal = false) (x y z : ℝ) (f : Bool) (q : ℝ × ℝ × ℝ)
    (h : tin.apply x y z f = some q) : q.1 = x ∧ q.2.1 = y := by
  unfold Tin.apply at h
  cases ht : find_triangle tin x y f with
  | none => simp [ht] at h
  | some t =>
    simp only [ht, hh, Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- A vertex index of the JSON file is taken only when it is a whole number from 0 to 2^24 - 1, and it is that number. -/
theorem index_of_spec (value : Gen.projections.models.json.Value ℝ) (n : ℤ) (h : index_of value = some n) :
    ∃ x : ℝ, Gen.projections.models.json.Value.as_f64 value = some x ∧ x = n ∧ 0 ≤ n ∧ n < 16777216 := by
  unfold index_of at h
  cases hv : Gen.projections.models.json.Value.as_f64 value with
  | none => simp [hv] at h
  | some x =>
    refine ⟨x, rfl, ?_⟩
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with c
    · push Not at c
      obtain ⟨c1, c2⟩ := c
      simp only [Bool.and_eq_true, decide_eq_true_eq, num_sub, num_eq, zero_lit] at c1 c2
      obtain ⟨p, q⟩ := c1
      rw [show (16777216.0 : ℝ) = 16777216 by norm_num] at q
      have ht : x = (⌊x⌋ : ℝ) := by
        rw [show Num.trunc x = Real'.trunc x from rfl] at c2
        unfold Real'.trunc at c2
        rw [ite_eq_left p] at c2
        linarith
      have h0 : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr p
      have h1 : ⌊x⌋ < 16777216 := by rw [Int.floor_lt]; exact_mod_cast q
      have hn : n = ⌊x⌋ := by
        simp only [Option.some.injEq] at h
        rw [← h]
        have hi : Num.toInt x = ⌊x⌋ := by
          show (if 0 ≤ x then ⌊x⌋ else ⌈x⌉) = ⌊x⌋
          rw [ite_eq_left p]
        unfold Rs.satInt
        simp only [hi]
        rw [ite_eq_right (not_lt.mpr h0), ite_eq_right (by omega)]
      subst hn
      exact ⟨ht, h0, h1⟩

end ProjModel.Gen.projections.models.tinshift
